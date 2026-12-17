#include "host.h"

// Measured Windows profile of this executable. The code-page tables are
// generated independently of the game and the walkthrough.
extern const U16 decode_936[126*190], decode_1252[256], encode_936[65536];
extern const U8 encode_1252[65536];

static U32 ansi_page(U32 page) {
    switch (page) {
        case 0: case 1: case 936: return 936;
        case 3: case 1252: return 1252;
        case 65001: return page;
        default: fail(page,"Unsupported Windows code page");
    }
}

static U16 decoded(U32 page, U32 code) {
    if (page==1252) return decode_1252[code];
    if (code<128) return (U16)code;
    if (code==128) return 0x20ac;
    if (code==255) return 0xf8f5;
    U32 lead=code>>8, tail=code&255;
    if (lead<0x81 || lead>0xfe || tail<0x40 || tail==127 || tail==255) return 0;
    return decode_936[(lead-0x81)*190+tail-0x40-(tail>127)];
}

// Return an invalid scalar for each malformed UTF-8 subsequence. Leave the
// first byte of the next subsequence for the next call.
static U32 scalar(const U8 *in,U32 n,U32 *offset) {
    U32 c=in[(*offset)++];
    if (c<128) return c;
    if (c<194 || c>244) return UINT32_MAX;
    U32 extra=c<224?1:c<240?2:3;
    U32 x=c & (0x3f>>extra);
    U32 lo=c==0xe0?160:c==0xf0?144:128;
    U32 hi=c==0xed?159:c==0xf4?143:191;
    while (extra--) {
        if (*offset>=n || (in[*offset]&0xc0)!=0x80) return UINT32_MAX;
        // Windows consumes a continuation byte that forms an overlong
        // sequence, surrogate or scalar beyond U+10FFFF before replacement.
        if (in[*offset]<lo || in[*offset]>hi) {
            ++*offset;
            return UINT32_MAX;
        }
        x=(x<<6)|(in[(*offset)++]&63);
        lo=128; hi=191;
    }
    return x;
}

static unsigned utf8(U32 x,U8 bytes[4]) {
    unsigned size=x<128?1:x<0x800?2:x<0x10000?3:4;
    for (unsigned i=size-1;i;--i) {
        bytes[i]=0x80|(x&63);
        x>>=6;
    }
    bytes[0]=(size==1?0:size==2?0xc0:size==3?0xe0:0xf0)|x;
    return size;
}

static U32 read_scalar(U32 src,U32 n,U32 *i) {
    U32 c=W(src+2*(*i)++);
    if (c<0xd800 || c>=0xe000) return c;
    if (c>=0xdc00 || *i==n) return UINT32_MAX;
    U32 low=W(src+2*(*i));
    if ((low&0xfc00)!=0xdc00) return UINT32_MAX;
    ++*i;
    return 0x10000+((c-0xd800)<<10)+(low-0xdc00);
}

void text(U32 p,char *out,U32 size) {
    U32 n=length16(p),used=0;
    for (U32 i=0;i<n;) {
        U8 bytes[4];
        U32 c=read_scalar(p,n,&i);
        unsigned len=utf8(c==UINT32_MAX?0xfffd:c,bytes);
        if (used+len>=size) fail(p,"UTF-8 output too long");
        memcpy(out+used,bytes,len);
        used+=len;
    }
    out[used]=0;
}
U32 u16(const char *in) {
    U32 n=strlen(in);
    U32 p=allocate(2*(n+1),false),q=p;
    for (U32 i=0;i<n;) {
        U32 x=scalar((const U8*)in,n,&i);
        if (x==UINT32_MAX) fail(p,"Bad UTF-8 in host string");
        if (x>65535) {
            x-=0x10000;
            W(q)=0xd800|(x>>10); q+=2;
            x=0xdc00|(x&1023);
        }
        W(q)=x; q+=2;
    }
    W(q)=0;
    return p;
}

static U32 error(U32 *last,U32 value) { *last=value; return 0; }
U32 wide_chars(Abi *r,U32 *last) {
    U32 cp=ansi_page(ARG(1)), flags=ARG(2), src=ARG(3), n=ARG(4), out=ARG(5), limit=ARG(6);
    if (flags&~8u) fail(flags,"Unknown multibyte conversion flags");
    if (!src || !n || (I32)limit<0 || (limit && (!out || src==out))) return error(last,87);
    if ((I32)n<0) n=(U32)strlen(address(src,1))+1;
    const U8 *in=address(src,n);
    U32 used=0;
    for (U32 i=0;i<n;) {
        U32 c;
        if (cp==65001) {
            c=scalar(in,n,&i);
            if (c==UINT32_MAX) {
                if (flags&8) return error(last,1113);
                c=0xfffd;
            }
        } else {
            U32 code=in[i++];
            if (cp==936 && code>0x80 && code<255 && i<n && in[i])
                code=code*256+in[i++];
            c=decoded(cp,code);
            if ((!c && code) || (cp==936 && code==255 && (flags&8))) {
                if (flags&8) return error(last,1113);
                c='?';
            }
        }
        if (c>=0x10000) {
            c-=0x10000;
            if (limit && used+2>limit) return error(last,122);
            if (limit) W(out+used*2)=0xd800|(c>>10);
            ++used;
            c=0xdc00|(c&1023);
        }
        if (limit && used>=limit) return error(last,122);
        if (limit) W(out+used*2)=c;
        ++used;
    }
    return used;
}

U32 narrow_chars(Abi *r,U32 *last) {
    U32 cp=ansi_page(ARG(1)), flags=ARG(2), src=ARG(3), n=ARG(4), out=ARG(5), limit=ARG(6);
    U32 substitute=ARG(7),fallback=ARG(8);
    if (flags&~(cp==65001?0x80u:0x400u)) fail(flags,"Unknown wide conversion flags");
    if (!src || !n || (I32)limit<0 || (limit && (!out || src==out)) ||
        (cp==65001 && (substitute || fallback))) return error(last,87);
    if ((I32)n<0) n=length16(src)+1;
    if (n>capacity/2) return error(last,87);
    address(src,n*2);
    U32 used=0;
    if (fallback) D(fallback)=0;
    for (U32 i=0;i<n;) {
        U8 bytes[4];
        U32 len;
        if (cp==65001) {
            U32 x=read_scalar(src,n,&i);
            if (x==UINT32_MAX) {
                if (flags&0x80) return error(last,1113);
                x=0xfffd;
            }
            len=utf8(x,bytes);
        } else {
            U32 x=W(src+2*i++);
            U32 code=cp==936?encode_936[x]:encode_1252[x];
            if ((!code && x) || ((flags&0x400) && decoded(cp,code)!=x)) {
                if (fallback) D(fallback)=1;
                code=substitute?B(substitute):'?';
                if (substitute && cp==936 && code>128 && code<255)
                    code=256*code+B(substitute+1);
            }
            len=code>255?2:1;
            if (len==2) bytes[0]=code>>8;
            bytes[len-1]=code;
        }
        if (limit) {
            if (used+len>limit) return error(last,122);
            memcpy(address(out+used,len),bytes,len);
        }
        used+=len;
    }
    return used;
}
