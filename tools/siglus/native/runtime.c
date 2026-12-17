#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include "../job.h"
#undef OUT
#endif
#include "host.h"
#if defined(__x86_64__)
#include <cpuid.h>
#endif

static Abi *active;
U32 script,engine,config,tick_ms;
const char *directory;

_Noreturn void fail(U32 at,const char *why) {
    fprintf(stderr,"Native adapter failure at %08x: %s\n",at,why);
    if (active) {
        fprintf(stderr,"eax=%x ebx=%x ecx=%x edx=%x esi=%x edi=%x esp=%x ebp=%x\n",
            active->eax.u,active->ebx.u,active->ecx.u,active->edx.u,
            active->esi.u,active->edi.u,active->esp.u,active->ebp.u);
        if (script && script<capacity-108 && storage) {
            U32 *words=(U32 *)(storage+script);
            fprintf(stderr,"scene=%u line=%u absolute=%x\n",words[25],words[26],words[24]);
        }
        U32 sp=active->esp.u;
        if (storage && sp>0x1000 && sp<capacity-4096) {
            fprintf(stderr,"Top of stack:");
            for (int i=0;i<10;++i) fprintf(stderr," %x",D(sp+4*i));
            fprintf(stderr,"\nCall sites:");
            for (U32 k=sp,n=0;k<sp+4096 && n<16;k+=4) {
                U32 t=D(k);
                if (t>=0x401005 && t<0xaa3000 && B(t-5)==0xe8) {
                    ++n;
                    fprintf(stderr," %x",t);
                }
            }
            fputc('\n',stderr);
        }
    }
    exit(4);
}

U32 invoke(Abi *r,U32 va,U32 self,const U32 *args,unsigned count) {
    Abi *previous=active;
    active=r;
    U32 sp=r->esp.u;
    for (unsigned i=count;i>0;--i) push(r,args[i]);
    r->ecx.u=self;
    push(r,0);
    indirect(r,va);
    if (sp!=r->esp.u) fail(va,"Unexpected original stack adjustment");
    active=previous;
    return r->eax.u;
}
void cpu_info(Abi *r) {
#if defined(__x86_64__)
    U32 leaf=r->eax.u,subleaf=r->ecx.u;
    __cpuid_count(leaf,subleaf,r->eax.u,r->ebx.u,r->ecx.u,r->edx.u);
#else
    // Non-x86 builds have no native optional x86 instruction sets.
    r->eax.u=r->ebx.u=r->ecx.u=r->edx.u=0;
#endif
}

static U32 format_text(U32 dst,U32 limit,U32 fmt,U32 args,bool wide) {
    U32 used=0;
    unsigned step=wide?2:1;
    #define GET(pos) (wide ? W(pos) : B(pos))
    #define EMIT(ch) do { if (used<limit) { if (wide) W(dst+2*used)=(ch); else B(dst+used)=(ch); } ++used; } while(0)
    while (GET(fmt)) {
        U32 ch=GET(fmt);
        fmt+=step;
        if (ch!='%') { EMIT(ch); continue; }
        if (GET(fmt)=='%') { EMIT('%'); fmt+=step; continue; }
        char pattern[48]="%";
        int n=1;
        while (GET(fmt) && GET(fmt)<128 && strchr("+- #0.123456789",(int)GET(fmt))) {
            if (n>=40) fail(fmt,"Format too long");
            pattern[n++]=GET(fmt);
            fmt+=step;
        }
        if (GET(fmt)=='I' && GET(fmt+step)=='3' && GET(fmt+2*step)=='2') fmt+=3*step;
        bool long_value=false,short_value=false;
        if (GET(fmt)=='l') { fmt+=step; long_value=true; }
        if (GET(fmt)=='h') { fmt+=step; short_value=true; }
        U32 code=GET(fmt);
        fmt+=step;
        U32 item=D(args);
        args+=4;
        if (code=='s' || code=='S') {
            bool is_wide=long_value || (!short_value && (wide==(code=='s')));
            if (!item || n!=1) fail(fmt,"Unsupported string format");
            while (is_wide?W(item):B(item)) {
                U32 character=is_wide?W(item):B(item);
                EMIT(character);
                item+=is_wide?2:1;
            }
        } else if (code=='c') {
            EMIT(item);
        } else {
            char buffer[512];
            pattern[n]=code;
            if (code>=128 || !strchr("diuoxXfFgGeE",(int)code)) fail(fmt,"Unknown numeric format");
            int len;
            if (strchr("fFgGeE",(int)code)) {
                len=snprintf(buffer,sizeof buffer,pattern,G(args-4)); args+=4;
            } else if (code=='d' || code=='i') len=snprintf(buffer,sizeof buffer,pattern,(I32)item);
            else len=snprintf(buffer,sizeof buffer,pattern,item);
            if (len<0 || (unsigned)len>=sizeof buffer) fail(fmt,"Invalid number format");
            for (int i=0;i<len;++i) EMIT(buffer[i]);
        }
    }
    if (used<limit) { if(wide) W(dst+2*used)=0; else B(dst+used)=0; }
    return used>limit?UINT32_MAX:used;
    #undef GET
    #undef EMIT
}

void platform(Abi *r,U32 va) {
    U32 first=ARG(1);
    switch (va) {
        case 0x74970f: OUT(format_text(first,ARG(2),ARG(3),ARG(4),true),0);
        case 0x746f55: OUT(format_text(first,ARG(2),ARG(3),r->esp.u+16,true),0);
        case 0x74aa1b: OUT(format_text(first,ARG(2),ARG(3),r->esp.u+16,false),0);
        case 0x75a165: OUT(format_text(first,ARG(2),ARG(3),ARG(4),false),0);
        case 0x74c713: OUT(first-'A'<26?first+32:first,0);
        case 0x74b0b7: OUT(first-'0'<10?4:0,0);
        case 0x74b0e2: OUT(first==32 || first-9<5?8:0,0);
        case 0x75efed: {
            char number[1024];
            text(first,number,sizeof number);
            OUT(strtol(number,NULL,10),0);
        }
        case 0x745f2b:
            if (r->ecx.u!=D(0xb4c480)) fail(ARG(0),"Original security cookie mismatch");
            r->esp.u+=4;
            return;
        case 0x745f3a:
        case 0x746f22:
        case 0x746e62:
            release(first);
            OUT(0,0);
        case 0x745f3f:
        case 0x746f27:
        case 0x746dd0:
            OUT(allocate(first,false),0);
        case 0x74be1d:
            OUT(resize(first,ARG(2),false),0);
        case 0x745f90:
        case 0x748840:
            if (ARG(3)) memmove(address(first,ARG(3)),address(ARG(2),ARG(3)),ARG(3));
            OUT(first,0);
        case 0x74c500:
            if (ARG(3)) memset(address(first,ARG(3)),ARG(2),ARG(3));
            OUT(first,0);
        case 0x7466ff: // atexit registration; all engine memory is private to this process.
            OUT(0,0);
        case 0x74675f:
        case 0x760dfd:
        case 0x7467c1: {
            U32 n=ARG(3),stride=ARG(2),callback=ARG(4);
            for (U32 i=0;i<n;++i)
                CALL(r,callback,first+stride*(va==0x74675f?i:n-1-i));
            OUT(1,va==0x74675f?5:4);
        }
        case 0x759ed0: { // MSVC _chkstk, with a caller-owned argument in EAX.
            U32 size=r->eax.u;
            r->eax.u=pop(r);
            r->esp.u-=size;
            if (r->esp.u<0x5100000) fail(va,"Native stack exhausted");
            return;
        }
        case 0x7615d0: {
            long double x=r->st[0];
            U64 result=x>=-0x1p63L && x<0x1p63L?(U64)(I64)x:(U64)INT64_MIN;
            fp_pop(r);
            r->edx.u=result>>32;
            OUT(result,0);
        }
        case 0x74d801:
            OUT(r->teb+0x400,0);
        case 0x74bfb0: {
            U64 x=((U64)r->edx.u<<32)|r->eax.u;
            U32 n=r->ecx.lo;
            x=n<64?x<<n:0;
            r->edx.u=x>>32;
            OUT(x,0);
        }
        case API_GetProcessHeap: OUT(1,0);
        case API_HeapAlloc: OUT(allocate(ARG(3),ARG(2)&8),3);
        case API_HeapReAlloc: OUT(resize(ARG(3),ARG(4),ARG(2)&8),4);
        case API_HeapFree: release(ARG(3)); OUT(1,3);
        case API_HeapSize: OUT(block_size(ARG(3)),3);
        case 0x74d1a6:
            OUT(1,0);
        case 0x746f7f:
            OUT(resize(first,ARG(2)*ARG(3),true),0);
        case 0x746722: OUT(strcmp(address(first+9,1),address(r->ecx.u+9,1))==0,1);
        case 0x749582: { // wctomb_s in the original CRT's initial C locale.
            U32 dst=ARG(2),n=ARG(3),ch=ARG(4)&0xffff;
            if (!dst && n) { if (first) D(first)=0; OUT(0,0); }
            if (first) D(first)=UINT32_MAX;
            if (ch>255) {
                if (n && dst) memset(address(dst,n),0,n);
                D(r->teb+0x408)=42;
                OUT(42,0);
            }
            if (dst && !n) OUT(34,0);
            if (dst) B(dst)=ch;
            if (first) D(first)=1;
            OUT(0,0);
        }
        case 0x74702a: OUT(r->teb+0x408,0);
        case 0x746ac4: {
            U32 src=ARG(2),stride=ARG(3),count=ARG(4),copy=ARG(5);
            for (U32 i=0;i<count;++i) CALL(r,copy,first+i*stride,src+i*stride);
            OUT(1,6);
        }
        case 0x7498d6:
        case 0x749932: {
            U32 src=ARG(3),limit=ARG(2),step=va==0x7498d6?2:1;
            if (!src || !first || !limit) fail(va,"Invalid string copy");
            U32 n=step==2?length16(src):strlen(address(src,1));
            if (n>=limit) fail(va,"String exceeds destination");
            memcpy(address(first,(n+1)*step),address(src,(n+1)*step),(n+1)*step);
            OUT(0,0);
        }
        default: device(r,va);
    }
}

static void read_image(const char *path) {
    FILE *f=fopen(path,"rb");
    if (!f) fail(0,"Cannot read the Steam image");
    if (fseek(f,0,SEEK_END) || ftell(f)!=9570304 || fseek(f,0,SEEK_SET))
        fail(0,"Unexpected local image size");
    // Only data, including the compiler's switch tables, is copied. None
    // of this storage is mapped with execute permissions.
    if (fread(storage+0x400000,1,1024,f)!=1024) fail(0,"Missing PE header");
    U32 pe=0x400000+D(0x40003c);
    if (D(pe)!=0x4550 || W(pe+4)!=0x14c || W(pe+6)!=7) fail(pe,"Wrong image format");
    U32 section=pe+24+W(pe+20);
    for (U32 i=0;i<7;++i,section+=40) {
        U32 data=0x400000+D(section+12),bytes=D(section+16),offset=D(section+20);
        if (data<0x401000 || data+bytes>0x5100000 || fseek(f,offset,SEEK_SET) ||
            fread(address(data,bytes),1,bytes,f)!=bytes)
            fail(section,"Cannot read a data section");
    }
    fclose(f);
    bind_imports();
}

#include "../dispatch_test.h"

static int execute_sample(void *host,Sample *s) {
    Abi *r=host;
    U32 code=0x11000;
    U32 stack=0x12000,scene=0x13000,frame=0x14000,header=0x15000,d=0x16000;
    U32 ops=0x17000;
    script=0x18000;
    memcpy(address(code,s->length),s->code,s->length);
    D(0x19000)=s->label;
    D(header+32)=1;
    D(scene+4)=header;
    D(scene+8)=code;
    D(scene+12)=0x19000;
    D(script+0x68)=0;
    D(script+0x54)=scene;
    D(script+0x60)=code;
    D(ops)=stack; D(ops+4)=0; D(ops+8)=8;
    D(0x1a000)=1;
    B(d+0x1e9)=B(d+0x1ea)=1;
    D(0x4ebe31c)=0x1b000; D(0x1b000)=frame;
    D(0xbac500)=1; D(0xbac458)=0x1a000;
    D(0xbac45c)=script; D(0xbac49c)=ops; D(0xbac4a0)=d;
    U8 ok=CALL(r,0x673c10,0);
    s->line=D(script+0x68);
    s->pc=D(script+0x60)-code;
    s->depth=D(ops+4);
    s->top=D(stack);
    return ok && !B(d+0x1ea);
}

int main(int argc,char **argv) {
    setvbuf(stdout,NULL,_IOFBF,65536);
#ifdef _WIN32
    if (!join_batch_job()) { fputs("Cannot join the verification job\n",stderr); return 3; }
#endif
    if (argc!=2 && argc!=3) return 2;
    initialize_storage();
    read_image(argv[1]);
    Abi main_abi={.teb=0x10000,.cw=0x027f};
    Abi *r=active=&main_abi;
    r->esp.u=0x7ffff00;
    D(r->teb)=0xffffffff;
    D(r->teb+0x414)=1;
    D(0x4ecd220)=1; // The linked CRT uses its SSE2 math routines.
    D(r->teb+0x2c)=0x10100;
    D(0x10100)=0x10200;
    Q(0x10200)=Q(0x4ecf000);
    if (argc==2) return dispatch_test(r,execute_sample)?0:1;
    directory=argv[2];
    initialize_statics(r);
    if (r->esp.u!=0x7ffff00) fail(r->esp.u,"Unbalanced constructor stack");
    puts("local statics initialized");
    return run_engine(r);
}
