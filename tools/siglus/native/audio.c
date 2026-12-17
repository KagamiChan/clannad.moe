#include "host.h"

enum { SOUND=0xf2000000u, BUFFER=0xf2000100u };
typedef struct {
    U32 table,refs;
    U32 flags,bytes,pcm,format;
    U32 start,offset,hz,status;
    I32 volume,pan;
} Audio;
static U32 tables[2];

static U32 audio_object(U32 type) {
    U32 *table=&tables[type==BUFFER];
    if (!*table) {
        *table=allocate(21*4,false);
        for (U32 n=0;n<=20;n++) D(*table+4*n)=type+n;
    }
    U32 p=allocate(sizeof(Audio),true);
    D(p)=*table;
    D(p+4)=1;
    return p;
}
static void audio_format(Audio *o,U32 source) {
    if (W(source)!=1 || !W(source+12)) fail(source,"Expected uncompressed PCM");
    if (!o->format) o->format=allocate(18,true);
    memcpy(storage+o->format,address(source,16),16);
    o->hz=D(source+4);
}
static U32 cursor(Audio *o) {
    if (!(o->status&1)) return o->offset;
    U64 value=(U64)(tick_ms-o->start)*o->hz/1000*W(o->format+12)+o->offset;
    if (!(o->status&4) && value>=o->bytes) {
        o->status=o->offset=0;
        return 0;
    }
    return value%o->bytes;
}

void sound(Abi *r,U32 va) {
    U32 self=ARG(1),a=ARG(2),b=ARG(3),c=ARG(4),d=ARG(5);
    if (va==API_ordinal1) {
        if (self || b) fail(va,"Unexpected DirectSound adapter");
        D(a)=audio_object(SOUND);
        OUT(0,3);
    }
    Audio *o=address(self,sizeof(Audio));
    switch (va&255) {
        case 0: D(b)=0; OUT(0x80004002,3);
        case 1: OUT(++o->refs,1);
        case 2: {
            U32 n=--o->refs;
            if (!n) { release(o->pcm); release(o->format); release(self); }
            OUT(n,1);
        }
    }
    switch(va) {
        case SOUND+3: {
            if (c) fail(va,"Unexpected DirectSound aggregation");
            U32 id=audio_object(BUFFER);
            Audio *buf=address(id,sizeof(Audio));
            buf->flags=D(a+4);
            buf->bytes=D(a+8);
            if (D(a+16)) audio_format(buf,D(a+16));
            if (buf->bytes) buf->pcm=allocate(buf->bytes,true);
            if (!(buf->flags&1) && (!buf->pcm || !buf->format)) fail(a,"Invalid sound buffer");
            D(b)=id;
            OUT(0,4);
        }
        case SOUND+6: OUT(0,3);
        case SOUND+10: OUT(0x88780082u,2);
        case BUFFER+3:
            D(a+4)=o->flags; D(a+8)=o->bytes;
            D(a+12)=D(a+16)=0; OUT(0,2);
        case BUFFER+4:
            if (a) D(a)=cursor(o);
            if (b) fail(va,"Device write cursor requested");
            OUT(0,3);
        case BUFFER+5:
            if (c) D(c)=18;
            if (a) {
                if (b<18) OUT(0x80070057u,4);
                memcpy(address(a,18),address(o->format,18),18);
            }
            OUT(0,4);
        case BUFFER+6: D(a)=o->volume; OUT(0,2);
        case BUFFER+7: D(a)=o->pan; OUT(0,2);
        case BUFFER+8: D(a)=o->hz; OUT(0,2);
        case BUFFER+9: cursor(o); D(a)=o->status; OUT(0,2);
        case BUFFER+10: OUT(0x88780082u,3);
        case BUFFER+11: {
            U32 second=ARG(6),length=ARG(7),flags=ARG(8);
            if (flags&1) fail(va,"Lock from device write cursor");
            if (flags&2) { a=0; b=o->bytes; }
            if (a>=o->bytes || b>o->bytes) OUT(0x80070057u,8);
            U32 room=o->bytes-a;
            D(c)=o->pcm+a; D(d)=b<room?b:room;
            if (second) D(second)=b>room?o->pcm:0;
            if (length) D(length)=b-D(d);
            OUT(0,8);
        }
        case BUFFER+12:
            if (!o->hz || !o->bytes) OUT(0x88780032u,4);
            if (!(o->status&1)) o->start=tick_ms;
            o->status=1 | ((c&1)?4:0);
            OUT(0,4);
        case BUFFER+13:
            if (a>=o->bytes) OUT(0x80070057u,2);
            o->offset=a; o->start=tick_ms;
            OUT(0,2);
        case BUFFER+14: audio_format(o,a); OUT(0,2);
        case BUFFER+15: o->volume=(I32)a; OUT(0,2);
        case BUFFER+16: o->pan=(I32)a; OUT(0,2);
        case BUFFER+17:
            o->offset=cursor(o);
            o->start=tick_ms;
            o->hz=a?a:D(o->format+4);
            OUT(0,2);
        case BUFFER+18: o->offset=cursor(o); o->status=0; OUT(0,1);
        case BUFFER+19: OUT(0,5);
        case BUFFER+20: OUT(0,1);
        default: fail(va,"Unbound sound method");
    }
}

void checkpoint_audio(Checkpoint *p) {
    PRESERVE(p,tables);
}
