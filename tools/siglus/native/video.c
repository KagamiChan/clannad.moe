#ifdef SIGLUS_X86_DEVICE
#include "../x86_device.h"
#else
#include "host.h"
static U32 video_callback(U32 slot) { return slot; }
#endif

extern U32 width,height;
enum { D3D=1, DEVICE=2, TEXTURE=3, SURFACE=4, VERTEX=5, INDEX=6, SHADER=7, STATE_BLOCK=8 };
enum { VIDEO=0xf1000000u };
#define METHOD(type,n) (VIDEO+(type)*256+(n))

typedef struct {
    U32 vtable,refs;
    U32 x,y,format,stride,bytes,buffer;
    U32 usage,pool,kind,parent,level,locked,levels,mip[16];
    U32 clear_value, cleared, drawn, zero_pending;
} Resource;
// D3DX records a subset of device properties, captures the live values
// of exactly those properties, then restores them after a pass. Store
// offsets into VideoState rather than host pointers so snapshots stay
// valid across processes and ASLR.
typedef struct { U32 slot,value,reference; } Change;
typedef struct {
    U32 textures[16],pixel_shader,vertex_shader,stream,stride,offset,indices,fvf;
    U32 uniforms[2][256][4];
    U32 render_states[256],stage_states[8][64],sampler_states[16][32];
} VideoState;
static U32 recording;
static U32 tables[9],backbuffer,device_id,driver,parameters[4];
static U32 target,depth;
static bool in_scene;
static VideoState vs;
static U32 state_offset(U32 *slot) {
    U8 *base=(U8 *)&vs, *p=(U8 *)slot;
    if (p<base || p>=base+sizeof(vs) || ((size_t)(p-base)%sizeof(U32)))
        fail(0,"Invalid video state slot");
    return (U32)(p-base);
}
static U32 *state_slot(U32 off) {
    if (off>=sizeof(vs) || (off%sizeof(U32))) fail(off,"Invalid video state offset");
    return (U32 *)((U8 *)&vs+off);
}
static U32 rv(U32 kind) {
    if (!tables[kind]) {
        U32 t=tables[kind]=allocate(128*4,true);
        for(U32 n=0;n<128;n++) D(t+n*4)=video_callback(METHOD(kind,n));
    }
    U32 p=allocate(sizeof(Resource),true);
    Resource *o=(Resource *)address(p,sizeof(Resource));
    o->vtable=tables[kind]; o->refs=1; o->kind=kind;
    return p;
}
static Resource *object(U32 p) { return address(p,sizeof(Resource)); }
static U32 drop(U32 p) {
    Resource *o=object(p);
    U32 count=--o->refs;
    if (!count) {
        if (o->kind==STATE_BLOCK && o->bytes) {
            Change *list=address(o->buffer,o->bytes);
            for (U32 i=0;i<o->bytes/sizeof(Change);++i)
                if (list[i].reference && list[i].value) drop(list[i].value);
        }
        if(o->parent) drop(o->parent);
        else {
            for (U32 n=1;n<o->levels;n++) drop(o->mip[n]);
            release(o->buffer);
        }
        release(p);
    }
    return count;
}
static void bind_resource(U32 *slot,U32 id) {
    if (id) ++object(id)->refs;
    if (*slot) drop(*slot);
    *slot=id;
}
static void set_value(U32 *slot,U32 value,bool reference) {
    if (recording) {
        Resource *rec=object(recording);
        if (rec->bytes==rec->stride) {
            rec->stride=rec->stride?rec->stride*2:32*sizeof(Change);
            rec->buffer=resize(rec->buffer,rec->stride,false);
        }
        Change *op=address(rec->buffer+rec->bytes,sizeof(Change));
        *op=(Change){.slot=state_offset(slot),.reference=reference};
        rec->bytes+=sizeof(Change);
        slot=&op->value;
    }
    if (reference) bind_resource(slot,value);
    else *slot=value;
}
static Resource *backing(Resource *surface) {
    return surface->parent?object(surface->parent):surface;
}
static void clear_surface(U32 id,U32 value,U32 mask) {
    Resource *o=backing(object(id));
    o->cleared|=mask;
    if (o->cleared==UINT32_MAX) o->drawn=0;
    o->clear_value=(o->clear_value & ~mask) | (value & mask);
}
static U32 picture(U32 kind,U32 x,U32 y,U32 format,U32 usage,U32 pool) {
    U32 unit=0;
    switch(format) {
        case 21: case 22: case 32: case 33: case 35: case 75: case 77: case 114: unit=4; break;
        case 23: case 24: case 25: case 26: case 51: case 80: case 111: unit=2; break;
        case 28: case 50: unit=1; break;
        case 36: case 113: unit=8; break;
        default: fail(format,"Unknown texture format");
    }
    if (!x || !y || (U64)x*y*unit>capacity) fail(x,"Invalid texture dimensions");
    U32 p=rv(kind);
    Resource *o=object(p);
    o->x=x; o->y=y; o->format=format; o->usage=usage; o->pool=pool;
    o->stride=(x*unit+3)&~3u;
    o->bytes=o->stride*y;
    // Keep the allocation and pitch. Render targets and depth buffers
    // expose their pixels only through lock_rect. Defer their initial
    // fill until then, including when locked through a mip surface.
    o->zero_pending=(usage&3)!=0;
    o->buffer=allocate(o->bytes,!o->zero_pending);
    return p;
}
static Resource *level(Resource *o,U32 index) {
    if (index>=o->levels) fail(index,"Missing mip level");
    return object(o->mip[index]);
}
static void desc(Resource *o,U32 p) {
    D(p)=o->format; D(p+4)=1; D(p+8)=o->usage; D(p+12)=o->pool;
    D(p+16)=0; D(p+20)=0; D(p+24)=o->x; D(p+28)=o->y;
}
static void lock_rect(Resource *o,U32 result,U32 rect) {
    Resource *raw=backing(o);
    if (raw->drawn) fail(o->buffer,"Rendered pixel readback requires rasterization");
    if (raw->zero_pending) {
        memset(address(raw->buffer,raw->bytes),0,raw->bytes);
        raw->zero_pending=0;
    }
    if (raw->cleared) {
        if (raw->stride!=raw->x*4) fail(raw->format,"Unexpected readback width");
        U32 *pixels=address(raw->buffer,raw->bytes);
        for(U32 i=0;i<raw->bytes/4;i++) pixels[i]=(pixels[i]&~raw->cleared) | (raw->clear_value&raw->cleared);
        raw->cleared=0;
    }
    if (o->locked) fail(o->buffer,"Surface already locked");
    o->locked=1;
    U32 displacement=0;
    if (rect) displacement=D(rect+4)*o->stride+D(rect)*(o->stride/o->x);
    if (displacement>=o->bytes) fail(displacement,"Invalid texture rectangle");
    D(result)=o->stride;
    D(result+4)=o->buffer+displacement;
}
// D3DCAPS9 values observed from the local reference device. The engine
// performs its own mode, shader, dimensions and format checks.
// CreateDevice and Reset both initialize an implicit swap chain. Reset
// releases bindings, invalidates the old surfaces and restores the viewport.
static void swap_chain(U32 params) {
    if (!D(params)) D(params)=width;
    if (!D(params+4)) D(params+4)=height;
    if (!D(params+8)) D(params+8)=22;
    if (!D(params+12)) D(params+12)=1;
    if (backbuffer) drop(backbuffer);
    bind_resource(&target,0);
    bind_resource(&depth,0);
    for (int i=0;i<16;++i) bind_resource(&vs.textures[i],0);
    bind_resource(&vs.vertex_shader,0);
    bind_resource(&vs.pixel_shader,0);
    bind_resource(&vs.stream,0);
    bind_resource(&vs.indices,0);
    memset(&vs,0,sizeof(vs));
    U32 w=D(params),h=D(params+4);
    backbuffer=picture(SURFACE,w,h,D(params+8),1,0);
    bind_resource(&target,backbuffer);
    if (D(params+36)) depth=picture(SURFACE,w,h,D(params+40),2,0);
    Resource *dev=object(device_id);
    if (!dev->buffer) dev->buffer=allocate(24,false);
    U32 viewport[]={0,0,w,h,0,0x3f800000};
    memcpy(address(dev->buffer,24),viewport,sizeof(viewport));
}
static const U32 capabilities[76]={
    0x1, 0x0, 0x20000, 0xe0020000, 0x3a0, 0x8000000f, 0x1, 0x1bbef0,
    0x2fcef2, 0x7732191, 0xff, 0x3fff, 0x3fff, 0xff, 0x84208, 0x1ecc5,
    0x3030700, 0x3030300, 0x3030300, 0x3f, 0x3f, 0x1f, 0x4000, 0x4000,
    0x800, 0x2000, 0x4000, 0x10, 0x501502f9, 0xccbebc20, 0xccbebc20, 0x4cbebc20,
    0x4cbebc20, 0x0, 0x1ff, 0x180008, 0x3feffff, 0x8, 0x8, 0x13b,
    0x8, 0x8, 0x4, 0x0, 0x46000000, 0xffffff, 0xffffff, 0x10,
    0xff, 0xfffe0300, 0x100, 0xffff0300, 0x477fe000, 0x51, 0x0, 0x0,
    0x0, 0x0, 0x2, 0x30f, 0x4, 0x3000300, 0x1, 0x18,
    0x20, 0x4, 0x1f, 0x18, 0x20, 0x4, 0x200, 0x3030700,
    0xffff, 0xffff, 0x1000, 0x1000,
};
void video(Abi *r,U32 va) {
    U32 self=ARG(1),a=ARG(2),b=ARG(3),c=ARG(4),d=ARG(5),e=ARG(6),f=ARG(7);
    if (va==API_Direct3DCreate9) { driver=rv(D3D); OUT(driver,1); }
    Resource *o=object(self);
    if (o->kind!=((va-VIDEO)>>8)) fail(va,"Unexpected device object");
    if ((va&255)==1) OUT(++o->refs,1);
    if ((va&255)==2) OUT(drop(self),1);
    switch (va) {
        case METHOD(D3D,4): OUT(1,1);
        case METHOD(D3D,5):
            memset(address(c,1100),0,1100);
            memcpy(address(c,7),"siglus",7);
            memcpy(address(c+512,15),"Memory display",15);
            memcpy(address(c+1024,9),"Display1",9);
            OUT(0,4);
        case METHOD(D3D,6): OUT(b==22,3);
        case METHOD(D3D,7):
            if (b!=22 || c) OUT(0x8876086a,5);
            D(d)=width; D(d+4)=height; D(d+8)=60; D(d+12)=b; OUT(0,5);
        case METHOD(D3D,8):
            D(b)=width; D(b+4)=height; D(b+8)=60; D(b+12)=22; OUT(0,3);
        case METHOD(D3D,9): OUT(0,6);
        case METHOD(D3D,10): OUT(0,7);
        case METHOD(D3D,11):
            if (f) D(f)=1;
            OUT(e?0x8876086a:0,7);
        case METHOD(D3D,12): OUT(0,6);
        case METHOD(D3D,14):
            memcpy(address(c,sizeof capabilities),capabilities,sizeof capabilities);
            OUT(0,4);
        case METHOD(D3D,16):
            parameters[0]=a; parameters[1]=b; parameters[2]=c; parameters[3]=d;
            D(f)=device_id=rv(DEVICE);
            swap_chain(e);
            OUT(0,7);
        case METHOD(DEVICE,3): OUT(0,1);
        case METHOD(DEVICE,4): OUT(512u*1024*1024,1);
        case METHOD(DEVICE,6):
            ++object(driver)->refs;
            D(a)=driver;
            OUT(0,2);
        case METHOD(DEVICE,7):
            memcpy(address(a,sizeof capabilities),capabilities,sizeof capabilities);
            OUT(0,2);
        case METHOD(DEVICE,8):
            D(b)=width; D(b+4)=height; D(b+8)=60; D(b+12)=22;
            OUT(0,3);
        case METHOD(DEVICE,9):
            memcpy(address(a,16),parameters,16); OUT(0,2);
        case METHOD(DEVICE,16):
            if (in_scene || recording) OUT(0x8876086cu,2);
            swap_chain(a);
            OUT(0,2);
        case METHOD(DEVICE,17):
            if (in_scene) fail(va,"Present inside scene");
            OUT(0,5);
        case METHOD(DEVICE,18):
            ++object(backbuffer)->refs; D(d)=backbuffer; OUT(0,5);
        case METHOD(DEVICE,23): {
            U32 base=picture(TEXTURE,a,b,e,d,f);
            Resource *texture=object(base);
            texture->mip[0]=base;
            texture->levels=1;
            while ((!c || texture->levels<c) && (a>1 || b>1)) {
                if (texture->levels>=16) fail(c,"Too many mip levels");
                a=a>1?a/2:1;
                b=b>1?b/2:1;
                texture->mip[texture->levels++]=picture(TEXTURE,a,b,e,d,f);
            }
            D(ARG(8))=base;
            OUT(0,9);
        }
        case METHOD(DEVICE,26):
        case METHOD(DEVICE,27): {
            U32 p=rv((va&255)==26?VERTEX:INDEX);
            Resource *res=object(p);
            res->bytes=a; res->buffer=allocate(a,true); res->usage=b; res->pool=d;
            D(e)=p;
            OUT(0,7);
        }
        case METHOD(DEVICE,28):
            D(ARG(8))=picture(SURFACE,a,b,c,1,0); OUT(0,9);
        case METHOD(DEVICE,29):
            D(ARG(8))=picture(SURFACE,a,b,c,2,0); OUT(0,9);
        case METHOD(DEVICE,32): {
            // The system menu transfers its preview to a system-memory
            // surface. Propagate the pending clear and rasterization state.
            // A CPU read of drawn pixels must still fail in lock_rect.
            if (!a || !b || object(a)->kind!=SURFACE || object(b)->kind!=SURFACE)
                OUT(0x8876086cu,3);
            Resource *from=backing(object(a)), *to=backing(object(b));
            if (from->pool!=0 || !(from->usage&1) || to->pool!=2 ||
                from->x!=to->x || from->y!=to->y || from->format!=to->format)
                OUT(0x8876086cu,3);
            to->drawn=from->drawn;
            to->cleared=from->cleared;
            to->clear_value=from->clear_value;
            to->zero_pending=from->zero_pending;
            if (!from->drawn && !from->zero_pending)
                memcpy(address(to->buffer,to->bytes),address(from->buffer,from->bytes),from->bytes);
            OUT(0,3);
        }
        case METHOD(DEVICE,36):
            D(e)=picture(SURFACE,a,b,c,0,d); OUT(0,7);
        case METHOD(DEVICE,37):
            if (a || !b) fail(a,"Invalid primary render target");
            bind_resource(&target,b);
            OUT(0,3);
        case METHOD(DEVICE,38):
            if (a) fail(a,"Secondary render target");
            ++object(target)->refs; D(b)=target; OUT(0,3);
        case METHOD(DEVICE,39):
            bind_resource(&depth,a); OUT(0,2);
        case METHOD(DEVICE,40):
            if (depth) ++object(depth)->refs;
            D(a)=depth; OUT(depth?0:0x88760866u,2);
        case METHOD(DEVICE,41):
            if (in_scene) fail(va,"Nested BeginScene");
            in_scene=true; OUT(0,1);
        case METHOD(DEVICE,42):
            if (!in_scene) fail(va,"Unexpected EndScene");
            in_scene=false; OUT(0,1);
        case METHOD(DEVICE,43):
            if (a) fail(a,"Partial surface clear");
            if (c&1) clear_surface(target,d,UINT32_MAX);
            if (c&6) {
                if (!depth) OUT(0x8876086cu,7);
                if ((c&2) && e!=0x3f800000) fail(va,"Unexpected depth value");
                U32 bits=(c&2?0xffffff00u:0) | (c&4?0xff:0);
                clear_surface(depth,0xffffff00u|(f&255),bits);
            }
            OUT(0,7);
        case METHOD(DEVICE,47):
            if (!o->buffer) o->buffer=allocate(24,false);
            memcpy(address(o->buffer,24),address(a,24),24); OUT(0,2);
        case METHOD(DEVICE,48):
            if (!o->buffer) fail(va,"Missing viewport");
            memcpy(address(a,24),address(o->buffer,24),24); OUT(0,2);
        case METHOD(DEVICE,57):
            if (a>=256) fail(a,"Render state out of range");
            set_value(&vs.render_states[a],b,false); OUT(0,3);
        case METHOD(DEVICE,58):
            if (a>=256) fail(a,"Render state out of range");
            D(b)=vs.render_states[a]; OUT(0,3);
        case METHOD(DEVICE,60):
            if (recording) OUT(0x8876086cu,1);
            recording=rv(STATE_BLOCK);
            OUT(0,1);
        case METHOD(DEVICE,61):
            if (!recording) OUT(0x8876086cu,2);
            D(a)=recording;
            recording=0;
            OUT(0,2);
        case METHOD(STATE_BLOCK,4):
        case METHOD(STATE_BLOCK,5):
            for (U32 i=0;i<o->bytes;i+=sizeof(Change)) {
                Change *op=address(o->buffer+i,sizeof(Change));
                U32 *slot=state_slot(op->slot);
                if (va==METHOD(STATE_BLOCK,4)) {
                    if (op->reference) bind_resource(&op->value,*slot);
                    else op->value=*slot;
                } else {
                    set_value(slot,op->value,op->reference);
                }
            }
            OUT(0,1);
        case METHOD(DEVICE,64):
            if (a>=16) fail(a,"Texture slot");
            if (vs.textures[a]) ++object(vs.textures[a])->refs;
            D(b)=vs.textures[a]; OUT(0,3);
        case METHOD(DEVICE,65):
            if (a>=16) fail(a,"Texture slot");
            set_value(vs.textures+a,b,true); OUT(0,3);
        case METHOD(DEVICE,66):
            if (a>=8 || b>=64) fail(a,"Texture state out of range");
            D(c)=vs.stage_states[a][b]; OUT(0,4);
        case METHOD(DEVICE,67):
            if (a>=8 || b>=64) fail(a,"Texture state out of range");
            set_value(&vs.stage_states[a][b],c,false); OUT(0,4);
        case METHOD(DEVICE,68):
            if (a>=16 || b>=32) fail(a,"Sampler state out of range");
            D(c)=vs.sampler_states[a][b]; OUT(0,4);
        case METHOD(DEVICE,69):
            if (a>=16 || b>=32) fail(a,"Sampler state out of range");
            set_value(&vs.sampler_states[a][b],c,false); OUT(0,4);
        case METHOD(DEVICE,82):
            if (!vs.stream || !vs.indices || !target || !vs.stride || vs.offset>=object(vs.stream)->bytes)
                fail(va,"Missing indexed draw state");
            backing(object(target))->drawn=1;
            OUT(0,7);
        case METHOD(DEVICE,89): set_value(&vs.fvf,a,false); OUT(0,2);
        case METHOD(DEVICE,90): D(a)=vs.fvf; OUT(0,2);
        case METHOD(DEVICE,92): set_value(&vs.vertex_shader,a,true); OUT(0,2);
        case METHOD(DEVICE,107): set_value(&vs.pixel_shader,a,true); OUT(0,2);
        case METHOD(DEVICE,93):
        case METHOD(DEVICE,108): {
            U32 shader=va==METHOD(DEVICE,93)?vs.vertex_shader:vs.pixel_shader;
            if (shader) ++object(shader)->refs;
            D(a)=shader;
            OUT(0,2);
        }
        case METHOD(DEVICE,94):
        case METHOD(DEVICE,95):
        case METHOD(DEVICE,109):
        case METHOD(DEVICE,110): {
            if (a>=256 || c>256-a) fail(va,"Shader constant bounds");
            U32 *slot=vs.uniforms[va>=METHOD(DEVICE,109)][a];
            if (va==METHOD(DEVICE,94) || va==METHOD(DEVICE,109)) {
                for(U32 i=0;i<c*4;i++) set_value(&slot[i],D(b+4*i),false);
            }
            else memcpy(address(b,c*16),slot,c*16);
            OUT(0,4);
        }
        case METHOD(DEVICE,100):
            if (a) fail(a,"Unexpected stream index");
            set_value(&vs.stream,b,true); set_value(&vs.offset,c,false); set_value(&vs.stride,d,false);
            OUT(0,5);
        case METHOD(DEVICE,104):
            set_value(&vs.indices,a,true); OUT(0,2);
        case METHOD(DEVICE,91):
        case METHOD(DEVICE,106): {
            U32 end=a+4;
            if (((D(a)>>8)&255)<2) fail(D(a),"Legacy shader version");
            while (D(end)!=0xffff) {
                U32 token=D(end);
                if (end-a>4*1024*1024) fail(a,"Missing shader terminator");
                U32 length=(token&0xffff)==0xfffe ? (token>>16)&0x7fff : (token>>24)&15;
                end+=(length+1)*4;
            }
            D(b)=rv(SHADER);
            Resource *shader=object(D(b));
            shader->bytes=end+4-a;
            shader->buffer=allocate(shader->bytes,false);
            memcpy(address(shader->buffer,shader->bytes),address(a,shader->bytes),shader->bytes);
            OUT(0,3);
        }
        case METHOD(STATE_BLOCK,3):
        case METHOD(SHADER,3):
        case METHOD(TEXTURE,3):
        case METHOD(SURFACE,3):
        case METHOD(VERTEX,3):
        case METHOD(INDEX,3):
            ++object(device_id)->refs;
            D(a)=device_id;
            OUT(0,2);
        case METHOD(SHADER,4):
            if (a && D(b)<o->bytes) OUT(0x8876086c,3);
            if (a) memcpy(address(a,o->bytes),address(o->buffer,o->bytes),o->bytes);
            D(b)=o->bytes;
            OUT(0,3);
        case METHOD(TEXTURE,11): {
            U32 old=o->level; o->level=a<o->levels?a:o->levels-1; OUT(old,2);
        }
        case METHOD(TEXTURE,12): OUT(o->level,1);
        case METHOD(TEXTURE,13): OUT(o->levels,1);
        case METHOD(TEXTURE,17): desc(level(o,a),b); OUT(0,3);
        case METHOD(TEXTURE,18): {
            U32 p=rv(SURFACE);
            Resource *surface=object(p);
            *surface=*level(o,a); surface->kind=SURFACE; surface->vtable=tables[SURFACE];
            surface->refs=1; surface->parent=o->mip[a]; ++object(surface->parent)->refs; D(b)=p;
            OUT(0,3);
        }
        case METHOD(TEXTURE,19):
            lock_rect(level(o,a),b,c); OUT(0,5);
        case METHOD(TEXTURE,20): level(o,a)->locked=0; OUT(0,2);
        case METHOD(SURFACE,12): desc(o,a); OUT(0,2);
        case METHOD(SURFACE,13): lock_rect(o,a,b); OUT(0,4);
        case METHOD(SURFACE,14): o->locked=0; OUT(0,1);
        case METHOD(VERTEX,11):
        case METHOD(INDEX,11):
            if (a+b>o->bytes || o->locked) fail(a,"Invalid buffer lock");
            o->locked=1; D(c)=o->buffer+a; OUT(0,5);
        case METHOD(VERTEX,12):
        case METHOD(INDEX,12):
            o->locked=0; OUT(0,1);
        default: fail(va,"Unknown texture method");
    }
}

void checkpoint_video(Checkpoint *p) {
    PRESERVE(p,recording);
    PRESERVE(p,tables);
    PRESERVE(p,backbuffer);
    PRESERVE(p,device_id);
    PRESERVE(p,driver);
    PRESERVE(p,parameters);
    PRESERVE(p,target);
    PRESERVE(p,depth);
    PRESERVE(p,in_scene);
    PRESERVE(p,vs);
}
