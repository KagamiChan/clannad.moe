// Exercise the display backing store without starting a story session.
#include "../storage.c"
#include "../video.c"
#include <assert.h>

U32 width, height;
static bool expect_readback_error;

_Noreturn void fail(U32 at, const char *reason) {
    if (expect_readback_error && !strcmp(reason,"Rendered pixel readback requires rasterization")) {
        puts("Display allocation, lock, alias, mask and readback tests passed");
        exit(0);
    }
    fprintf(stderr,"%x %s\n",at,reason);
    exit(1);
}

// The unit cannot invoke unrelated platform services.
U32 u16(const char *s) { abort(); }
U32 invoke(Abi *r,U32 pc,U32 self,const U32 *args,unsigned count) { abort(); }
void preserve(Checkpoint *p,void *data,size_t bytes) { abort(); }

int main(void) {
    initialize_storage();
    U32 result=0x2000, rect=0x2010;
    // Grow past several commit boundaries and reuse a dirty block.
    U32 id=picture(SURFACE,2048,1024,21,1,0);
    Resource *o=object(id);
    memset(address(o->buffer,o->bytes),0xaa,o->bytes);
    drop(id);
    id=picture(SURFACE,2048,1024,21,1,0);
    o=object(id);
    D(rect)=7; D(rect+4)=6;
    D(rect+8)=9; D(rect+12)=8;
    lock_rect(o,result,rect);
    assert(D(result)==8192 && D(result+4)==o->buffer+6*8192+7*4);
    for (U32 i=0;i<o->bytes;i+=4) assert(!D(o->buffer+i));
    o->locked=0;
    D(o->buffer)=0x12345678;
    clear_surface(id,0xab,0xff);
    lock_rect(o,result,0);
    assert(D(o->buffer)==0x123456ab && D(o->buffer+4)==0xab);
    o->locked=0;
    drop(id);

    U32 base=picture(TEXTURE,8,8,21,2,0);
    Resource *texture=object(base);
    texture->mip[0]=base;
    texture->mip[1]=picture(TEXTURE,4,4,21,2,0);
    texture->levels=2;
    Resource *mip=level(texture,1);
    memset(address(mip->buffer,mip->bytes),0x55,mip->bytes);
    Abi state={0};
    state.esp.u=0x3000;
    D(0x3004)=base; D(0x3008)=1; D(0x300c)=0x2020;
    video(&state,METHOD(TEXTURE,18));
    U32 surface=D(0x2020);
    clear_surface(surface,0xbeef0000,0xffff0000);
    lock_rect(object(surface),result,0);
    assert(D(result+4)==mip->buffer && D(mip->buffer)==0xbeef0000);
    D(mip->buffer)=77;
    object(surface)->locked=0;
    lock_rect(mip,result,0);
    assert(D(mip->buffer)==77);
    mip->locked=0;
    lock_rect(texture,result,0);
    assert(!D(texture->buffer));
    texture->locked=0;
    mip->drawn=1;
    clear_surface(surface,42,UINT32_MAX);
    lock_rect(mip,result,0);
    assert(D(mip->buffer)==42);
    mip->locked=0;
    mip->drawn=1;
    expect_readback_error=true;
    lock_rect(object(surface),result,0);
    return 1;
}
