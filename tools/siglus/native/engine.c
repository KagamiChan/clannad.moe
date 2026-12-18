#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#undef OUT
#endif
#include "host.h"

static U32 read32(U32 p) { return D(p); }
static U32 global32(U32 p) { return D(p); }
static U16 read16(U32 p) { return W(p); }
static U8 read8(U32 p) { return B(p); }
#define db_text text
static void option_text(U32 p, char *out, U32 size) { text(string_data(p),out,size); }
static U32 random_state(void) { return D(0x10414); }
static U32 active_menu(void *context) { return CALL((Abi *)context,0x64da40,0); }
#define SIGLUS_PERSISTENT_SNAPSHOT 1
#include "../session.h"

enum { WINDOW=0x100, DEFAULT_TEB=0x20000 };
U32 next_mix,width,height,frame_wait;
extern void position_cursor(U32 x,U32 y);
extern void section_69b90b(Abi *), section_69b982(Abi *), section_67ceda(Abi *);
extern void section_640f11(Abi *), section_640f31(Abi *);

extern void section_629add(Abi *), section_62a029(Abi *), section_62aa2c(Abi *);
extern void section_62aae6(Abi *), section_62af95(Abi *);

static void load_game(Abi *r) {
    D(0x4ebe3a8)=0x400000;
    assign_string(r,0x4ebe3c8,directory);
    Abi app=*r;
    app.ebp.u=app.esp.u-8;
    app.esp.u=app.ebp.u-0x50;
    section_69b90b(&app);
    // 0x69b984 calls the original time64 and 0x69b98d seeds its CRT.
    section_69b982(&app);
    if (app.esp.u!=app.ebp.u-0x50 || !app.ecx.u) fail(0x69ba31,"Engine construction failed");
    app.ebp.u=app.esp.u-8;
    app.esp.u=app.ebp.u-0x80;
    section_67ceda(&app);
    engine=D(0xbac504);
    config=D(0xbac510);
    script=engine+0x4af9c;
    width=D(config+0x7c);
    height=D(config+0x80);
    // Use the stack frame and register contract of 0x629ab0. Its compiled
    // regions retain the original branches, counters and initialization order.
    Abi boot=*r;
    boot.ecx.u=engine;
    boot.ebp.u=boot.esp.u-8;
    boot.esp.u=boot.ebp.u-0x110;
    section_629add(&boot);
    if (!(U8)CALL(&boot,0x62b090,0)) fail(0x62b090,"Resource startup failed");
    assign_string(&boot,D(0xbac4d8)+0x48,"siglus-session");
    section_62a029(&boot);
    if (!(U8)CALL(&boot,0x684f00,engine+0x4a580)) fail(0x684f00,"Flag setup failed");
    CALL(&boot,0x65f400,0); // Original user-data request with no active Steam session.
    if (!(U8)CALL(&boot,0x62cdb0,0)) fail(0x62cdb0,"Device discovery failed");
    D(0x4ebe3ac)=WINDOW;
    D(D(0xbac454)+4)=WINDOW;
    section_62aa2c(&boot);
    // The host supplies the window and schedules the original audio worker.
    if (!(U8)CALL(&boot,0x6e1c90,0,WINDOW)) fail(0x6e1c90,"Audio startup failed");
    CALL(&boot,0x6e4050,0);
    CALL(&boot,0x6c1a60,D(0xbac454),1);
    section_62aae6(&boot);
    section_62af95(&boot);
    if (boot.esp.u!=r->esp.u-0x118 || boot.edi.u!=engine)
        fail(0x629ab0,"Invalid startup frame");
    printf("Native loader: %u scenes, %u names, %u databases\n",
           D(D(script+0x10)+80),D(script+0x40),D(D(0xbac478)+0xb0));
    // Original WinMain's frame-local engine pointer and frame size.
    r->ebp.u=r->esp.u-8;
    r->esp.u=r->ebp.u-0x2f0;
    D(r->ebp.u-0x2b8)=engine;
    section_640f11(r);
    if (!D(script+0x60) || D(script+0x64)>=D(D(script+0x10)+80))
        fail(0x65db30,"Scene startup failed");
}

bool inspect_enabled;
void inspect_instruction(U32 active) { report_instruction(active); }

static Abi audio={.teb=DEFAULT_TEB,.cw=0x027f};
void advance_to(U32 target) {
    while (next_mix<=target) {
        tick_ms=next_mix;
        indirect(&audio,0x6dfb80);
        if (next_mix<=tick_ms) fail(0x6dfb80,"Mixer did not schedule its next tick");
    }
    tick_ms=target;
}

static void check_omv(Abi *r) {
    U32 decoder=allocate(0x310,true);
    CALL(r,0x6e23d0,decoder);
    U32 path=new_string(r,"mov\\SZZC.omv");
    if (!(U8)CALL(r,0x6e2930,decoder,path,0,0)) fail(0x6e2930,"OMV open failed");
    U32 pixels=allocate(4*omv_size(decoder),true);
    for (U32 n=0;n<D(decoder+0x11c);++n) {
        U32 frame=CALL(r,0x6e3910,decoder,omv_time(decoder,n),0);
        if (frame!=n || !(U8)CALL(r,0x6e39e0,decoder,frame,pixels,4*D(decoder+0xc8),0,n==0,0))
            fail(0x6e39e0,"OMV frame decode failed");
        report_omv(decoder,pixels,frame);
    }
    CALL(r,0x6e2460,decoder);
    release(pixels);
    release(decoder);
}

int run_engine(Abi *r) {
    load_game(r);
    if (getenv("SIGLUS_MEDIA_CHECK")) {
        U32 movie=engine+0x62538;
        CALL(r,0x5cac60,movie,new_string(r,"OP00"),0,0,width,height);
        printf("movie-state %u\n",CALL(r,0x5cb350,movie));
        movie_ready();
        CALL(r,0x5cacb0,movie);
        check_omv(r);
        return 0;
    }
    printf("local state initialized scene=%u\n",D(script+0x64));
    audio.esp.u=0x6ffff00;
    D(audio.teb)=0xffffffff;
    D(audio.teb+0x2c)=audio.teb+0x100;
    D(audio.teb+0x100)=audio.teb+0x200;
    Q(audio.teb+0x200)=Q(0x4ecf000);
    push(&audio,0x4ebe300);
    push(&audio,0);
    extern U16 keys[256];
    keys[17]=keys[162]=0x8000;
    CALL(r,0x6b2940,0,0x100,17,1);
    U32 title_name=new_string(r,"_system_title");
    U32 title=CALL(r,0x6980b0,script,title_name);
    inspect_enabled=configure_inspection(getenv("SIGLUS_INSTRUCTIONS"),getenv("SIGLUS_DISPATCH")!=NULL);
    configure_watch(getenv("SIGLUS_WATCH"));
    Session session={.trace=getenv("SIGLUS_TRACE")!=NULL,.prompt=getenv("SIGLUS_PROMPT")!=NULL};
    track_history=getenv("SIGLUS_HISTORY")!=NULL;
    session.clock_units=1000;
    session.checkpoints=getenv("SIGLUS_CHECKPOINTS")!=NULL;
    U32 start_step=0;
    const char *load_path=getenv("SIGLUS_LOAD_STATE");
    if (load_path && *load_path) {
        int trace=session.trace, prompt=session.prompt, checkpoints=session.checkpoints;
        load_state_file(load_path,&session,r);
        session.trace=trace;
        session.prompt=prompt;
        session.checkpoints=checkpoints;
        if (!emit_restored_boundary(&session,r)) return 0;
        start_step=session.step+1;
        if (session.click==session.step+2) position_cursor(session.x,session.y);
    }
    for (U32 step=start_step;step<FRAME_LIMIT;++step) {
        inspect_frame=step;
        U32 target=session.now=(U32)(session.clock_units/60);
        advance_to(target);
        U32 click=session.click;
        int event=return_input(&session,step);
        if (event==CTRL_UP || event==CTRL_DOWN) {
            bool down=event==CTRL_DOWN;
            keys[17]=keys[162]=down?0x8000:0;
            CALL(r,0x6b2940,0,down?0x100:0x101,17,down?1:0xc0000001);
        } else if (event==RIGHT_DOWN || event==RIGHT_UP) {
            bool down=event==RIGHT_DOWN;
            keys[2]=down?0x8000:0;
            CALL(r,0x6b2940,0,down?0x204:0x205,down?2:0,session.x|(session.y<<16));
        }
        if (click && (step==click || step==click+1)) {
            bool down=step==click;
            keys[1]=down?0x8000:0;
            CALL(r,0x6b2940,0,down?0x201:0x202,down?1:0,session.x|(session.y<<16));
        }

        frame_wait=0;
        section_640f31(r);
        if (r->esp.u!=r->ebp.u-0x2f0) fail(0x640f31,"Unbalanced event loop");
        if (B(D(0xbac4a0)+0x1eb)) fail(0x64143f,"Application requested close");
        movie_ready();
        session.clock_units += (tick_ms-session.now)*60;
        session.now=tick_ms;
        // Rendering is paced at 60 Hz. Original Sleep calls can extend a frame.
        session.clock_units += frame_wait>16 ? 60*frame_wait : 1000;
        if (!observe_frame(&session,step,title,r,next_mix,frame_wait)) return 0;
        step=session.step;
        if (session.click==step+2) position_cursor(session.x,session.y);
    }
    fail(FRAME_LIMIT,"Frame limit");
}

static void checkpoint_host(Checkpoint *p, void *context) {
    PRESERVE(p,*(Abi *)context);
    checkpoint_audio(p);
    checkpoint_gdi(p);
    checkpoint_movie(p);
    checkpoint_storage(p);
    checkpoint_video(p);
    PRESERVE(p,audio);
    PRESERVE(p,next_mix);
    PRESERVE(p,frame_wait);
    PRESERVE(p,tick_ms);
    // Open resources add a variable number of path records. Visit them
    // last so the heap keeps the same region index for page comparisons.
    checkpoint_device(p);
}
