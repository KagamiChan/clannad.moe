#include "host.h"

// Local WMV timing for both original video drivers.
enum { CHILD = 0x101, WM_CREATE=1, WM_DESTROY=2, WM_CLOSE=16, WM_NCCREATE=129 };
static struct {
    U32 duration, started, target, w, h, left, right;
    bool open, playing;
} media;
static struct {
    U32 procedure, owner, property, style, exstyle, x, y, w, h;
    bool exists,activex;
} child;

static U64 read_qword(FILE *f) {
    U64 v;
    if (fread(&v,8,1,f)!=1) fail(0,"Truncated ASF object");
    return v;
}
static U32 media_length(FILE *f) {
    static const U8 header[]={0x30,0x26,0xb2,0x75,0x8e,0x66,0xcf,0x11,0xa6,0xd9,0,0xaa,0,0x62,0xce,0x6c};
    static const U8 properties[]={0xa1,0xdc,0xab,0x8c,0x47,0xa9,0xcf,0x11,0x8e,0xe4,0,0xc0,0xc,0x20,0x53,0x65};
    U8 guid[16];
    if (fread(guid,16,1,f)!=1 || memcmp(guid,header,16)) fail(0,"Expected ASF header");
    U64 end=read_qword(f);
    for (U64 pos=30; pos<end;) {
        if (pos>INT32_MAX || fseek(f,(long)pos,SEEK_SET) || fread(guid,16,1,f)!=1)
            fail(0,"Invalid ASF header");
        U64 size=read_qword(f);
        if (size<24 || size>end-pos) fail(0,"Invalid ASF object length");
        if (!memcmp(guid,properties,16)) {
            if (size<104 || fseek(f,40,SEEK_CUR)) fail(0,"Truncated file properties");
            U64 duration=read_qword(f)/10000;
            read_qword(f); // Send duration.
            U64 preroll=read_qword(f);
            if (duration<=preroll || duration-preroll>UINT32_MAX) fail(0,"Invalid movie duration");
            return (U32)(duration-preroll);
        }
        pos+=size;
    }
    fail(0,"No ASF file properties");
}

// The default Steam profile uses an embedded IWMPPlayer2. Keep the
// application's own ATL client, interface queries, original play-state
// translation (0x5cb600), wait logic and destruction order. The headless
// device only supplies the Windows side of these calls.
enum { HOST=1, PLAYER, PLAYER2, CONTROLS, SETTINGS, INTERFACE_COUNT };
#define METHOD(id,offset) (0xf3000000u+((id)<<8)+(offset)/4)
static U32 interfaces[INTERFACE_COUNT], tables[INTERFACE_COUNT];
static struct {
    U32 refs[INTERFACE_COUNT], volume, ui_mode;
    bool created, enabled, context, stretch, ready;
} player;

static U32 acquire(U32 id) {
    if (!interfaces[id]) {
        U32 table=tables[id]=allocate(48*4,false);
        for (U32 n=0;n<48;++n) D(table+4*n)=METHOD(id,n*4);
        interfaces[id]=allocate(4,false);
        D(interfaces[id])=table;
    }
    ++player.refs[id];
    return interfaces[id];
}

// SZZC is a texture movie. Keep the engine's playback clock and completion
// flag (0x5f4617), but expose no frames for upload without a Theora stream.
bool silent_omv(Abi *r,U32 va) {
    if (!getenv("SIGLUS_MEDIA_DIR")) return false;
    U32 decoder=r->ecx.u;
    if (va==0x6e2930) {
        char path[4096];
        if (!resource(string_data(ARG(1)),path) || strcmp(path,":szzc.omv")) return false;
        D(decoder+0xc0)=1;
        D(decoder+0xc4)=2;
        D(decoder+0xc8)=640;
        D(decoder+0xcc)=480;
        D(decoder+0xd8)=7200;
        D(decoder+0xdc)=240000;
        r->eax.u=1;
        r->esp.u+=16;
    } else {
        if (!D(decoder+0xc0) || D(decoder+0x308)) return false;
        r->eax.u=0;
        r->esp.u+=4;
    }
    return true;
}

static void open_media(U32 name) {
    char path[4096];
    if (media.open || !resource(name,path)) fail(name,"Invalid movie path");
    if (!strcmp(path,":op00.wmv")) {
        // Preserve the Steam opening's timeline and normal skip handling.
        media.duration=152818;
    } else {
        FILE *f=fopen(path,"rb");
        if (!f) fail(name,"Cannot read movie file");
        media.duration=media_length(f);
        fclose(f);
    }
    media.open=true;
}

// On Windows the decoder reports Transitioning before Playing. Freeze
// the logical clock while opening the file, then run the media timeline
// from the first frame boundary at which the control is ready.
void movie_ready(void) {
    if (!child.activex || !media.open || player.ready) return;
    player.ready=true;
    media.playing=true;
    media.started=tick_ms;
    printf("movie-length %u\n",media.duration);
}

static U32 bstr(U32 source,U32 units) {
    if (units>0x7ffffffc) fail(units,"BSTR too large");
    U32 b=allocate(2*units+6,true);
    D(b)=units*2;
    if (source && units) memcpy(storage+b+4,address(source,units*2),units*2);
    return b+4;
}

static void player_call(Abi *r,U32 va) {
    U32 self=ARG(1),arg=ARG(2),id=(va>>8)&255;
    if (!id || id>=INTERFACE_COUNT || !player.refs[id] || self!=interfaces[id])
        fail(va,"Unknown media interface");
    switch (va&255) {
        case 0: {
            U32 result=ARG(3);
            if (id==HOST && arg==0xaf24ec) D(result)=acquire(HOST);
            else if (id==PLAYER && arg==0xaf2e48) D(result)=acquire(PLAYER);
            else if (id==PLAYER && arg==0xaf2e38) D(result)=acquire(PLAYER2);
            else fail(arg,"Unexpected media interface query");
            OUT(0,3);
        }
        case 1: OUT(++player.refs[id],1);
        case 2: OUT(--player.refs[id],1);
    }
    switch(va) {
        case METHOD(HOST,0xc): {
            char clsid[64];
            text(arg,clsid,sizeof clsid);
            if (strcmp(clsid,"{6BF52A52-394A-11d3-B153-00C04F79FAA6}") ||
                ARG(3)!=CHILD || ARG(4) || player.created) fail(va,"Unexpected ActiveX control");
            player.created=true;
            OUT(0,4);
        }
        case METHOD(PLAYER2,0x88): player.ui_mode=arg; OUT(0,2);
        case METHOD(PLAYER2,0x84): player.context=arg!=0; OUT(0,2);
        case METHOD(PLAYER2,0x74): player.enabled=arg!=0; OUT(0,2);
        case METHOD(PLAYER2,0x94): player.stretch=arg!=0; OUT(0,2);
        case METHOD(PLAYER2,0x30): D(arg)=acquire(CONTROLS); OUT(0,2);
        case METHOD(PLAYER2,0x34): D(arg)=acquire(SETTINGS); OUT(0,2);
        case METHOD(SETTINGS,0x64): player.volume=arg; OUT(0,2);
        case METHOD(PLAYER2,0x24): open_media(arg); OUT(0,2);
        case METHOD(PLAYER2,0x2c):
            if (media.playing && tick_ms-media.started>=media.duration) media.playing=false;
            D(arg)=!media.open ? 1 : !player.ready ? 9 : media.playing ? 3 : 8;
            OUT(0,2);
        case METHOD(CONTROLS,0x24): media.playing=false; OUT(0,1);
        case METHOD(PLAYER2,0x1c):
        case METHOD(PLAYER,0x1c):
            memset(&media,0,sizeof media);
            OUT(0,1);
        default: fail(va,"Unbound player method");
    }
}

static void mci(U32 input,U32 result,U32 count) {
    char command[4096];
    text(input,command,sizeof command);
    if (!strncmp(command,"open \"",6)) {
        char *end=strchr(command+6,'"');
        if (!end || strcmp(end,"\" type MPEGVideo alias SiglusMCIMovie wait") || media.open)
            fail(input,"Unexpected MCI open command");
        *end=0;
        U32 name=u16(command+6);
        open_media(name);
        release(name);
        printf("movie-length %u\n",media.duration);
        return;
    }
    if (!media.open) fail(input,"MCI device is closed");
    if (!strcmp(command,"status SiglusMCIMovie mode wait")) {
        if (media.playing && tick_ms-media.started>=media.duration) media.playing=false;
        const char *value=media.playing?"playing":"stopped";
        if (!result || count<=strlen(value)) fail(input,"MCI status buffer too short");
        do { W(result)=*value; result+=2; } while (*value++);
    } else if (!strcmp(command,"play SiglusMCIMovie")) {
        media.playing=true;
        media.started=tick_ms;
    } else if (!strcmp(command,"close SiglusMCIMovie wait")) {
        memset(&media,0,sizeof media);
    } else if (sscanf(command,"window SiglusMCIMovie handle %u wait",&media.target)==1) {
        if (media.target!=CHILD || !child.exists) fail(input,"Missing movie window");
    } else if (sscanf(command,"put SiglusMCIMovie destination at 0 0 %u %u wait",&media.w,&media.h)==2) {
        if (!media.w || !media.h) fail(input,"Empty movie rectangle");
    } else if (sscanf(command,"setaudio SiglusMCIMovie left volume to %u",&media.left)!=1 &&
               sscanf(command,"setaudio SiglusMCIMovie right volume to %u",&media.right)!=1) {
        fail(input,"Unrecognized MCI command");
    }
}

static U32 message(Abi *r,U32 msg,U32 w,U32 l) {
    if (!child.exists || !child.procedure) fail(msg,"No movie window");
    return CALL(r,child.procedure,0,CHILD,msg,w,l);
}
static void destroy(Abi *r) {
    message(r,WM_DESTROY,0,0);
    child.exists=false;
    child.property=0;
}
void movie(Abi *r,U32 va) {
    if ((va&0xffff0000u)==0xf3000000u) { player_call(r,va); return; }
    U32 a=ARG(1),b=ARG(2),c=ARG(3),d=ARG(4);
    switch (va) {
        case API_SysAllocString: OUT(a?bstr(a,length16(a)):0,1);
        case API_SysAllocStringLen: OUT(bstr(a,b),2);
        case API_SysStringLen: OUT(a?D(a-4)/2:0,1);
        case API_SysFreeString: if (a) release(a-4); OUT(0,1);
        case API_MoveWindow:
            if (a!=CHILD || !child.exists) fail(a,"Unknown movie window");
            child.x=b; child.y=c; child.w=d; child.h=ARG(5);
            OUT(1,6);
        case API_mciSendStringW: mci(a,b,c); OUT(0,4);
        case API_UnregisterClassW:
            OUT(!child.exists,2);
        case API_LoadIconW: OUT(b,2);
        case API_CreateWindowExW: {
            char name[256];
            text(b,name,sizeof name);
            if (child.exists || ARG(9)!=0x100) fail(va,"Invalid movie parent");
            child.activex=!strcmp(name,"AtlAxWin120");
            if (!child.activex && strcmp(name,"siglus_engine_movie_wnd"))
                fail(va,"Unexpected child window");
            child.exists=true;
            child.procedure=0x6bfec0;
            child.owner=ARG(9);
            child.exstyle=a;
            child.style=d;
            child.x=ARG(5); child.y=ARG(6); child.w=ARG(7); child.h=ARG(8);
            if (child.activex) OUT(CHILD,12);
            U32 create=allocate(48,false);
            U32 fields[]={ARG(12),ARG(11),ARG(10),ARG(9),ARG(8),ARG(7),ARG(6),ARG(5),d,c,b,a};
            memcpy(storage+create,fields,sizeof fields);
            if (!message(r,WM_NCCREATE,0,create) || message(r,WM_CREATE,0,create)==UINT32_MAX)
                fail(va,"Original child window rejected creation");
            release(create);
            OUT(CHILD,12);
        }
        case API_GetPropW: OUT(a==CHILD?child.property:0,2);
        case API_SetPropW: child.property=c; OUT(1,3);
        case API_RemovePropW: { U32 old=child.property; child.property=0; OUT(old,2); }
        case API_GetWindowLongW:
            if (b==4) OUT(0,2);
            if ((I32)b==-8) OUT(child.owner,2);
            if ((I32)b==-4) OUT(child.procedure,2);
            if ((I32)b==-16) OUT(child.style,2);
            if ((I32)b==-20) OUT(child.exstyle,2);
            fail(b,"Unknown child window attribute");
        case API_SetWindowLongW: {
            if ((I32)b!=-4) fail(b,"Unknown window property");
            U32 old=child.procedure;
            child.procedure=c;
            OUT(old,3);
        }
        case API_GetWindowRect:
        case API_GetClientRect: {
            U32 x=va==API_GetClientRect?0:child.x,y=va==API_GetClientRect?0:child.y;
            D(b)=x; D(b+4)=y; D(b+8)=x+child.w; D(b+12)=y+child.h;
            OUT(1,2);
        }
        case API_EnableWindow: {
            bool disabled=(child.style&0x08000000)!=0;
            if (b) child.style&=~0x08000000u; else child.style|=0x08000000;
            if (!child.activex && disabled==!!b) message(r,10,b,0);
            OUT(disabled,2);
        }
        case API_IsWindowEnabled: OUT(!(child.style&0x08000000),1);
        case API_IsWindow: OUT(child.exists,1);
        case API_SetWindowPos: {
            U32 flags=ARG(7);
            if (!(flags&1)) { child.w=ARG(5); child.h=ARG(6); }
            if (!(flags&2)) { child.x=c; child.y=d; }
            if (flags&64) child.style|=0x10000000;
            if (flags&128) child.style&=~0x10000000u;
            OUT(1,7);
        }
        case API_ShowWindow: {
            bool visible=(child.style&0x10000000)!=0;
            if (b) child.style|=0x10000000; else child.style&=~0x10000000u;
            if (!child.activex && visible!=!!b) message(r,24,!!b,0);
            OUT(visible,2);
        }
        case API_SendMessageW:
            if (child.activex && a==CHILD && child.exists) {
                if (b==D(0xbac3e0)) OUT(acquire(HOST),4);
                if (b==D(0xbac3dc) && player.created) OUT(acquire(PLAYER),4);
                fail(b,"Unknown ActiveX message");
            }
            OUT(message(r,b,c,d),4);
        case API_DefWindowProcW:
            if (a==CHILD && b==WM_CLOSE) destroy(r);
            OUT(b==WM_NCCREATE,4);
        case API_DestroyWindow:
            if (a!=CHILD || !child.exists) fail(a,"Missing child window");
            if (child.activex) {
                for (U32 id=1; id<INTERFACE_COUNT; ++id)
                    if (player.refs[id]) fail(id,"Live media interface at destruction");
                memset(&child,0,sizeof child);
                memset(&player,0,sizeof player);
            } else destroy(r);
            OUT(1,1);
        default: fail(va,"Unbound movie service");
    }
}

void checkpoint_movie(Checkpoint *p) {
    PRESERVE(p,media);
    PRESERVE(p,child);
    PRESERVE(p,interfaces);
    PRESERVE(p,tables);
    PRESERVE(p,player);
}
