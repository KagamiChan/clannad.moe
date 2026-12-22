#include "host.h"
#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <strings.h>
#include <sys/stat.h>
#include <time.h>
#include <wchar.h>

extern U32 next_mix,width,height;
static U64 start_epoch_ms;
static U64 epoch_ms(void) {
    if (!start_epoch_ms) {
        const char *arg=getenv("SIGLUS_EPOCH");
        start_epoch_ms=1000*(arg?strtoull(arg,NULL,10):(U64)time(NULL));
    }
    return start_epoch_ms+tick_ms;
}
// Desktop bounds measured on the Windows reference. The client area is
// selected independently by the engine's 0x616b90 scaling routine.
enum { DESKTOP_WIDTH=2560, DESKTOP_HEIGHT=1440 };
static U32 last_error;
static U32 window_title;
static U32 main_style=0x80000000u, main_x, main_y, outer_w, outer_h;
enum { FILE_BASE=0x10000, SEM_BASE=0x20000, MAX_OPEN=2048 };
static FILE *files[MAX_OPEN];
static char opened_paths[MAX_OPEN][4096];
static char window_messages[16][128];
static U32 message_count,next_atom=1;
// The engine checks for a stale movie marker, writes "playing", then
// deletes it on close. Keep that file private to this one session.
enum { MOVIE_FILE=0x30000 };
static struct { bool exists,opened; U32 pos,len; U8 data[32]; } marker;
static bool movie_marker(U32 name) {
    char path[4096];
    text(name,path,sizeof path);
    return !strcmp(path,"siglus-session\\movie.dat");
}
static struct { U32 count,limit; } semaphores[MAX_OPEN];

static FILE *file(U32 number) {
    U32 index=number-FILE_BASE;
    if (index>=MAX_OPEN || !files[index]) fail(number,"Unknown resource");
    return files[index];
}
// The engine probes several optional files. Preserve its "missing" return
// while distinguishing an OS error from an absent resource in diagnostics.
static void resource_error(const char *operation,const char *path) {
    int code=errno;
    if (code && code!=ENOENT && code!=ENOTDIR)
        fprintf(stderr,"%s '%s' at %u ms: %s (errno %d)\n",
                operation,path,tick_ms,strerror(code),code);
}

// Keep the logical name in snapshots. A new process owns a new backing file.
static FILE *open_resource(const char *path) {
    if (*path!=':') return fopen(path,"rb");
#ifdef _WIN32
    const wchar_t *dir=_wgetenv(L"SIGLUS_MEDIA_DIR");
    wchar_t file[4096];
    if (!dir || swprintf(file,4096,L"%ls/%hs",dir,path+1)<0) return NULL;
    return _wfopen(file,L"rb");
#else
    const char *dir=getenv("SIGLUS_MEDIA_DIR");
    char file[4096];
    if (!dir || snprintf(file,sizeof file,"%s/%s",dir,path+1)>=sizeof file) return NULL;
    return fopen(file,"rb");
#endif
}

static bool placeholder(const char *rel,char *output) {
    const char *ext=strrchr(rel,'.');
    if (!ext || !getenv("SIGLUS_MEDIA_DIR")) return false;
    if (!strncasecmp(rel,"g00/",4) && !strcasecmp(ext,".g00")) {
        // System event probes must remain absent (otherwise startup changes).
        if (!strncasecmp(rel,"g00/___syseve_",14)) return false;
        if (!strncasecmp(rel,"g00/stt_mi",10) && rel[10]>='0' && rel[10]<='7' && !strcasecmp(rel+11,"0.g00"))
            sprintf(output,":stt_mi%c0.g00",rel[10]);
        else if (!strcasecmp(rel,"g00/_system_button_yes_zh.g00") || !strcasecmp(rel,"g00/_system_button_no_zh.g00"))
            strcpy(output,":dialog.g00");
        else strcpy(output,":blank.g00");
    } else if (!strncasecmp(rel,"gan/",4) && !strcasecmp(ext,".gan"))
        strcpy(output,":blank.gan");
    else if ((!strncasecmp(rel,"bgm/",4) || !strncasecmp(rel,"wav/",4)) && !strcasecmp(ext,".nwa"))
        strcpy(output,":silent.nwa");
    else if (!strcasecmp(rel,"mov/op00.wmv"))
        strcpy(output,":op00.wmv");
    else if (!strcasecmp(rel,"mov/szzc.omv"))
        strcpy(output,":szzc.omv");
    else return false;
    return true;
}

bool resource(U32 name,char output[4096]) {
    char path[4096];
    text(name,path,sizeof path);
    for (char *s=path;*s;s++) if (*s=='\\') *s='/';
    const char *rel=path;
    size_t root=strlen(directory);
    if (!strncasecmp(path,directory,root) && path[root]=='/') {
        rel=path+root;
        while (*rel=='/') ++rel;
    }
    if (!strncmp(rel,"./",2)) rel+=2;
    if (*rel=='/' || strchr(rel,':') || strstr(rel,"..") ||
        !strncasecmp(rel,"savedata",8) || !strncasecmp(rel,"siglus-session",14)) return false;
    if (placeholder(rel,output)) return true;
    int n=snprintf(output,4096,"%s/%s",directory,rel);
    if (n<0 || n>=4096) fail(name,"Resource path too long");
#if !defined(_WIN32)
    // Archive names use Windows case folding even on a case-sensitive disk.
    struct stat st;
    if (!stat(output,&st)) return true;
    // Each installation is read-only during a session. Reuse the spelling
    // of a successful case-insensitive lookup. A collision simply repeats
    // the directory walk. Opening and reading still go through the OS.
    enum { SLOTS=2048 };
    static char *names[SLOTS];
    U32 hash=0;
    for (const unsigned char *c=(const unsigned char *)output;*c;c++)
        hash=(hash*33u)^(U32)tolower(*c);
    char **cached=names+(hash%SLOTS);
    if (*cached && !strcasecmp(output,*cached)) {
        strcpy(output,*cached);
        return true;
    }
    output[root]=0;
    while (*rel) {
        const char *slash=strchr(rel,'/');
        size_t len=slash?(size_t)(slash-rel):strlen(rel);
        DIR *dir=opendir(output);
        if (!dir) { resource_error("opendir",output); return false; }
        struct dirent *item;
        errno=0;
        while ((item=readdir(dir)))
            if (strlen(item->d_name)==len && !strncasecmp(item->d_name,rel,len)) break;
        if (!item) {
            resource_error("readdir",output);
            closedir(dir);
            return false;
        }
        strcat(output,"/");
        strcat(output,item->d_name);
        closedir(dir);
        rel+=len+(slash!=NULL);
    }
    char *resolved=realloc(*cached,strlen(output)+1);
    if (!resolved) fail(name,"Cannot retain the resource name");
    *cached=strcpy(resolved,output);
#endif
    return true;
}

// Installation resources are immutable for the lifetime of the host.
// Remember only successful probes, after resource() has resolved the name
// and excluded saves and session files. An open still consults the OS.
static U32 resource_attributes(const char *path) {
    if (*path==':') return 32;
    enum { SLOTS=2048 };
    static struct { char *path; U32 value; } cache[SLOTS];
    U32 hash=0;
    for (const unsigned char *p=(const unsigned char *)path;*p;p++)
        hash=hash*33u+*p;
    U32 slot=hash%SLOTS;
    if (cache[slot].path && !strcmp(cache[slot].path,path)) return cache[slot].value;
    struct stat st;
    if (stat(path,&st)) return UINT32_MAX;
    char *saved=realloc(cache[slot].path,strlen(path)+1);
    if (!saved) fail(API_GetFileAttributesW,"Cannot retain resource attributes");
    cache[slot].path=strcpy(saved,path);
    return cache[slot].value=S_ISDIR(st.st_mode)?16:32;
}

static U32 open_file(U32 path) {
    char s[4096];
    if (!resource(path,s)) { last_error=2; return UINT32_MAX; }
    FILE *f=open_resource(s);
    if (!f) { resource_error("fopen",s); last_error=2; return UINT32_MAX; }
    for (U32 i=0;i<MAX_OPEN;i++) if (!files[i]) {
        files[i]=f;
        strcpy(opened_paths[i],s);
        last_error=0;
        return FILE_BASE+i;
    }
    fail(path,"Too many open resources");
}
static U32 find_resource(U32 type,U32 id,bool wide) {
    U32 base=0x4ed1000;
    U32 table=base;
    for (int level=0;level<3;level++) {
        U32 count=W(table+12)+W(table+14),entry=table+16;
        U32 key=level==0?type:id;
        bool found=false;
        for (U32 i=0;i<count;i++,entry+=8) {
            U32 code=D(entry);
            bool same=level==2 || code==key;
            if (!same && (code&0x80000000u) && key>65535) {
                U32 str=base+(code&0x7fffffff);
                U32 n=W(str);
                same=n==(wide?length16(key):strlen((char *)address(key,1)));
                for(U32 j=0;same && j<n;++j)
                    same=W(str+2+j*2)==(wide ? W(key+2*j) : B(key+j));
            }
            if (same) { table=base+(D(entry+4)&0x7fffffff); found=true; break; }
        }
        if (!found) { last_error=1814; return 0; }
    }
    return table;
}

static void achievement(Abi *r) {
    if (ARG(0)!=0x65f525) return;
    char name[256];
    text(string_data(r->ebx.u),name,sizeof name);
    U32 scene=D(script+0x64);
    printf("achievement-request scene=%u line=%u pc=%u key=%s\n",scene,D(script+0x68),
           D(script+0x60)-D(D(script+0x54)+scene*0x54+8),name);
}

void gdi(Abi *r,U32 va);
U32 pointer_x=UINT32_MAX,pointer_y=UINT32_MAX,cursor_id;
U16 keys[256];
// The private reference HWND is message-only, with no desktop parent
// offset. Its client coordinates still include the non-client insets.
static U32 inset_x(void) { return (main_style&0xc00000)?8:0; }
static U32 inset_y(void) { return (main_style&0xc00000)?31:0; }
void position_cursor(U32 x,U32 y) {
    pointer_x=x+inset_x();
    pointer_y=y+inset_y();
}
extern U32 frame_wait;
void video(Abi *r,U32 va);
void sound(Abi *r,U32 va);
void device(Abi *r,U32 va) {
    if ((va>=0xaa3078 && va<=0xaa3110) || va==API_GetDC || va==API_ReleaseDC || va==API_CreateIconIndirect || va==API_DestroyIcon) { gdi(r,va); return; }
    if ((va&0xffff0000u)==0xf3000000u) { movie(r,va); return; }
    if (va==API_ordinal1 || (va&0xff000000u)==0xf2000000u) { sound(r,va); return; }
    if (va==API_Direct3DCreate9 || (va&0xff000000u)==0xf1000000u) { video(r,va); return; }
    U32 a=ARG(1),b=ARG(2),c=ARG(3),d=ARG(4);
    switch(va) {
        case API_SetMenu:
            if (a!=0x100 || b) fail(va,"Unknown parent menu");
            OUT(1,2);
        case API_SetWindowLongW: {
            if (a!=0x100) { movie(r,va); return; }
            if ((I32)b!=-16) fail(va,"Unknown main window property");
            U32 previous=main_style;
            main_style=c;
            OUT(previous,3);
        }
        case API_GetMenu:
            if (a!=0x100) fail(a,"Unknown parent window");
            OUT(0,1);
        case API_SetWindowPos:
            if (a!=0x100) { movie(r,va); return; }
            if (!(ARG(7)&1)) { outer_w=ARG(5); outer_h=ARG(6); }
            if (!(ARG(7)&2)) { main_x=c; main_y=d; }
            OUT(1,7);
        case API_ShowWindow: {
            if (a!=0x100) { movie(r,va); return; }
            bool was_visible=main_style&0x10000000;
            if (b) main_style|=0x10000000;
            else main_style&=~0x10000000u;
            OUT(was_visible,2);
        }
        case API_SysAllocString:
        case API_SysAllocStringLen:
        case API_SysFreeString:
        case API_SysStringLen:
        case API_MoveWindow:
        case API_mciSendStringW:
        case API_UnregisterClassW:
        case API_LoadIconW:
        case API_CreateWindowExW:
        case API_GetPropW:
        case API_SetPropW:
        case API_RemovePropW:
        case API_EnableWindow:
        case API_IsWindowEnabled:
        case API_SendMessageW:
            if (va==API_SendMessageW && !a) { last_error=1400; OUT(0,4); }
        case API_DefWindowProcW:
        case API_DestroyWindow:
            movie(r,va); return;
        case API_FindResourceW:
        case API_FindResourceA: OUT(find_resource(c,b,va==API_FindResourceW),3);
        case API_SizeofResource: OUT(D(b+4),2);
        case API_LoadResource: OUT(0x400000+D(b),2);
        case API_LockResource: OUT(a,1);
        case API_FreeResource: OUT(0,1);
        case API_GetFileAttributesW: {
            if (marker.exists && movie_marker(a)) OUT(32,1);
            char path[4096];
            U32 attrs=resource(a,path)?resource_attributes(path):UINT32_MAX;
            if (attrs==UINT32_MAX) last_error=2;
            OUT(attrs,1);
        }
        case API_CreateFileW:
            if (ARG(5)!=3 || (b & ~0x80000000u) || (ARG(6)&0x04000000))
                fail(va,"Unexpected resource write");
            OUT(open_file(a),7);
        case API_GetFileSize: {
            FILE *f=file(a);
            long start=ftell(f);
            if (fseek(f,0,SEEK_END)) fail(va,"File length seek");
            long bytes=ftell(f);
            if (fseek(f,start,SEEK_SET)) fail(va,"File seek back");
            if (b) D(b)=0;
            OUT(bytes,2);
        }
        case API_SetFilePointer: {
            FILE *f=file(a);
            if ((c && D(c)) || d>2 || fseek(f,(I32)b,d==0?SEEK_SET:d==1?SEEK_CUR:SEEK_END))
                fail(va,"File offset is out of range");
            OUT(ftell(f),4);
        }
        case API_ReadFile: {
            FILE *f=file(a);
            if (ARG(5)) fail(va,"Asynchronous resource read");
            size_t n=c?fread(address(b,c),1,c,f):0;
            D(d)=(U32)n;
            OUT(!ferror(f),5);
        }
        case API_CloseHandle:
            if (a-FILE_BASE<MAX_OPEN) {
                fclose(file(a)); files[a-FILE_BASE]=NULL;
            } else if (a-SEM_BASE<MAX_OPEN) semaphores[a-SEM_BASE].limit=0;
            else fail(a,"Unknown handle");
            OUT(1,1);
        case API_DeleteFileW: {
            if (!movie_marker(a) || marker.opened) fail(va,"Unexpected delete");
            if (marker.exists) {
                marker.exists=false;
                puts("movie-marker removed");
                OUT(1,1);
            }
            last_error=2;
            OUT(0,1);
        }
        case API_SetLastError: last_error=a; OUT(0,1);
        case API_GetLastError: OUT(last_error,0);
        case API_GetTickCount:
        case API_timeGetTime: OUT(tick_ms,0);
        case API_IsIconic:
            if (a!=0x100) fail(a,"Unknown main window");
            OUT(0,1);
        case API_Sleep:
            if (ARG(0)==0x5cb021) {
                advance_to(tick_ms+a);
                OUT(0,1);
            }
            if (ARG(0)==0x641512 || ARG(0)==0x64173a) {
                frame_wait+=a;
                OUT(0,1);
            }
            if (ARG(0)!=0x6dfc9a) fail(ARG(0),"Unexpected block outside the mixer");
            next_mix=tick_ms+a;
            OUT(0,1);
        case API_GetSystemTimeAsFileTime:
            Q(a)=(epoch_ms()+11644473600000ULL)*10000;
            OUT(0,1);
        case API_GetLocalTime: {
            U64 ms=epoch_ms();
            time_t now=(time_t)(ms/1000);
            struct tm *t=localtime(&now);
            W(a)=t->tm_year+1900; W(a+2)=t->tm_mon+1;
            W(a+4)=t->tm_wday; W(a+6)=t->tm_mday;
            W(a+8)=t->tm_hour; W(a+10)=t->tm_min; W(a+12)=t->tm_sec; W(a+14)=ms%1000;
            OUT(0,1);
        }
        case API_InitializeCriticalSectionAndSpinCount: OUT(1,2);
        case API_InitializeCriticalSection:
        case API_DeleteCriticalSection:
        case API_EnterCriticalSection:
        case API_LeaveCriticalSection:
            // Engine phases and mixer slices execute serially on one thread.
            OUT(0,1);
        case API_CreateSemaphoreW:
            if (d) fail(va,"Named semaphore");
            for (U32 i=0;i<MAX_OPEN;i++) if (!semaphores[i].limit) {
                semaphores[i].count=b;
                semaphores[i].limit=c;
                OUT(SEM_BASE+i,4);
            }
            fail(va,"Too many semaphores");
        case API_WaitForSingleObject:
            if (a-SEM_BASE>=MAX_OPEN || !semaphores[a-SEM_BASE].count)
                fail(va,"Semaphore wait would block");
            --semaphores[a-SEM_BASE].count;
            OUT(0,2);
        case API_ReleaseSemaphore:
            if (a-SEM_BASE>=MAX_OPEN || semaphores[a-SEM_BASE].count+b>semaphores[a-SEM_BASE].limit)
                fail(va,"Unbalanced semaphore");
            if (c) D(c)=semaphores[a-SEM_BASE].count;
            semaphores[a-SEM_BASE].count+=b;
            OUT(1,3);
        case API_InterlockedIncrement: OUT(++D(a),1);
        case API_InterlockedDecrement: OUT(--D(a),1);
        case API_MessageBoxW: {
            char s[4096];
            text(b,s,sizeof s);
            fail(ARG(0),s);
        }
        // The native reference uses the guest SDK's no-session state. There
        // is no user, no pending Steam callbacks and no achievement writes.
        case API_SteamAPI_GetHSteamPipe: achievement(r); OUT(0,0);
        case API_SteamAPI_RegisterCallback:
        case API_SteamAPI_RunCallbacks: OUT(0,0);
        case API_RegisterWindowMessageW: {
            char value[128];
            text(a,value,sizeof value);
            U32 i=0;
            while (i<message_count && strcmp(value,window_messages[i])) ++i;
            if (i==message_count) {
                if (message_count==16) fail(va,"Window message table full");
                strcpy(window_messages[message_count++],value);
            }
            OUT(0xc000+i,1);
        }
        case API_GetClassInfoExW: OUT(0,3);
        case API_RegisterClassExW: {
            OUT(next_atom++,1);
        }
        case API_LoadCursorW: OUT(b,2);
        case API_GetModuleHandleW:
        case API_GetModuleHandleA:
            if (a) { last_error=126; OUT(0,1); }
            OUT(0x400000,1);
        case API_GetWindowTextW: {
            if (!a || !c) OUT(0,3);
            U32 n=window_title?length16(window_title):0;
            if (n>=c) n=c-1;
            if (n) memcpy(address(b,n*2),address(window_title,n*2),n*2);
            W(b+2*n)=0;
            OUT(n,3);
        }
        case API_SetWindowTextW: {
            if (!a) OUT(0,2);
            U32 bytes=2*(length16(b)+1);
            window_title=resize(window_title,bytes,false);
            memcpy(address(window_title,bytes),address(b,bytes),bytes);
            OUT(1,2);
        }
        case API_GetWindowTextLengthW: OUT(window_title?length16(window_title):0,1);
        case API_PeekMessageW: OUT(0,5);
        case API_InvalidateRect: OUT(1,3);
        case API_GetWindowPlacement:
            if (a!=0x100 || D(b)!=44) fail(a,"Invalid window placement");
            memset(address(b+4,40),0,40);
            D(b+8)=1;
            D(b+36)=width; D(b+40)=height;
            OUT(1,2);
        case API_MonitorFromPoint: OUT(1,3);
        case API_GetMonitorInfoW:
            for (U32 i=4;i<=20;i+=16) {
                D(b+i)=D(b+i+4)=0;
                D(b+i+8)=DESKTOP_WIDTH; D(b+i+12)=DESKTOP_HEIGHT;
            }
            D(b+36)=1;
            OUT(1,2);
        case API_GetClientRect:
        case API_GetWindowRect:
            if (a==0x101) { movie(r,va); return; }
            if (a!=0x100) fail(a,"Unexpected window rectangle");
            if (va==API_GetWindowRect) {
                D(b)=main_x; D(b+4)=main_y;
                D(b+8)=main_x+(outer_w?outer_w:width);
                D(b+12)=main_y+(outer_h?outer_h:height);
            } else {
                bool framed=(main_style&0xc00000)!=0;
                D(b)=D(b+4)=0;
                D(b+8)=outer_w?outer_w-(framed?16:0):width;
                D(b+12)=outer_h?outer_h-(framed?39:0):height;
            }
            OUT(1,2);
        case API_GetActiveWindow:
        case API_GetFocus: OUT(0x100,0);
        case API_GetCursorPos:
            D(a)=pointer_x; D(a+4)=pointer_y; OUT(1,1);
        case API_GetCursor: OUT(cursor_id,0);
        case API_SetCursor: { U32 old=cursor_id; cursor_id=a; OUT(old,1); }
        case API_GetKeyState:
        case API_GetAsyncKeyState: OUT(a<256?(I16)keys[a]:0,1);
        case API_ClientToScreen:
        case API_ScreenToClient:
            if (a!=0x100) fail(a,"Unknown client coordinate space");
            if (va==API_ScreenToClient) { D(b)-=inset_x(); D(b+4)-=inset_y(); }
            else { D(b)+=inset_x(); D(b+4)+=inset_y(); }
            OUT(1,2);
        case API_GetSystemMetrics:
            if (a==0 || a==78) OUT(DESKTOP_WIDTH,1);
            if (a==1 || a==79) OUT(DESKTOP_HEIGHT,1);
            if (a==4) OUT(23,1);
            if (a==76 || a==77) OUT(0,1);
            fail(a,"Missing display metric");
        case API_IsWindow:
            if (a==0x101) { movie(r,va); return; }
            OUT(a==0x100,1);
        case API_GetWindowLongW:
            if (!a) { last_error=1400; OUT(0,2); }
            if (a==0x101) { movie(r,va); return; }
            if ((I32)b==-16) OUT(main_style,2);
            if ((I32)b==-20) OUT(0,2);
            fail(b,"Missing window attribute");
        case 0x74703d: D(a)=last_error; OUT(0,0);
        case 0x749987: {
            char mode[32];
            text(c,mode,sizeof mode);
            if (!strcmp(mode,"wt") && movie_marker(b) && !marker.opened) {
                marker.exists=marker.opened=true;
                marker.pos=marker.len=0;
                D(a)=MOVIE_FILE;
                puts("movie-marker created");
                OUT(0,0);
            }
            if (strcmp(mode,"rb") && strcmp(mode,"rt")) fail(a,"Unexpected CRT write");
            U32 handle=open_file(b);
            D(a)=handle==UINT32_MAX?0:handle;
            OUT(D(a)?0:2,0);
        }
        case 0x749f69: {
            if (d!=MOVIE_FILE || !marker.opened || (U64)b*c>sizeof marker.data-marker.pos)
                fail(d,"Unexpected write outside movie marker");
            memcpy(marker.data+marker.pos,address(a,b*c),b*c);
            marker.pos+=b*c;
            if (marker.pos>marker.len) marker.len=marker.pos;
            OUT(c,0);
        }
        case 0x749b02: {
            if (a==MOVIE_FILE && marker.opened) { marker.opened=false; OUT(0,0); }
            int error=fclose(file(a));
            files[a-FILE_BASE]=NULL;
            OUT(error,0);
        }
        case 0x749d3e: {
            if ((U64)b*c>capacity) fail(b,"Invalid byte count");
            OUT(b && c?fread(address(a,b*c),b,c,file(d)):0,0);
        }
        case 0x749dea: OUT(a!=MOVIE_FILE && ferror(file(a))?32:0,0);
        case 0x74bce9:
            if (c>2) fail(c,"Invalid file origin");
            OUT(fseek(file(a),(I32)b,c==0?SEEK_SET:c==1?SEEK_CUR:SEEK_END),0);
        case 0x749feb: {
            I64 pos=(I64)(((U64)c<<32)|b);
            if (pos<INT32_MIN || pos>INT32_MAX || d>2) fail(b,"Unsupported seek offset");
            if (a==MOVIE_FILE && marker.opened) {
                pos+=d==2?marker.len:(d==1?marker.pos:0);
                if (pos<0 || pos>marker.len) fail(a,"Movie marker seek outside file");
                marker.pos=pos;
                OUT(0,0);
            }
            OUT(fseek(file(a),(long)pos,d==0?SEEK_SET:d==1?SEEK_CUR:SEEK_END),0);
        }
        case 0x74a122: {
            long n=a==MOVIE_FILE?(long)marker.pos:ftell(file(a));
            r->edx.u=n<0?UINT32_MAX:0;
            OUT(n,0);
        }
        case API_GetACP:
        case API_GetOEMCP: OUT(936,0);
        case API_GetUserDefaultLCID: OUT(1033,0);
        case API_MultiByteToWideChar: OUT(wide_chars(r,&last_error),6);
        case API_WideCharToMultiByte: OUT(narrow_chars(r,&last_error),8);
        case API_EnumDisplaySettingsExW:
            if (b!=0 && b!=UINT32_MAX && b!=UINT32_MAX-1) OUT(0,4);
            D(c+72)=0x5c0000; D(c+168)=32; D(c+172)=width; D(c+176)=height; D(c+184)=60;
            OUT(1,4);
        case API_AdjustWindowRectEx:
        case API_AdjustWindowRect:
            if (c) fail(va,"Unexpected non-client menu");
            if (b & 0xc00000) { D(a)-=8; D(a+4)-=31; D(a+8)+=8; D(a+12)+=8; }
            OUT(1,va==API_AdjustWindowRectEx?4:3);
        case API_MulDiv: {
            I64 p=(I64)(I32)a*(I32)b;
            if (!c) OUT(UINT32_MAX,3);
            I64 v=llround((double)p/(I32)c);
            OUT(v<INT32_MIN || v>INT32_MAX ? UINT32_MAX : (U32)v,3);
        }
        case API_RegOpenKeyA:
            if (a==0x80000002u && !strcasecmp((char *)address(b,1),"Software\\Microsoft\\Direct3D")) {
                D(c)=0;
                OUT(2,3); // No per-machine Direct3D overrides.
            }
            fail(va,"Unexpected registry request");
        case API_IsProcessorFeaturePresent:
            if (a==7) OUT(0,1);
            if (a==3 || a==6 || a==10) OUT(1,1);
            fail(a,"Unexpected processor feature");
        case API_GetVersionExA:
        case API_GetVersionExW:
            D(a+4)=6; D(a+8)=2; D(a+12)=9200; D(a+16)=2;
            W(a+20)=0;
            OUT(1,1);
        case API_LoadLibraryA: {
            const char *module=address(a,1);
            if (strcasecmp(module,"gdi32.dll") && strcasecmp(module,"usp10.dll"))
                fail(a,"Unexpected dynamic module");
            // D3DX explicitly checks for optional native font extensions.
            last_error=126;
            OUT(0,1);
        }
        default: fail(va,"Unbound native function");
    }
}

void checkpoint_device(Checkpoint *p) {
    PRESERVE(p,start_epoch_ms);
    PRESERVE(p,last_error);
    PRESERVE(p,window_title);
    PRESERVE(p,main_style);
    PRESERVE(p,main_x);
    PRESERVE(p,main_y);
    PRESERVE(p,outer_w);
    PRESERVE(p,outer_h);
    PRESERVE(p,marker);
    PRESERVE(p,semaphores);
    PRESERVE(p,pointer_x);
    PRESERVE(p,pointer_y);
    PRESERVE(p,cursor_id);
    PRESERVE(p,keys);
    PRESERVE(p,window_messages);
    PRESERVE(p,message_count);
    PRESERVE(p,next_atom);
    // Resource streams are immutable regular files. Save their paths
    // and independent cursors, never the C library's FILE pointers.
    long offsets[MAX_OPEN];
    for (U32 i=0;i<MAX_OPEN;i++) {
        if (p->restoring) {
            if (files[i] && fclose(files[i])) fail(i,"Resource close during rewind");
            files[i]=NULL;
        } else {
            offsets[i]=files[i]?ftell(files[i]):-1;
            if (files[i] && (offsets[i]<0 || ferror(files[i]))) fail(i,"Cannot save resource cursor");
        }
    }
    PRESERVE(p,offsets);
    for (U32 i=0;i<MAX_OPEN;i++) if (offsets[i]>=0) {
        PRESERVE(p,opened_paths[i]);
        if (p->restoring) {
            files[i]=open_resource(opened_paths[i]);
            if (!files[i] || fseek(files[i],offsets[i],SEEK_SET)) {
                int code=errno;
                fprintf(stderr,"Checkpoint depth=%u slot=%u %s offset=%ld path='%.*s' error=%d (%s)\n",
                        p->depth,i,files[i]?"seek":"open",offsets[i],(int)sizeof opened_paths[i],
                        opened_paths[i],code,strerror(code));
                fail(i,"Cannot restore resource cursor");
            }
        }
    }
}
