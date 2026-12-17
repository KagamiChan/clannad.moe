#pragma once
#include "x86_device.h"

extern "C" IDirect3D9 *WINAPI memoryDisplay(UINT);
static bool rewindable;

extern "C" __declspec(noreturn) void device_error(U32 value,const char *reason) {
    fprintf(stderr,"Rewindable reference: %s (%08x)\n",reason,value);
    ExitProcess(6);
}

// Only the loaded engine's allocator imports use this heap. The test host
// keeps its checkpoint buffers and control loop entirely outside it.
static LPVOID WINAPI gameAllocate(HANDLE heap,DWORD flags,SIZE_T size) {
    // The ATL allocator at 0x760d83 publishes its 8-byte list header
    // to the whole Windows process. Its lifetime outlasts a movie and a
    // rewind. Keep it on the real process heap, just like its consumers.
    if (!rewindable || _ReturnAddress()==image+0x360db7) return HeapAlloc(heap,flags,size);
    if (heap!=GetProcessHeap() || (flags&~(HEAP_ZERO_MEMORY|HEAP_NO_SERIALIZE)) || size>0x3ffffff0)
        device_error(flags,"Unexpected heap allocation");
    auto *p=reinterpret_cast<Byte *>(allocate(size+16,!!(flags&HEAP_ZERO_MEMORY)));
    *reinterpret_cast<Word *>(p)=size;
    return p+16;
}

static SIZE_T WINAPI gameSize(HANDLE heap,DWORD flags,LPCVOID ptr) {
    if (!rewindable) return HeapSize(heap,flags,ptr);
    if (heap!=GetProcessHeap() || !ptr || (flags&~HEAP_NO_SERIALIZE))
        device_error(flags,"Unexpected heap size request");
    Word size=block_size(Word(ptr)-16);
    Word requested=*reinterpret_cast<const Word *>(Word(ptr)-16);
    if (size<16 || requested>size-16) device_error(size,"Bad heap allocation size");
    return requested;
}

static BOOL WINAPI gameFree(HANDLE heap,DWORD flags,LPVOID ptr) {
    // ATL frees a losing initialization allocation at the paired site.
    if (!rewindable || _ReturnAddress()==image+0x360de0) return HeapFree(heap,flags,ptr);
    if (heap!=GetProcessHeap() || (flags&~HEAP_NO_SERIALIZE)) device_error(flags,"Unexpected heap release");
    if (ptr) release(Word(ptr)-16);
    return TRUE;
}

static LPVOID WINAPI gameResize(HANDLE heap,DWORD flags,LPVOID ptr,SIZE_T size) {
    if (!ptr) return gameAllocate(heap,flags,size);
    Word previous=gameSize(heap,0,ptr);
    if (flags&HEAP_REALLOC_IN_PLACE_ONLY) {
        if (block_size(Word(ptr)-16)-16<size) return nullptr;
        flags&=~HEAP_REALLOC_IN_PLACE_ONLY;
    }
    if ((flags&~(HEAP_ZERO_MEMORY|HEAP_NO_SERIALIZE)) || size>0x3ffffff0) device_error(flags,"Heap resize flags");
    Word result=resize(Word(ptr)-16,size+16,false);
    *reinterpret_cast<Word *>(result)=size;
    if (previous<size && flags&HEAP_ZERO_MEMORY) memset(reinterpret_cast<void *>(result+16+previous),0,size-previous);
    return reinterpret_cast<void *>(result+16);
}

struct OwnedSound {
    static void *operator new(size_t size) { return gameAllocate(GetProcessHeap(),0,size); }
    static void operator delete(void *p) { gameFree(GetProcessHeap(),0,p); }
};

class PcmStorage {
    Byte *pcm;
    DWORD length;
public:
    explicit PcmStorage(DWORD n)
        : pcm(static_cast<Byte *>(gameAllocate(GetProcessHeap(),HEAP_ZERO_MEMORY,n))), length(n) {}
    PcmStorage(const PcmStorage &)=delete;
    PcmStorage &operator=(const PcmStorage &)=delete;
    ~PcmStorage() { gameFree(GetProcessHeap(),0,pcm); }
    Byte *data() { return pcm; }
    DWORD size() const { return length; }
    bool empty() const { return length==0; }
};

// All engine reads stay on the original Windows APIs. Stable indices let
// the engine retain open stream handles across a rewind. Only files first
// opened read-only by the reference can enter this table.
struct OpenStream {
    Word path,access,share,flags;
    LARGE_INTEGER offset;
};
static constexpr Word fileBase=0x5e100000, fileLimit=1024;
static OpenStream streams[fileLimit];
static HANDLE physical[fileLimit];
static std::map<std::wstring,Word> paths;
static std::vector<std::wstring> resources;

static HANDLE recordStream(HANDLE file,LPCWSTR path,DWORD access,DWORD share,DWORD flags) {
    if (!rewindable || file==INVALID_HANDLE_VALUE) return file;
    auto item=paths.emplace(path,Word(resources.size()));
    if (item.second) resources.emplace_back(path);
    for (Word i=0;i<fileLimit;++i) if (!physical[i]) {
        physical[i]=file;
        streams[i]={item.first->second+1,access,share,flags,{}};
        return HANDLE(fileBase+i);
    }
    device_error(fileLimit,"Too many open engine streams");
}
static HANDLE realStream(HANDLE h) {
    Word slot=Word(h)-fileBase;
    if (slot>=fileLimit) return h;
    if (!physical[slot]) device_error(slot,"Invalid stream");
    return physical[slot];
}
static BOOL WINAPI closeStream(HANDLE h) {
    const Word slot=Word(h)-fileBase;
    BOOL ok=CloseHandle(realStream(h));
    if (slot<fileLimit && ok) { physical[slot]=nullptr; streams[slot]={}; }
    return ok;
}
static BOOL WINAPI readStream(HANDLE h,void *buffer,DWORD size,DWORD *count,OVERLAPPED *p) {
    return ReadFile(realStream(h),buffer,size,count,p);
}
static DWORD WINAPI seekStream(HANDLE h,LONG low,LONG *high,DWORD origin) {
    return SetFilePointer(realStream(h),low,high,origin);
}
static BOOL WINAPI seekStream64(HANDLE h,LARGE_INTEGER amount,LARGE_INTEGER *result,DWORD origin) {
    return SetFilePointerEx(realStream(h),amount,result,origin);
}
static DWORD WINAPI streamLength(HANDLE h,DWORD *high) { return GetFileSize(realStream(h),high); }
static DWORD WINAPI streamType(HANDLE h) { return GetFileType(realStream(h)); }

static void checkpointStreams(Checkpoint *p) {
    for (Word i=0;i<fileLimit;++i) if (physical[i]) {
        if (p->restoring) {
            if (!CloseHandle(physical[i])) device_error(i,"Cannot close old stream");
            physical[i]=nullptr;
        } else if (!SetFilePointerEx(physical[i],{},&streams[i].offset,FILE_CURRENT)) {
            device_error(i,"Cannot checkpoint stream cursor");
        }
    }
    PRESERVE(p,streams);
    if (p->restoring) for (Word i=0;i<fileLimit;++i) if (streams[i].path) {
        const auto &s=streams[i];
        physical[i]=CreateFileW(resources.at(s.path-1).c_str(),s.access,s.share,nullptr,OPEN_EXISTING,s.flags,nullptr);
        if (physical[i]==INVALID_HANDLE_VALUE || !SetFilePointerEx(physical[i],s.offset,nullptr,FILE_BEGIN))
            device_error(i,"Cannot restore engine stream");
    }
}

// The two fibers always yield directly from the same call sites on each
// frame. Copy only the application's stack above this suspension point,
// leaving the scheduler's opaque fiber state and the host stack alone.
struct YieldStack { Byte *start; Word bytes; };
static YieldStack soundStack, loopStack;
__declspec(naked) static void WINAPI suspendAtBoundary(void *,YieldStack *) {
    __asm {
        pushad
        mov ecx,[esp+40]
        mov [ecx],esp
        mov edx,fs:[4]
        sub edx,esp
        mov [ecx+4],edx
        push dword ptr [esp+36]
        call SwitchToFiber
        popad
        ret 8
    }
}
static void yieldEngine(void *caller, YieldStack *region) {
    if (!rewindable) { SwitchToFiber(caller); return; }
    __declspec(align(16)) Byte floating[512];
    _fxsave(floating);
    suspendAtBoundary(caller,region);
    _fxrstor(floating);
}

static BOOL WINAPI memoryMode(LPCWSTR, DWORD index, DEVMODEW *mode, DWORD) {
    if (index && index!=ENUM_CURRENT_SETTINGS && index!=ENUM_REGISTRY_SETTINGS) return FALSE;
    mode->dmFields=DM_BITSPERPEL|DM_PELSWIDTH|DM_PELSHEIGHT|DM_DISPLAYFREQUENCY;
    mode->dmBitsPerPel=32;
    mode->dmPelsWidth=width;
    mode->dmPelsHeight=height;
    mode->dmDisplayFrequency=60;
    return TRUE;
}
static void checkpointStack(Checkpoint *p, const YieldStack &region) {
    if (!region.start || !region.bytes || region.bytes>1024*1024)
        device_error(region.bytes,"Invalid suspension point");
    auto stored=region;
    PRESERVE(p,stored);
    if (stored.start!=region.start || stored.bytes!=region.bytes)
        device_error(region.bytes,"Fiber yielded at a different stack depth");
    preserve(p,region.start,region.bytes);
}
