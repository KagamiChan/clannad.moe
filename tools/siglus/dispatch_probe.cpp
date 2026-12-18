// Native ABI test for the user-supplied Steam 6751983 executable.
// Build as x86. Runs the original executable's functions without a visible window.
#include <windows.h>
#include <d3d9.h>
#include <wmp.h>
#include <mmdeviceapi.h>
#include <audiopolicy.h>
#include <wrl/client.h>
#pragma comment(lib, "ole32.lib")
#pragma comment(lib, "oleaut32.lib")
#pragma comment(lib, "user32.lib")
#pragma comment(lib, "gdi32.lib")
#pragma comment(lib, "advapi32.lib")
#pragma comment(lib, "d3d9.lib")
#include <bcrypt.h>
#include <intrin.h>
#include <cstdlib>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
#include <map>
#include <string>
#include <cstddef>
#include "job.h"


#pragma comment(lib, "bcrypt.lib")
#pragma comment(lib, "winmm.lib")
using Byte = unsigned char;
using Word = std::uint32_t;
static_assert(sizeof(void*) == 4, "Build for Win32 x86");

static bool verified(std::vector<Byte>& bytes, const char *expected) {
    BCRYPT_ALG_HANDLE alg;
    if (BCryptOpenAlgorithmProvider(&alg, BCRYPT_SHA256_ALGORITHM, nullptr, 0)) return false;
    Byte digest[32];
    const auto status = BCryptHash(alg, nullptr, 0, bytes.data(), DWORD(bytes.size()), digest, sizeof digest);
    BCryptCloseAlgorithmProvider(alg, 0);
    if (status) return false;
    char hex[65];
    for (int i = 0; i < 32; ++i) sprintf_s(hex + 2*i, 3, "%02x", digest[i]);
    return !strcmp(hex, expected);
}

static bool verifiedImage(HANDLE file, DWORD length, const char* sha) {
    LARGE_INTEGER size;
    if (!GetFileSizeEx(file, &size) || size.QuadPart != length) return false;
    std::vector<Byte> bytes(size.LowPart);
    DWORD read;
    return ReadFile(file, bytes.data(), size.LowPart, &read, nullptr) && read == size.LowPart
        && verified(bytes, sha);
}

static Byte *image;
template<typename T> static T& at(Word address) {
    return *reinterpret_cast<T*>(image + (address - 0x400000));
}

struct Scene {
    Byte *base;
    Word *header;
    Byte *code;
    Word *labels;
    Word *zlabels;
    Byte *stringIndex;
    Byte *strings;
    Byte *tables[10];
    Word maps[4];
};
static_assert(sizeof(Scene) == 0x54);
struct Script {
    Byte *data[3];
    Byte *base;
    Word *header;
    Byte *tables[10];
    Word maps[6];
    Scene *scenes;
    Word reserved[2];
    Byte *pc;
    Word scene;
    Word line;
};
static_assert(sizeof(Script) == 0x6c);
static_assert(offsetof(Script, pc) == 0x60);
struct Operands {
    Word *ints;
    Word size;
    Word capacity;
    Word strings[3];
    Word elements[3];
};

#include "dispatch_test.h"

static int execute_sample(void *, Sample *s) {
    Word header[9] = {};
    header[8] = 1;
    Scene scene = {0, header, s->code, &s->label};
    Script script = {};
    script.scenes = &scene;
    script.pc = s->code;
    Word stack[8] = {};
    Operands operands = {stack, 0, 8};
    Word run = 1;
    Byte debug[0x200] = {};
    debug[0x1e9] = debug[0x1ea] = 1;
    Word frame[128] = {};
    Word *head = frame;
    at<Word**>(0x4ebe31c) = &head;
    at<Word>(0xbac500) = 1;
    at<Word*>(0xbac458) = &run;
    at<Script*>(0xbac45c) = &script;
    at<Operands*>(0xbac49c) = &operands;
    at<Byte*>(0xbac4a0) = debug;
    using Dispatch = Byte (__cdecl *)();
    const auto ok = reinterpret_cast<Dispatch>(image + 0x273c10)();
    s->pc = Word(script.pc - s->code);
    s->line = script.line;
    s->top = stack[0];
    s->depth = operands.size;
    return ok && !debug[0x1ea];
}

// EXE images loaded without starting the program have no bound imports.
// Bind the Win32 allocator and TLS imports used by the linked CRT. The
// instruction pages remain read-only and the executable on disk is untouched.
static HMODULE loadLocalImage(const wchar_t *path, DWORD length, const char *sha) {
    HANDLE file = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ, nullptr, OPEN_EXISTING,
                              FILE_ATTRIBUTE_NORMAL, nullptr);
    if (file == INVALID_HANDLE_VALUE) return nullptr;
    HMODULE result = nullptr;
    if (verifiedImage(file, length, sha))
        result = LoadLibraryExW(path, nullptr, LOAD_LIBRARY_SEARCH_SYSTEM32);
    CloseHandle(file);
    return result;
}

static void report(const wchar_t *s) {
    char utf8[2048] = {};
    WideCharToMultiByte(CP_UTF8, 0, s, -1, utf8, sizeof utf8, nullptr, nullptr);
    fprintf(stderr, "%s\n", utf8);
}
static int WINAPI engineMessage(HWND, LPCWSTR message, LPCWSTR title, UINT) {
    auto *s = at<Script*>(0xbac45c);
    if (s && s->scenes && s->scene<228 && s->pc)
        fprintf(stderr,"scene=%u line=%u pc=%u\n",s->scene,s->line,Word(s->pc - s->scenes[s->scene].code));
    fprintf(stderr, "Trace");
    auto *base = reinterpret_cast<const Word*>(__readfsdword(4));
    auto *p = static_cast<Word*>(_AddressOfReturnAddress());
    for (unsigned n = 0; p < base && n < 28; ++p) {
        const Word offset = *p - Word(image);
        if (offset >= 0x1005 && offset < 0x6a3000 && image[offset-5] == 0xe8) {
            fprintf(stderr, " %x", offset+0x400000);
            ++n;
        }
    }
    fputc('\n', stderr);
    report(title);
    report(message);
    ExitProcess(4);
}
#include "x86_rewind.h"
static std::wstring scratch;
static BOOL WINAPI removeScratchFile(LPCWSTR path) {
    if (scratch.empty() || scratch + L"\\movie.dat" != path) {
        fputs("Unexpected deletion outside the private movie buffer\n", stderr);
        ExitProcess(3);
    }
    BOOL removed = DeleteFileW(path);
    if (removed) puts("movie-marker removed");
    return removed;
}
static HANDLE WINAPI openResource(LPCWSTR path, DWORD access, DWORD share, LPSECURITY_ATTRIBUTES sa,
                                  DWORD creation, DWORD flags, HANDLE file) {
    if (!scratch.empty() && path == scratch + L"\\movie.dat" && !(flags & FILE_FLAG_DELETE_ON_CLOSE)) {
        puts("movie-marker created");
        return CreateFileW(path, access, share, sa, creation, flags, file);
    }
    if (creation != OPEN_EXISTING || (access & ~GENERIC_READ) || (flags & FILE_FLAG_DELETE_ON_CLOSE)
        || wcsstr(path, L"savedata") || wcsstr(path, L"SAVEDATA")) {
        fputs("Unexpected file access by the engine\n", stderr);
        ExitProcess(3);
    }
    HANDLE h=CreateFileW(path,access,share,sa,creation,flags,file);
    return recordStream(h,path,access,share,flags);
}

// This EXE uses the first static TLS block (8 bytes) directly. Reserve the
// corresponding storage in the host, and check the actual linker layout.
__declspec(thread) static volatile Word tlsData[2] = {0x3a745ba1, 0};
// A private input surface. No host keyboard events are generated or read.
static HWND surface;
static DWORD frameTime;
static SHORT keyboard[256];
static DWORD WINAPI gameTime() { return frameTime; }
static unsigned long long startFileTime;
static void WINAPI sessionTime(FILETIME *result) {
    if (!startFileTime) { GetSystemTimeAsFileTime(result); return; }
    auto value = startFileTime + 10000ULL * gameTime();
    result->dwLowDateTime = DWORD(value);
    result->dwHighDateTime = DWORD(value >> 32);
}
static void WINAPI sessionLocalTime(SYSTEMTIME *result) {
    if (!startFileTime) { GetLocalTime(result); return; }
    FILETIME clock{};
    SYSTEMTIME utc{};
    sessionTime(&clock);
    if (!FileTimeToSystemTime(&clock,&utc) || !SystemTimeToTzSpecificLocalTime(nullptr,&utc,result))
        ExitProcess(4);
}
static Word random_state() {
    using ThreadData = Word* (__cdecl *)();
    return reinterpret_cast<ThreadData>(image + 0x34d801)()[5];
}
#include "silent_audio.h"

static void *hostFiber, *soundFiber, *soundCaller, *loopFiber;
static DWORD nextMix, frameWait;
static Byte *loopEntry;

// Enter the original WinMain immediately before its scene initializer. Its
// frame keeps the engine at [ebp-2b8]. The original loop calls the message
// pump at 0x640f64 on each back edge, where the input host gets control.
// We stop on a live menu or title, before the application's save-on-exit.
__declspec(naked) static void WINAPI eventLoop(void *) {
    __asm {
        push ebp
        mov ebp, esp
        sub esp, 2f0h
        mov ecx, [ebp+8]
        mov [ebp-2b8h], ecx
        jmp dword ptr [loopEntry]
    }
}

__declspec(noinline) static BOOL WINAPI messagePoll(LPMSG msg, HWND window, UINT low, UINT high, UINT flags) {
    if (loopFiber && GetCurrentFiber()==loopFiber && _ReturnAddress()==image+0x24192b) {
        // 0x641910 has 0x1c bytes of locals, 3 saved registers, 5
        // PeekMessageW arguments and a saved EBP below its return PC.
        const auto *stack=static_cast<const Word*>(_AddressOfReturnAddress());
        if (stack[17]==Word(image+0x240f69)) yieldEngine(hostFiber,&loopStack);
    }
    return PeekMessageW(msg,window,low,high,flags);
}
static void advanceTo(DWORD target);
static void WINAPI waitForAudio(DWORD interval) {
    if (soundFiber && GetCurrentFiber() == soundFiber) {
        nextMix = frameTime + interval;
        yieldEngine(soundCaller,&soundStack);
    } else if (_ReturnAddress()==image+0x241512 || _ReturnAddress()==image+0x24173a) {
        frameWait+=interval;
    } else if (_ReturnAddress()==image+0x1cb021 && soundFiber) {
        // 0x5cafb0 delays showing the player until playback has started.
        // The original worker continues mixing during this delay.
        advanceTo(frameTime+interval);
    } else {
        Sleep(interval);
    }
}

static void advanceTo(DWORD target) {
    while (nextMix <= target) {
        frameTime = nextMix;
        soundCaller=GetCurrentFiber();
        SwitchToFiber(soundFiber);
    }
    frameTime = target;
}

static HWND WINAPI focusedWindow() { return surface; }
static SHORT WINAPI keyState(int vk) { return unsigned(vk)<256 ? keyboard[vk] : 0; }
static POINT pointerPosition = {-1,-1};
static BOOL WINAPI cursorPosition(POINT *p) { *p = pointerPosition; return TRUE; }
static HCURSOR gameCursor;
static HCURSOR WINAPI getCursor() { return gameCursor; }
static HCURSOR WINAPI setCursor(HCURSOR c) { auto old = gameCursor; gameCursor = c; return old; }

using SteamPipe = int (__cdecl *)();
static SteamPipe steamPipe;
// In 65f4f0 EBX holds the original achievement name across the SDK call.
// Observe the request before querying the real local Steam DLL. Do not grant
// achievements or turn an SDK result into game state in the host.
__declspec(noinline) static int __cdecl observePipe() {
    const std::wstring *name;
    __asm mov name, ebx
    if (_ReturnAddress() == image + 0x25f525) {
        auto *s = at<Script*>(0xbac45c);
        char utf8[256] = {};
        if (!WideCharToMultiByte(CP_UTF8, 0, name->c_str(), -1, utf8, sizeof utf8, nullptr, nullptr))
            ExitProcess(5);
        printf("achievement-request scene=%u line=%u pc=%u key=%s\n", s->scene, s->line,
               Word(s->pc-s->scenes[s->scene].code), utf8);
    }
    int pipe = steamPipe();
    if (pipe) ExitProcess(5);
    return pipe;
}

static void protocol_error(const char *reason);

static void muteMovieSessions() {
    using Microsoft::WRL::ComPtr;
    ComPtr<IMMDeviceEnumerator> devices;
    ComPtr<IMMDevice> device;
    ComPtr<IAudioSessionManager2> manager;
    ComPtr<IAudioSessionEnumerator> sessions;
    int count=0;
    if (FAILED(CoCreateInstance(__uuidof(MMDeviceEnumerator),nullptr,CLSCTX_INPROC_SERVER,
                                IID_PPV_ARGS(&devices))) ||
        FAILED(devices->GetDefaultAudioEndpoint(eRender,eMultimedia,&device)) ||
        FAILED(device->Activate(__uuidof(IAudioSessionManager2),CLSCTX_ALL,nullptr,
                                reinterpret_cast<void**>(manager.GetAddressOf()))) ||
        FAILED(manager->GetSessionEnumerator(&sessions)) || FAILED(sessions->GetCount(&count)))
        return; // Core Audio or a render endpoint may be absent.
    for (int i=0;i<count;++i) {
        ComPtr<IAudioSessionControl> session;
        ComPtr<IAudioSessionControl2> control;
        ComPtr<ISimpleAudioVolume> volume;
        DWORD pid=0;
        // Exclude AUDCLNT_S_NO_SINGLE_PROCESS even if the first PID matches.
        if (FAILED(sessions->GetSession(i,&session)) || FAILED(session.As(&control)) ||
            control->GetProcessId(&pid)!=S_OK || pid!=GetCurrentProcessId()) continue;
        if (FAILED(session.As(&volume)) || FAILED(volume->SetMute(TRUE,nullptr)) ||
            FAILED(volume->SetMasterVolume(0.0f,nullptr)))
            protocol_error("Cannot silence probe audio session");
    }
}

// The movie child lives under the private message-only parent. MCI
// supplies the original media position and mode to the engine.
static MCIERROR WINAPI movieCommand(LPCWSTR command, LPWSTR result, UINT size, HWND target) {
    static DWORD started, duration;
    if (!wcsncmp(command,L"play ",5)) {
        muteMovieSessions();
        started = frameTime;
        const MCIERROR mute = mciSendStringW(L"setaudio SiglusMCIMovie off wait",nullptr,0,nullptr);
        if (mute) { fprintf(stderr,"Could not silence MCI device: %lu\n",mute); ExitProcess(4); }
    }
    MCIERROR error = mciSendStringW(command,result,size,target);
    if (!error) muteMovieSessions();
    if (!error && !wcsncmp(command,L"open ",5)) {
        wchar_t length[64]={};
        if (mciSendStringW(L"status SiglusMCIMovie length wait",length,64,nullptr)) ExitProcess(4);
        duration = wcstoul(length,nullptr,10);
        printf("movie-length %lu\n",duration);
    }
    // MCI is tied to wall time. If fast-forward has reached the file's
    // reported end, wait for the actual device to finish before returning
    // its status. Never manufacture a stopped status for the script.
    if (!error && !wcscmp(command,L"status SiglusMCIMovie mode wait") &&
        duration && frameTime-started>=duration) {
        ULONGLONG limit = GetTickCount64()+duration+10000;
        while (!error && !wcscmp(result,L"playing")) {
            if (GetTickCount64()>limit) { fputs("MCI playback timeout\n",stderr); ExitProcess(4); }
            Sleep(20);
            error = mciSendStringW(command,result,size,target);
        }
    }
    if (error) { fprintf(stderr,"MCI status=%lu ",error); report(command); }
    return error;
}

// Only bind the two system OLE import ranges for this specific image.
static bool oleImports(const wchar_t *library, Word first, Word limit) {
    HMODULE module = LoadLibraryExW(library,nullptr,LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!module) return false;
    for (Word ptr=first; ptr<limit; ptr+=4) {
        Word id = at<Word>(ptr);
        LPCSTR symbol = (id & 0x80000000) ? MAKEINTRESOURCEA(WORD(id))
                                          : reinterpret_cast<LPCSTR>(image+id+2);
        auto proc = GetProcAddress(module,symbol);
        if (!proc) return false;
        at<FARPROC>(ptr) = proc;
    }
    return true;
}

// The only IWMPSettings slots used by build 6751983 after configuration.
// Keep the engine's logical volume for 0x5a206f. A nonzero put_volume at
// 0x5cb332 would otherwise unmute WMP, even after a successful put_mute.
struct MovieSettings {
    struct Slots {
        void *unused[2];
        ULONG (WINAPI *release)(MovieSettings*);
        void *reserved[21];
        HRESULT (WINAPI *getVolume)(MovieSettings*,long*);
        HRESULT (WINAPI *putVolume)(MovieSettings*,long);
    };
    const Slots *slots;
    IWMPSettings *player;
    long requested;

    void check(bool opening=false) {
        VARIANT_BOOL muted=VARIANT_FALSE;
        long volume=-1;
        HRESULT m=player->get_mute(&muted), v=player->get_volume(&volume);
        if (FAILED(m) || (!opening && muted!=VARIANT_TRUE) || FAILED(v) || volume!=0) {
            fprintf(stderr,"WMP mute=%d (%lx) volume=%ld (%lx)\n",muted,m,volume,v);
            protocol_error("Embedded player must remain muted at zero volume");
        }
    }
    void silence() {
        if (FAILED(player->put_volume(0)) || FAILED(player->put_mute(VARIANT_TRUE)))
            protocol_error("Cannot silence embedded player");
        check();
    }
    static ULONG WINAPI release(MovieSettings *self) {
        auto *player=self->player;
        self->player=nullptr;
        return player->Release();
    }
    static HRESULT WINAPI getVolume(MovieSettings *self,long *value) {
        *value=self->requested;
        return S_OK;
    }
    static HRESULT WINAPI putVolume(MovieSettings *self,long value) {
        self->check();
        self->requested=value;
        self->silence();
        return S_OK;
    }
};
static_assert(offsetof(MovieSettings::Slots,putVolume)==0x64);
static const MovieSettings::Slots movieSlots={
    {},MovieSettings::release,{},MovieSettings::getVolume,MovieSettings::putVolume
};
static MovieSettings movieSettings{&movieSlots};

// At this call site the player is configured and put_URL has not run yet.
__declspec(noinline) static BSTR WINAPI movieString(const OLECHAR *value) {
    if (_ReturnAddress()==image+0x1ca7cb) {
        movieSettings.player=at<IWMPSettings*>(0x4ebe298);
        if (!movieSettings.player || FAILED(movieSettings.player->get_volume(&movieSettings.requested)))
            protocol_error("Cannot read embedded player volume");
        movieSettings.silence();
        at<MovieSettings*>(0x4ebe298)=&movieSettings;
        muteMovieSessions();
    }
    return SysAllocString(value);
}

static DWORD playerStart, playerLength;
static void inspectPlayer() {
    auto *player=at<IWMPPlayer2*>(0x4ebe290);
    if (!player) { playerLength=0; return; }
    // put_URL can reset mute during opening. Volume must stay zero even
    // across that transition. Require both properties once playing.
    movieSettings.check(!playerLength);
    movieSettings.silence();
    muteMovieSessions();
    if (playerLength) return;
    unsigned long long deadline=GetTickCount64()+15000;
    do {
        WMPPlayState state;
        if (FAILED(player->get_playState(&state))) ExitProcess(4);
        IWMPMedia *media=nullptr;
        if (SUCCEEDED(player->get_currentMedia(&media)) && media) {
            double duration=0;
            media->get_duration(&duration);
            media->Release();
            if (duration>0 && state==wmppsPlaying) {
                movieSettings.check();
                muteMovieSessions();
                playerLength=DWORD(duration*1000+0.5);
                playerStart=frameTime;
                printf("movie-length %lu\n",playerLength);
                return;
            }
        }
        Sleep(10);
        if (!reinterpret_cast<Byte (__cdecl*)()>(image+0x241910)()) ExitProcess(4);
    } while (GetTickCount64()<deadline);
    fputs("Embedded player did not reach playing state\n",stderr);
    ExitProcess(4);
}

// The reference consumes real ActiveX state. If the simulated game clock
// gets ahead of the decoder, let Windows finish playback and dispatch the
// corresponding events before the next original engine update.
static void waitForPlayback() {
    auto *player=at<IWMPPlayer2*>(0x4ebe290);
    if (!player || !playerLength || frameTime-playerStart<playerLength) return;
    const auto deadline=GetTickCount64()+playerLength+15000;
    // At this boundary the full media duration has already elapsed on
    // the engine clock. In rewindable sessions let the real decoder play
    // the final second and deliver its own completion event. The desktop
    // reference still plays the file from start to finish.
    bool seek=rewindable && playerLength>1000;
    for (;;) {
        WMPPlayState state;
        movieSettings.check();
        if (FAILED(player->get_playState(&state))) ExitProcess(4);
        if (state==wmppsStopped || state==wmppsMediaEnded || state==wmppsReady) return;
        if (seek && state==wmppsPlaying) {
            IWMPControls *controls=nullptr;
            if (FAILED(player->get_controls(&controls)) || !controls) ExitProcess(4);
            double position=0;
            const double last=playerLength/1000.0-1.0;
            HRESULT hr=controls->get_currentPosition(&position);
            if (SUCCEEDED(hr) && position<last) hr=controls->put_currentPosition(last);
            controls->Release();
            if (FAILED(hr)) {
                fprintf(stderr,"Cannot synchronize embedded player position (%08lx)\n",hr);
                ExitProcess(4);
            }
            seek=false;
        }
        if (GetTickCount64()>deadline) {
            fprintf(stderr,"Embedded player timed out in state %d\n",int(state));
            ExitProcess(4);
        }
        Sleep(10);
        if (!reinterpret_cast<Byte (__cdecl*)()>(image+0x241910)()) ExitProcess(4);
    }
}

static bool initRuntime(const wchar_t* exe) {
    auto *first = *reinterpret_cast<Word**>(__readfsdword(0x2c));
    if (&tlsData[0] != first + 1 && &tlsData[0] != first) {
        fprintf(stderr, "Unexpected TLS layout: %08x %08x\n", first[0], first[1]);
        return false;
    }
    memcpy(first, &at<Byte>(0x4ecf000), 8);
    std::wstring dll(exe);
    dll.erase(dll.find_last_of(L"\\/") + 1);
    dll += L"steam_api.dll";
    const auto steam = loadLocalImage(dll.c_str(), 213072,
        "5d58f6ea6d46d44cc8422f3bc0f76b9a95f5e7e14007887a8e1cf54fa77a8eac");
    if (!steam) { fputs("Expected the matching Steam API library\n", stderr); return false; }
    DWORD old;
    auto *slots = &at<Byte>(0xaa3000);
    if (!VirtualProtect(slots, 0x660, PAGE_READWRITE, &old)) return false;
    if (!oleImports(L"ole32.dll",0xaa3600,0xaa363c) ||
        !oleImports(L"oleaut32.dll",0xaa3364,0xaa3398)) return false;
    at<decltype(&SysAllocString)>(0xaa3394)=movieString;
    at<FARPROC>(0xaa3650) = GetProcAddress(steam, "SteamAPI_RegisterCallback");
    at<FARPROC>(0xaa364c) = GetProcAddress(steam, "SteamAPI_RunCallbacks");
    steamPipe = reinterpret_cast<SteamPipe>(GetProcAddress(steam, "SteamAPI_GetHSteamPipe"));
    at<SteamPipe>(0xaa3644) = observePipe;
    if (!steamPipe || steamPipe() != 0) {
        fputs("Refusing to run achievement commands in a live Steam session\n", stderr);
        return false;
    }
    puts("Steam SDK pipe=0");
    if (!at<FARPROC>(0xaa3650) || !at<FARPROC>(0xaa364c)) return false;
    at<decltype(&GetActiveWindow)>(0xaa3488) = focusedWindow;
    at<decltype(&GetFocus)>(0xaa33f4) = focusedWindow;
    at<decltype(&GetAsyncKeyState)>(0xaa33cc) = keyState;
    at<decltype(&GetKeyState)>(0xaa34e4) = keyState;
    at<decltype(&SetCursor)>(0xaa3458) = setCursor;
    at<decltype(&Direct3DCreate9)>(0xaa35f8) = Direct3DCreate9;
    at<decltype(&MessageBoxW)>(0xaa34e8) = engineMessage;
    at<decltype(&LoadLibraryA)>(0xaa316c) = [](LPCSTR name) -> HMODULE {
        return LoadLibraryExA(name, nullptr, LOAD_LIBRARY_SEARCH_SYSTEM32);
    };
    auto kernel = GetModuleHandleW(L"kernel32.dll");
    at<FARPROC>(0xaa3194) = GetProcAddress(kernel, "InterlockedPushEntrySList");
    at<FARPROC>(0xaa3198) = GetProcAddress(kernel, "InterlockedPopEntrySList");
    at<FARPROC>(0xaa319c) = GetProcAddress(kernel, "InitializeSListHead");
    at<FARPROC>(0xaa3148) = GetProcAddress(kernel, "InterlockedCompareExchange");
    at<FARPROC>(0xaa3150) = GetProcAddress(kernel, "InterlockedExchange");
    at<decltype(&lstrcmpW)>(0xaa3238) = lstrcmpW;
    at<decltype(&FlushInstructionCache)>(0xaa3240) = FlushInstructionCache;
    at<decltype(&InvalidateRgn)>(0xaa3424) = InvalidateRgn;
    at<decltype(&CharNextW)>(0xaa3438) = CharNextW;
    at<decltype(&CreateAcceleratorTableW)>(0xaa34a8) = CreateAcceleratorTableW;
    at<decltype(&GetDesktopWindow)>(0xaa34ac) = GetDesktopWindow;
    at<decltype(&DestroyAcceleratorTable)>(0xaa34b0) = DestroyAcceleratorTable;
    at<decltype(&GetDlgItem)>(0xaa34cc) = GetDlgItem;
    at<decltype(&IsChild)>(0xaa34d4) = IsChild;
    at<decltype(&GetWindow)>(0xaa34d8) = GetWindow;
    at<decltype(&VirtualQuery)>(0xaa3120) = VirtualQuery;
    at<decltype(&GetSystemInfo)>(0xaa3344) = GetSystemInfo;
    at<FARPROC>(0xaa3184) = GetProcAddress(kernel, "GetVersionExA");
    at<FARPROC>(0xaa3204) = GetProcAddress(kernel, "GetVersionExW");
    at<FARPROC>(0xaa31dc) = GetProcAddress(kernel, "InterlockedIncrement");
    at<FARPROC>(0xaa31f0) = GetProcAddress(kernel, "InterlockedDecrement");
    at<decltype(&GetLocalTime)>(0xaa3350) = sessionLocalTime;
    at<decltype(&GetFileAttributesW)>(0xaa3328) = GetFileAttributesW;
    at<decltype(&DeleteFileW)>(0xaa3314) = removeScratchFile;
    at<decltype(&CreateFileW)>(0xaa3320) = openResource;
    at<decltype(&SetFilePointer)>(0xaa3138) = SetFilePointer;
    at<decltype(&GetFileSize)>(0xaa3160) = GetFileSize;
    at<decltype(&WriteFile)>(0xaa3284) = WriteFile;
    at<decltype(&ReadFile)>(0xaa32b8) = ReadFile;
    at<decltype(&CloseHandle)>(0xaa333c) = CloseHandle;
    at<decltype(&MulDiv)>(0xaa3234) = MulDiv;
    at<decltype(&LCMapStringW)>(0xaa3260) = LCMapStringW;
    at<decltype(&CompareStringW)>(0xaa3264) = CompareStringW;
    at<decltype(&GetStringTypeW)>(0xaa3268) = GetStringTypeW;
    at<decltype(&GetCPInfo)>(0xaa3278) = GetCPInfo;
    at<decltype(&HeapSize)>(0xaa32ac) = HeapSize;
    at<decltype(&GetACP)>(0xaa32c4) = GetACP;
    at<decltype(&GetSystemTimeAsFileTime)>(0xaa32c8) = sessionTime;
    at<decltype(&IsProcessorFeaturePresent)>(0xaa32cc) = IsProcessorFeaturePresent;
    at<decltype(&GetTickCount)>(0xaa32e0) = gameTime;
    at<decltype(&Sleep)>(0xaa3228) = waitForAudio;
    at<decltype(&createSound)>(0xaa3070) = createSound;
    at<decltype(&MultiByteToWideChar)>(0xaa32f0) = MultiByteToWideChar;
    at<decltype(&QueryPerformanceCounter)>(0xaa3358) = QueryPerformanceCounter;
    at<decltype(&WideCharToMultiByte)>(0xaa335c) = WideCharToMultiByte;
    at<decltype(&timeGetTime)>(0xaa35b8) = gameTime;
    at<decltype(&GetFileType)>(0xaa325c) = GetFileType;
    at<decltype(&GetUserDefaultLCID)>(0xaa3270) = GetUserDefaultLCID;
    at<decltype(&GetOEMCP)>(0xaa327c) = GetOEMCP;
    at<decltype(&IsValidCodePage)>(0xaa3280) = IsValidCodePage;
    at<decltype(&GetStdHandle)>(0xaa3288) = GetStdHandle;
    at<decltype(&GetStartupInfoW)>(0xaa328c) = GetStartupInfoW;
    at<decltype(&GetCurrentProcess)>(0xaa323c) = GetCurrentProcess;
    at<decltype(&SetUnhandledExceptionFilter)>(0xaa32a4) = SetUnhandledExceptionFilter;
    at<decltype(&InitializeCriticalSection)>(0xaa314c) = InitializeCriticalSection;
    at<decltype(&VirtualFree)>(0xaa318c) = VirtualFree;
    at<decltype(&VirtualAlloc)>(0xaa3190) = VirtualAlloc;
    at<decltype(&lstrcmpiW)>(0xaa31b0) = lstrcmpiW;
    at<decltype(&GetConsoleCP)>(0xaa31b4) = GetConsoleCP;
    at<decltype(&GetConsoleMode)>(0xaa31bc) = GetConsoleMode;
    at<decltype(&SetFilePointerEx)>(0xaa334c) = SetFilePointerEx;
    at<decltype(&lstrcmpiA)>(0xaa3134) = lstrcmpiA;
    at<decltype(&GetModuleHandleA)>(0xaa3168) = GetModuleHandleA;
    at<decltype(&GetModuleFileNameW)>(0xaa3248) = GetModuleFileNameW;
    at<decltype(&CreateSemaphoreW)>(0xaa3340) = CreateSemaphoreW;
    at<decltype(&RegisterWindowMessageW)>(0xaa349c) = RegisterWindowMessageW;
    at<decltype(&RegisterClassExW)>(0xaa34b8) = RegisterClassExW;
    at<decltype(&LoadCursorW)>(0xaa34bc) = LoadCursorW;
    at<decltype(&GetClassInfoExW)>(0xaa34c0) = GetClassInfoExW;
    at<decltype(&FreeResource)>(0xaa313c) = FreeResource;
    at<decltype(&FindResourceA)>(0xaa3154) = FindResourceA;
    at<decltype(&SizeofResource)>(0xaa31cc) = SizeofResource;
    at<decltype(&FindResourceW)>(0xaa31e0) = FindResourceW;
    at<decltype(&LockResource)>(0xaa31e4) = LockResource;
    at<decltype(&LoadResource)>(0xaa31e8) = LoadResource;
    at<decltype(&GetClientRect)>(0xaa33d8) = GetClientRect;
    at<decltype(&ScreenToClient)>(0xaa33e8) = ScreenToClient;
    at<decltype(&GetCursor)>(0xaa345c) = getCursor;
    at<decltype(&GetCursorPos)>(0xaa3484) = cursorPosition;
    at<decltype(&RegQueryValueExA)>(0xaa3004) = RegQueryValueExA;
    at<decltype(&RegCloseKey)>(0xaa301c) = RegCloseKey;
    at<decltype(&RegOpenKeyA)>(0xaa304c) = RegOpenKeyA;
    at<decltype(&CompareStringA)>(0xaa3140) = CompareStringA;
    at<decltype(&GetFullPathNameA)>(0xaa3144) = GetFullPathNameA;
    at<decltype(&GlobalHandle)>(0xaa31d8) = GlobalHandle;
    at<decltype(&GlobalFree)>(0xaa31ec) = GlobalFree;
    at<decltype(&GetDriveTypeW)>(0xaa31f4) = GetDriveTypeW;
    at<decltype(&GetLocaleInfoW)>(0xaa3208) = GetLocaleInfoW;
    at<decltype(&GetSystemDirectoryW)>(0xaa320c) = GetSystemDirectoryW;
    at<decltype(&FreeLibrary)>(0xaa3218) = FreeLibrary;
    at<decltype(&GlobalUnlock)>(0xaa322c) = GlobalUnlock;
    at<decltype(&GlobalLock)>(0xaa3230) = GlobalLock;
    at<decltype(&GlobalAlloc)>(0xaa32f4) = GlobalAlloc;
    at<decltype(&LocalFree)>(0xaa32fc) = LocalFree;
    at<decltype(&FormatMessageW)>(0xaa3300) = FormatMessageW;
    at<decltype(&GetSystemMetrics)>(0xaa33b8) = GetSystemMetrics;
    at<decltype(&GetDC)>(0xaa33e4) = GetDC;
    at<decltype(&ReleaseDC)>(0xaa341c) = ReleaseDC;
    at<decltype(&SetTextColor)>(0xaa3078) = SetTextColor;
    at<decltype(&CreateCompatibleDC)>(0xaa3084) = CreateCompatibleDC;
    at<decltype(&DeleteDC)>(0xaa3088) = DeleteDC;
    at<decltype(&CreateFontIndirectW)>(0xaa308c) = CreateFontIndirectW;
    at<decltype(&DeleteObject)>(0xaa3090) = DeleteObject;
    at<decltype(&SetBkMode)>(0xaa3094) = SetBkMode;
    at<decltype(&GetTextExtentPoint32W)>(0xaa3098) = GetTextExtentPoint32W;
    at<decltype(&SelectObject)>(0xaa309c) = SelectObject;
    at<decltype(&TextOutW)>(0xaa30a0) = TextOutW;
    at<decltype(&GetTextMetricsW)>(0xaa30a4) = GetTextMetricsW;
    at<decltype(&EnumFontFamiliesExW)>(0xaa30a8) = EnumFontFamiliesExW;
    at<decltype(&GdiFlush)>(0xaa30ac) = GdiFlush;
    at<decltype(&CreateDIBSection)>(0xaa30b0) = CreateDIBSection;
    at<decltype(&GetDeviceCaps)>(0xaa30c8) = GetDeviceCaps;
    at<decltype(&GetStockObject)>(0xaa30cc) = GetStockObject;
    at<decltype(&GetObjectW)>(0xaa30d4) = GetObjectW;
    at<decltype(&CreateFontW)>(0xaa30d8) = CreateFontW;
    at<decltype(&ExtTextOutW)>(0xaa30dc) = ExtTextOutW;
    at<decltype(&ExtTextOutA)>(0xaa30e4) = ExtTextOutA;
    at<decltype(&CreateFontIndirectA)>(0xaa30f0) = CreateFontIndirectA;
    at<decltype(&SetBkColor)>(0xaa30f8) = SetBkColor;
    at<decltype(&GetCharacterPlacementW)>(0xaa30fc) = GetCharacterPlacementW;
    at<decltype(&GetTextMetricsA)>(0xaa3108) = GetTextMetricsA;
    at<decltype(&GetGlyphOutlineW)>(0xaa3110) = GetGlyphOutlineW;
    at<decltype(&OutputDebugStringA)>(0xaa3180) = OutputDebugStringA;
    at<decltype(&lstrlenA)>(0xaa3188) = lstrlenA;
    at<decltype(&OutputDebugStringW)>(0xaa32d8) = OutputDebugStringW;
    at<decltype(&BitBlt)>(0xaa307c) = BitBlt;
    at<decltype(&CreateSolidBrush)>(0xaa3080) = CreateSolidBrush;
    at<decltype(&AddFontMemResourceEx)>(0xaa30b8) = AddFontMemResourceEx;
    at<decltype(&SetStretchBltMode)>(0xaa30bc) = SetStretchBltMode;
    at<decltype(&StretchBlt)>(0xaa30c0) = StretchBlt;
    at<decltype(&CreateBitmap)>(0xaa30c4) = CreateBitmap;
    at<decltype(&CreateCompatibleBitmap)>(0xaa30d0) = CreateCompatibleBitmap;
    at<decltype(&MoveToEx)>(0xaa30e0) = MoveToEx;
    at<decltype(&SetMapMode)>(0xaa30e8) = SetMapMode;
    at<decltype(&SetTextAlign)>(0xaa30ec) = SetTextAlign;
    at<decltype(&GetFontLanguageInfo)>(0xaa30f4) = GetFontLanguageInfo;
    at<decltype(&GetCharacterPlacementA)>(0xaa3100) = GetCharacterPlacementA;
    at<decltype(&GetGlyphOutlineA)>(0xaa3104) = GetGlyphOutlineA;
    at<decltype(&GetObjectA)>(0xaa310c) = GetObjectA;
    at<decltype(&ClientToScreen)>(0xaa33f0) = ClientToScreen;
    at<decltype(&GetWindowLongW)>(0xaa33fc) = GetWindowLongW;
    at<decltype(&GetClassNameW)>(0xaa34c4) = GetClassNameW;
    at<decltype(&IsWindow)>(0xaa34c8) = IsWindow;
    at<decltype(&GetWindowRect)>(0xaa3500) = GetWindowRect;
    at<decltype(&mmioSetInfo)>(0xaa35b0) = mmioSetInfo;
    at<decltype(&mmioAdvance)>(0xaa35b4) = mmioAdvance;
    at<decltype(&TranslateMessage)>(0xaa3508) = TranslateMessage;
    at<decltype(&IsIconic)>(0xaa3478) = IsIconic;
    at<decltype(&PeekMessageW)>(0xaa3474) = messagePoll;
    at<decltype(&GetMessageW)>(0xaa3470) = GetMessageW;
    at<decltype(&IsDialogMessageW)>(0xaa3504) = IsDialogMessageW;
    at<decltype(&DispatchMessageW)>(0xaa350c) = DispatchMessageW;
    at<decltype(&GetWindowPlacement)>(0xaa3480) = GetWindowPlacement;
    at<decltype(&MonitorFromPoint)>(0xaa3540) = MonitorFromPoint;
    at<decltype(&GetMonitorInfoW)>(0xaa3544) = GetMonitorInfoW;
    at<decltype(&SetWindowTextW)>(0xaa3408) = SetWindowTextW;
    at<decltype(&GetWindowTextW)>(0xaa340c) = GetWindowTextW;
    at<decltype(&GetWindowTextLengthW)>(0xaa3410) = GetWindowTextLengthW;
    at<decltype(&IsWindowEnabled)>(0xaa3528) = IsWindowEnabled;
    at<decltype(&GetMenu)>(0xaa3530) = GetMenu;
    at<decltype(&SetMenu)>(0xaa3534) = SetMenu;
    at<decltype(&UnregisterClassW)>(0xaa33bc) = UnregisterClassW;
    at<decltype(&FillRect)>(0xaa33c8) = FillRect;
    at<decltype(&EndPaint)>(0xaa33c0) = EndPaint;
    at<decltype(&BeginPaint)>(0xaa33c4) = BeginPaint;
    at<decltype(&InvalidateRect)>(0xaa33dc) = InvalidateRect;
    at<decltype(&SendMessageW)>(0xaa33e0) = SendMessageW;
    at<decltype(&SetWindowLongW)>(0xaa33f8) = SetWindowLongW;
    at<decltype(&CreateWindowExW)>(0xaa3400) = CreateWindowExW;
    at<decltype(&DestroyWindow)>(0xaa3404) = DestroyWindow;
    at<decltype(&MoveWindow)>(0xaa3414) = MoveWindow;
    at<decltype(&AdjustWindowRectEx)>(0xaa3418) = AdjustWindowRectEx;
    at<decltype(&SetWindowPos)>(0xaa3420) = SetWindowPos;
    at<decltype(&ShowWindow)>(0xaa3428) = ShowWindow;
    at<decltype(&RedrawWindow)>(0xaa342c) = RedrawWindow;
    at<decltype(&EnableWindow)>(0xaa3430) = EnableWindow;
    at<decltype(&CallWindowProcW)>(0xaa3498) = CallWindowProcW;
    at<decltype(&DefWindowProcW)>(0xaa34a0) = DefWindowProcW;
    at<decltype(&GetSysColor)>(0xaa34b4) = GetSysColor;
    at<decltype(&GetParent)>(0xaa34d0) = GetParent;
    at<decltype(&LoadIconW)>(0xaa3510) = LoadIconW;
    at<decltype(&GetPropW)>(0xaa3514) = GetPropW;
    at<decltype(&SetPropW)>(0xaa3518) = SetPropW;
    at<decltype(&RemovePropW)>(0xaa351c) = RemovePropW;
    at<decltype(&UpdateWindow)>(0xaa353c) = UpdateWindow;
    at<decltype(&mciSendStringW)>(0xaa35bc) = movieCommand;
    at<decltype(&mciGetErrorStringW)>(0xaa35c0) = mciGetErrorStringW;
    at<decltype(&mmioGetInfo)>(0xaa35d0) = mmioGetInfo;
    at<decltype(&mmioDescend)>(0xaa35d4) = mmioDescend;
    at<decltype(&mmioClose)>(0xaa35d8) = mmioClose;
    at<decltype(&mmioSeek)>(0xaa35dc) = mmioSeek;
    at<decltype(&mmioAscend)>(0xaa35e0) = mmioAscend;
    at<decltype(&mmioRead)>(0xaa35e4) = mmioRead;
    at<decltype(&ReleaseSemaphore)>(0xaa3334) = ReleaseSemaphore;
    at<decltype(&WaitForSingleObject)>(0xaa3338) = WaitForSingleObject;
    at<decltype(&EnumDisplaySettingsExW)>(0xaa33d4) = EnumDisplaySettingsExW;
    at<decltype(&AdjustWindowRect)>(0xaa348c) = AdjustWindowRect;
    at<decltype(&CreateIconIndirect)>(0xaa3460) = CreateIconIndirect;
    at<decltype(&DestroyIcon)>(0xaa3464) = DestroyIcon;
    at<decltype(&GetModuleHandleW)>(0xaa31c8) = GetModuleHandleW;
    at<decltype(&HeapReAlloc)>(0xaa31d4) = HeapReAlloc;
    at<decltype(&HeapFree)>(0xaa31fc) = HeapFree;
    at<decltype(&GetProcessHeap)>(0xaa3210) = GetProcessHeap;
    at<decltype(&HeapAlloc)>(0xaa3214) = HeapAlloc;
    at<decltype(&GetProcAddress)>(0xaa321c) = GetProcAddress;
    at<decltype(&SetLastError)>(0xaa3224) = SetLastError;
    at<decltype(&GetCurrentThreadId)>(0xaa3244) = GetCurrentThreadId;
    at<decltype(&DecodePointer)>(0xaa324c) = DecodePointer;
    at<decltype(&DeleteCriticalSection)>(0xaa3250) = DeleteCriticalSection;
    at<decltype(&LeaveCriticalSection)>(0xaa3254) = LeaveCriticalSection;
    at<decltype(&EnterCriticalSection)>(0xaa3258) = EnterCriticalSection;
    at<decltype(&TlsFree)>(0xaa3290) = TlsFree;
    at<decltype(&TlsSetValue)>(0xaa3294) = TlsSetValue;
    at<decltype(&TlsGetValue)>(0xaa3298) = TlsGetValue;
    at<decltype(&TlsAlloc)>(0xaa329c) = TlsAlloc;
    at<decltype(&EncodePointer)>(0xaa32d4) = EncodePointer;
    at<decltype(&InitializeCriticalSectionAndSpinCount)>(0xaa32e4) = InitializeCriticalSectionAndSpinCount;
    at<decltype(&GetLastError)>(0xaa32e8) = GetLastError;
    if (rewindable) {
        // Preserve Windows D3D9 as the independent reference in standard
        // sessions. An OS GPU resource cannot be rewound with game memory.
        at<decltype(&Direct3DCreate9)>(0xaa35f8)=memoryDisplay;
        at<decltype(&EnumDisplaySettingsExW)>(0xaa33d4)=memoryMode;
        at<decltype(&HeapAlloc)>(0xaa3214)=gameAllocate;
        at<decltype(&HeapFree)>(0xaa31fc)=gameFree;
        at<decltype(&HeapSize)>(0xaa32ac)=gameSize;
        at<decltype(&HeapReAlloc)>(0xaa31d4)=gameResize;
        at<decltype(&SetFilePointer)>(0xaa3138)=seekStream;
        at<decltype(&SetFilePointerEx)>(0xaa334c)=seekStream64;
        at<decltype(&GetFileSize)>(0xaa3160)=streamLength;
        at<decltype(&GetFileType)>(0xaa325c)=streamType;
        at<decltype(&ReadFile)>(0xaa32b8)=readStream;
        at<decltype(&CloseHandle)>(0xaa333c)=closeStream;
    }
    if (!VirtualProtect(slots, 0x660, old, &old)) return false;
    using Init = int (__cdecl *)();
    if (!reinterpret_cast<Init>(image + 0x34ddea)() || !reinterpret_cast<Init>(image + 0x34d93b)()
        || reinterpret_cast<Init>(image + 0x355508)()) return false;
    using StaticInit = int (__cdecl *)(int);
    return reinterpret_cast<StaticInit>(image + 0x34ca21)(1) == 0;
}

static void member(Word va, void *object) {
    reinterpret_cast<void (__thiscall *)(void*)>(image + (va - 0x400000))(object);
}

static LONG CALLBACK diagnostic(EXCEPTION_POINTERS *fault) {
    auto *ctx = fault->ContextRecord;
    auto *rec = fault->ExceptionRecord;
    fprintf(stderr, "Native failure %08lx at %08lx (image VA %08lx), operand %08lx\n",
        rec->ExceptionCode, ctx->Eip, ctx->Eip - Word(image) + 0x400000, rec->ExceptionInformation[1]);
    fprintf(stderr, "Registers %08lx %08lx %08lx %08lx %08lx %08lx\n",
        ctx->Eax, ctx->Ebx, ctx->Ecx, ctx->Edx, ctx->Esi, ctx->Edi);
    auto *s = at<Script*>(0xbac45c);
    if (s && s->scene < 228 && s->scenes)
        fprintf(stderr, "Interpreter scene=%u line=%u pc=%u\n", s->scene, s->line,
                Word(s->pc - s->scenes[s->scene].code));
    auto *fp = reinterpret_cast<Word*>(ctx->Ebp);
    fprintf(stderr, "Trace");
    for (int i = 0; i < 20 && Word(fp) >= ctx->Esp && Word(fp) < ctx->Esp + 0x10000; ++i) {
        if (fp[1] < Word(image) || fp[1] > Word(image)+0x6a3000) break;
        fprintf(stderr, " %x", fp[1] - Word(image) + 0x400000);
        fp = reinterpret_cast<Word*>(fp[0]);
    }
    fprintf(stderr, "\n");
    ExitProcess(rec->ExceptionCode);
}

static Word read32(Word p) { return *reinterpret_cast<const Word*>(p); }
static Word global32(Word p) { return at<Word>(p); }
static uint16_t read16(Word p) { return *reinterpret_cast<const uint16_t*>(p); }
static Byte read8(Word p) { return *reinterpret_cast<const Byte*>(p); }
static Word active_menu(void *) {
    return reinterpret_cast<Word (__cdecl *)()>(image + 0x24da40)();
}
static void db_text(Word p, char *out, Word size) {
    if (!WideCharToMultiByte(CP_UTF8, 0, reinterpret_cast<const wchar_t*>(p), -1, out, size, nullptr, nullptr)) ExitProcess(3);
}
static void option_text(Word p, char *out, Word size) {
    const auto &label = *reinterpret_cast<const std::wstring*>(p);
    db_text(reinterpret_cast<Word>(label.c_str()), out, size);
}
#include "session.h"
using NameMap = std::map<std::wstring, Word>;
static_assert(sizeof(std::wstring) == 24 && sizeof(NameMap) == 8);

// The default trace uses the processor's debug support on the host thread.
// In this mode the loaded application's code stays read-only.
// A range-only inspection can leave the breakpoint off in other scenes.
static DWORD observationThread;
static Script *observedScript;
static volatile Word observationTest;
static volatile bool observationReady;

static LONG CALLBACK inspectFetch(EXCEPTION_POINTERS *event) {
    if (event->ExceptionRecord->ExceptionCode!=EXCEPTION_SINGLE_STEP ||
        GetCurrentThreadId()!=observationThread) return EXCEPTION_CONTINUE_SEARCH;
    auto *cpu=event->ContextRecord;
    if ((cpu->Dr6&1) && (cpu->Dr0==Word(&observationTest) || cpu->Dr0==Word(&observedScript->scene))) {
        cpu->Dr0=Word(&observedScript->scene);
        cpu->Dr7=trace_fetches ? 4u : (0xd0001u | (observedScript->scene==inspect_scene ? 4u : 0u));
        observationReady=true;
    } else if ((cpu->Dr6&2) && cpu->Eip==Word(image+0x273c90)) {
        const DWORD error=GetLastError();
        report_instruction(cpu->Esi);
        SetLastError(error);
        cpu->EFlags|=0x10000u; // Resume once at the original instruction.
    } else {
        return EXCEPTION_CONTINUE_SEARCH;
    }
    cpu->Dr6&=~3u;
    return EXCEPTION_CONTINUE_EXECUTION;
}

static constexpr DWORD configureTrace=0xe0420001;
static int setObservationPoints(EXCEPTION_POINTERS *event) {
    if (event->ExceptionRecord->ExceptionCode!=configureTrace) return EXCEPTION_CONTINUE_SEARCH;
    auto *cpu=event->ContextRecord;
    if (cpu->Dr7&0xffu) protocol_error("Instruction tracing needs unused debug registers");
    cpu->ContextFlags|=CONTEXT_DEBUG_REGISTERS;
    cpu->Dr0=Word(&observationTest);
    cpu->Dr1=Word(image+0x273c90);
    cpu->Dr7=0xd0001u; // A four-byte write at Dr0. Dr1 initially disabled.
    return EXCEPTION_CONTINUE_EXECUTION;
}

static void observeDispatch(Script *script) {
    observationThread=GetCurrentThreadId();
    observedScript=script;
    if (!AddVectoredExceptionHandler(1,inspectFetch)) protocol_error("Cannot observe x86 instruction fetches");
    __try {
        RaiseException(configureTrace,0,0,nullptr);
    } __except(setObservationPoints(GetExceptionInformation())) {}
    observationTest=1;
    if (!observationReady) protocol_error("The x86 hardware watchpoint did not fire");
}

// In checkpoint mode a Windows debug exception for each individual fetch
// dominates a fork. Build 6751983 has six bytes of alignment immediately
// before the fetch and one loop edge back to it. Use those padding bytes
// for a profiler call in the host's private mapping. Both entry paths then
// execute the original fetch at 0x673c90. Keep the hardware trace above as
// an independent reference for the whole event stream.
__declspec(noinline) static void __cdecl countFetch(Word script) {
    const DWORD error=GetLastError();
    report_instruction(script);
    SetLastError(error);
}

__declspec(naked) static void sampleFetch() {
    __asm {
        pushfd
        pushad
        mov ebx, esp
        sub esp, 200h
        and esp, -16
        fxsave [esp]
        push esi
        call countFetch
        add esp, 4
        fxrstor [esp]
        mov esp, ebx
        popad
        popfd
        ret
    }
}

static void profileDispatch() {
    auto *padding=&at<Byte>(0x673c8a);
    auto *edge=&at<Byte>(0x67440f);
    if (memcmp(padding,"\x8d\x9b\0\0\0\0",6) || edge[0]!=0x0f || edge[1]!=0x84 ||
        at<Word>(0x674411)!=0x673c90u-0x674415u)
        protocol_error("Unexpected dispatcher alignment or loop edge");
    const SIZE_T size=edge+6-padding;
    DWORD previous,unused;
    if (!VirtualProtect(padding,size,PAGE_WRITECOPY,&previous))
        protocol_error("Cannot prepare the private profiler");
    padding[0]=0xe8;
    at<Word>(0x673c8b)=Word(&sampleFetch)-Word(padding+5);
    padding[5]=0x90;
    at<Word>(0x674411)=0x673c8au-0x674415u;
    if (!VirtualProtect(padding,size,previous,&unused) ||
        !FlushInstructionCache(GetCurrentProcess(),padding,size))
        protocol_error("Cannot finish the private profiler");
}

static void checkOmv(const std::wstring &root) {
    using Open = Byte (__thiscall *)(Byte *,const std::wstring *,Word,Word);
    using Frame = Word (__thiscall *)(Byte *,Word,Word);
    using Decode = Byte (__thiscall *)(Byte *,Word,Word *,Word,Word,Word,Word);
    alignas(16) Byte decoder[0x310]{};
    member(0x6e23d0,decoder);
    const std::wstring path=root+L"\\mov\\SZZC.omv";
    if (!reinterpret_cast<Open>(image+0x2e2930)(decoder,&path,0,0))
        protocol_error("OMV open failed");
    std::vector<Word> pixels(omv_size(Word(decoder)));
    for (Word n=0;n<read32(Word(decoder)+0x11c);++n) {
        Word frame=reinterpret_cast<Frame>(image+0x2e3910)(decoder,omv_time(Word(decoder),n),0);
        if (frame!=n || !reinterpret_cast<Decode>(image+0x2e39e0)(
                decoder,frame,pixels.data(),4*read32(Word(decoder)+0xc8),0,n==0,0))
            protocol_error("OMV frame decode failed");
        report_omv(Word(decoder),Word(pixels.data()),frame);
    }
    member(0x6e2460,decoder);
}

static void checkpoint_host(Checkpoint *p,void *) {
    DWORD error=GetLastError();
    if (!rewindable || at<Byte *>(0x4ebe290) || playerLength)
        protocol_error("Cannot snapshot an active desktop media player");
    checkpointStreams(p);
    checkpoint_storage(p);
    checkpoint_video(p);
    preserve(p,&at<Byte>(0xb4c000),0x43822f0);
    preserve(p,at<Byte *>(0xbac514),0xab1210);
    preserve(p,*reinterpret_cast<Word **>(__readfsdword(0x2c)),8);
    checkpointStack(p,loopStack);
    checkpointStack(p,soundStack);
    PRESERVE(p,frameTime);
    PRESERVE(p,keyboard);
    PRESERVE(p,nextMix);
    PRESERVE(p,frameWait);
    PRESERVE(p,soundCaller);
    PRESERVE(p,pointerPosition);
    PRESERVE(p,gameCursor);
    PRESERVE(p,playerStart);
    PRESERVE(p,error);
    SetLastError(error);
}

static bool firstScene(const wchar_t *exe) {
    SetErrorMode(SEM_NOGPFAULTERRORBOX);
    rewindable=GetEnvironmentVariableW(L"SIGLUS_CHECKPOINTS",nullptr,0)!=0;
    if (rewindable) initialize_storage();
    if (!initRuntime(exe)) return false;
    // Let COM and the runtime handle their own first-chance exceptions.
    SetUnhandledExceptionFilter(diagnostic);
    wchar_t epoch[32];
    if (GetEnvironmentVariableW(L"SIGLUS_EPOCH",epoch,32)) {
        startFileTime = (wcstoull(epoch,nullptr,10) + 11644473600ULL)*10000000;
    }
    at<Byte*>(0x4ebe3a8) = image;
    using Assign = void (__thiscall *)(Byte*, const wchar_t*, Word);
    const auto assign = reinterpret_cast<Assign>(image+0x12e720);
    assign(&at<Byte>(0x4ebe3f8), L"siglus_engine",13);
    using Clock = __time64_t (__cdecl *)(__time64_t *);
    using Seed = void (__cdecl *)(Word);
    auto second = reinterpret_cast<Clock>(image+0x346b5d)(nullptr);
    reinterpret_cast<Seed>(image+0x346b4d)(Word(second));
    using ModuleInit = Word (__stdcall *)(Word,Word,Word);
    reinterpret_cast<ModuleInit>(image+0x29b770)(0,0,0);
    member(0x5c97d0,nullptr);
    // The original constructor binds these pointers into one engine object.
    // Call frames use both absolute globals and offsets from that same base.
    std::vector<Byte> storage(0xab1210);
    Byte *app = storage.data();
    member(0x69baa0, app);
    at<Byte*>(0xbac514) = app;
    at<Byte*>(0xbac50c) = app + 0x18;
    Byte *config = at<Byte*>(0xbac510) = app + 0x54;
    at<Byte*>(0xbac508) = app + 0xa4e06c;
    Byte *engine = at<Byte*>(0xbac504) = app + 0xa4e108;
    std::wstring root(exe);
    root.erase(root.find_last_of(L"\\/"));
    if (rewindable) assign(&at<Byte>(0x4ebe3c8),root.data(),root.size());
    else new (&at<Byte>(0x4ebe3c8)) std::wstring(root);
    using Setup = Byte (__cdecl *)();
    if (!reinterpret_cast<Setup>(image + 0x2807f0)() || !reinterpret_cast<Setup>(image + 0x29f670)()
        || !reinterpret_cast<Setup>(image + 0x288e90)() || !reinterpret_cast<Setup>(image + 0x28d6f0)()) return false;
    Script &script = *reinterpret_cast<Script*>(engine + 0x4af9c);
    Byte *debug = engine + 0x4a5b8;
    at<Word>(0xbac500) = 0;
    printf("config objects=%u windows=%u\n", *reinterpret_cast<Word*>(config+0x2077c),
        *reinterpret_cast<Word*>(config+0xa3e7c4));
    width = *reinterpret_cast<Word*>(config + 0x7c);
    height = *reinterpret_cast<Word*>(config + 0x80);
    // The original startup has no command-line overrides in a fresh profile.
    script.scene = 0xffffffff;
    *reinterpret_cast<Word*>(debug+4) = 0xffffffff;
    *reinterpret_cast<Word*>(debug+0x1ac) = *reinterpret_cast<Word*>(debug+0x1b0) = INT_MAX;
    debug[0x198] = debug[0x199] = 1;
    const auto &startup = *reinterpret_cast<std::wstring*>(config + 0x84);
    assign(debug + 0xac, startup.data(), startup.size());
    *reinterpret_cast<Word*>(debug + 0xc4) = *reinterpret_cast<Word*>(config + 0x9c);
    debug[0x190] = config[0xbbc4];
    memcpy(debug+0x194, config+0xbbc8, 4);
    memcpy(debug+0x11c, config+0xbb7c, 24);
    auto &face = *reinterpret_cast<std::wstring*>(config + 0xbba8);
    assign(debug + 0x178, face.data(), face.size());
    for (auto offset : {0x13c,0x140,0x14c,0x150}) *reinterpret_cast<Word*>(debug+offset) = 255;
    for (auto offset : {0x08, 0x20, 0x28, 0x30, 0x50}) {
        *reinterpret_cast<Word*>(debug+offset) = width;
        *reinterpret_cast<Word*>(debug+offset+4) = height;
    }
    *reinterpret_cast<Word*>(debug+0x48) = *reinterpret_cast<Word*>(debug+0x4c) = 100;
    if (!reinterpret_cast<Setup>(image + 0x22b090)()) return false;
    assign(at<Byte*>(0xbac4d8) + 0x48, scratch.c_str(), scratch.size());
    debug[1] = 1;
    *reinterpret_cast<Word*>(engine+0x4a5a8) = 1;
    *reinterpret_cast<Word*>(engine+0x4a5ac) = 2;
    engine[0x4a5b0] = engine[0x4a5b1] = 1;
    *reinterpret_cast<Word*>(engine+0x4a5b4) = 1;
    member(0x652fa0, nullptr);
    debug[0xa4] = debug[0xa5] = *reinterpret_cast<Word*>(engine+0x4a5a8)!=0;
    *reinterpret_cast<Word*>(debug+0xa8) = *reinterpret_cast<Word*>(engine+0x4a5ac);
    using Initialize = Byte (__thiscall *)(void *);
    if (!reinterpret_cast<Initialize>(image+0x284f00)(engine+0x4a580)) return false;
    member(0x65f400, nullptr);
    if (!reinterpret_cast<Setup>(image + 0x22cdb0)()) return false;
    if (*reinterpret_cast<Word*>(config+0x15b58) != 1) return false;
    const auto &font = *reinterpret_cast<std::wstring*>(config+0x14358);
    const auto fontFile = root + L"\\dat\\" + font;
    if (!AddFontResourceExW(fontFile.c_str(), FR_PRIVATE, nullptr)) {
        fputs("Could not load the private game font\n", stderr);
        return false;
    }
    auto window = surface = CreateWindowExW(0, L"STATIC", nullptr, WS_POPUP, 0, 0, width, height,
                                  HWND_MESSAGE, nullptr, GetModuleHandleW(nullptr), nullptr);
    if (!window) return false;
    at<HWND>(0x4ebe3ac) = window;
    *reinterpret_cast<HWND*>(at<Byte*>(0xbac454)+4) = window;
    RECT outer{};
    using WindowRect = RECT* (__thiscall *)(Byte*, RECT*);
    reinterpret_cast<WindowRect>(image+0x2c12d0)(at<Byte*>(0xbac454), &outer);
    *reinterpret_cast<Word*>(debug+0x38) = outer.right-outer.left;
    *reinterpret_cast<Word*>(debug+0x3c) = outer.bottom-outer.top;
    using ClientSize = void (__thiscall *)(void*, Word, Word);
    reinterpret_cast<ClientSize>(image+0x2c1150)(at<Byte*>(0xbac454), width, height);
    if (!reinterpret_cast<Setup>(image + 0x22d9d0)()) {
        fputs("Unable to start the native texture device\n", stderr);
        return false;
    }
    printf("texture device %ux%u\n", width, height);
    using Resize = void (__thiscall *)(void*, Word);
    using InitSound = Byte (__stdcall *)(HWND);
    if (!reinterpret_cast<InitSound>(image+0x2e1c90)(window)) return false;
    hostFiber = ConvertThreadToFiberEx(nullptr, FIBER_FLAG_FLOAT_SWITCH);
    if (!hostFiber) return false;
    soundFiber = CreateFiberEx(0, 0, FIBER_FLAG_FLOAT_SWITCH,
            reinterpret_cast<LPFIBER_START_ROUTINE>(image+0x2dfb80), &at<Byte>(0x4ebe300));
    if (!soundFiber) return false;
    member(0x6e4050, nullptr);
    UpdateWindow(window);
    reinterpret_cast<Resize>(image+0x2c1a60)(at<Byte*>(0xbac454),1);
    Word cursorCount = *reinterpret_cast<Word*>(config + 0xb58c);
    reinterpret_cast<Resize>(image + 0x230c60)(engine + 0x4b084, cursorCount);
    for (Word i = 0; i < cursorCount; ++i)
        reinterpret_cast<Resize>(image + 0x280ea0)(
            *reinterpret_cast<Byte**>(engine + 0x4b084) + i*12, i);
    Operands &operands = *at<Operands*>(0xbac49c);
    operands.capacity = 1024;
    operands.ints = static_cast<Word*>(gameAllocate(GetProcessHeap(), HEAP_ZERO_MEMORY, 4096));
    if (!operands.ints) return false;
    member(0x6a4cc0, engine + 0x4b068);
    member(0x650690, nullptr);
    member(0x6506e0, nullptr);
    member(0x60c850, nullptr);
    debug[0x68] = engine[0x4a8c8];
    memcpy(debug+0x6c, engine+0x4a8d0, 4);
    memcpy(debug+0x70, engine+0x4a8d8, 4);
    using FontList = void (__thiscall *)(Byte*, HWND, HWND, Word, HWND, Word);
    const auto orientation = *reinterpret_cast<Word*>(config+0x10bd8);
    reinterpret_cast<FontList>(image+0x2b0090)(engine+0x4b0bc, window, window, 0, window, orientation==1 ? 2 : 1);
    const std::wstring archive = L"SceneZH.pck";
    using Load = Byte (__thiscall *)(Script*, const std::wstring*);
    if (!reinterpret_cast<Load>(image + 0x297330)(&script, &archive)) {
        fputs("Native scene loading failed\n", stderr);
        return false;
    }
    Scene *scenes = script.scenes;
    auto &names = *reinterpret_cast<NameMap*>(script.maps);
    printf("Native loader: %u scenes, %u names\n", script.header[20], names.size());
    Byte *vars = engine + 0x556b8;
    if (at<Byte*>(0xbac418) != vars) return false;
    member(0x5bcd90, vars);
    member(0x60d060, nullptr);
    printf("Native database count=%u\n", *reinterpret_cast<Word*>(at<Byte*>(0xbac478) + 0xb0));
    member(0x67e390, engine+0x4b0f8);
    member(0x67d270, engine+0x4b1e8);
    member(0x6a5a60, engine+0x4b2a0);
    // Allocate a clean per-scene flag vector using the engine's sizes. No
    // previously persisted game state enters the host.
    using Bytes = void (__thiscall *)(void*, Word, Byte*);
    reinterpret_cast<Resize>(image+0x230b50)(engine+0x4b2a8, script.header[20]);
    Byte zero = 0;
    auto *flags = *reinterpret_cast<Byte**>(engine+0x4b2a8);
    for (Word i = 0; i < script.header[20]; ++i)
        reinterpret_cast<Bytes>(image+0x230a70)(flags+12*i, scenes[i].header[32], &zero);
    member(0x69e6e0, engine+0x4b2b4);
    Word voices = *reinterpret_cast<Word*>(config+0x103f0);
    if (voices) {
        reinterpret_cast<Resize>(image+0x230fa0)(engine+0x4b2c8, voices);
        Byte *rows = *reinterpret_cast<Byte**>(engine+0x4b2c8);
        for (Word i = 0; i < voices; ++i) {
            const auto *input = reinterpret_cast<const std::wstring*>(config+0xbbf0+0x48*i);
            assign(rows+0x1c*i, input->data(), input->size());
            auto kind = *reinterpret_cast<Word*>(config+0xbc08+0x48*i);
            rows[0x1c*i+0x18] = (kind != 0 && kind != 2);
        }
    }
    member(0x680d10, engine+0x4b2d4);
    member(0x6a6090, engine+0x4b2e0);
    member(0x67dd80, engine+0x4b3ec);
    member(0x67dde0, engine+0x4b3f8);
    member(0x5fd630, engine + 0x6217c);
    // Exercise the engine's own first-launch behavior in an empty profile.
    if (!reinterpret_cast<Setup>(image+0x252780)() || !reinterpret_cast<Setup>(image+0x253c70)()
        || !reinterpret_cast<Setup>(image+0x254260)()) return false;
    member(0x616260, nullptr);
    using Environment = void (__fastcall *)(Byte);
    reinterpret_cast<Environment>(image+0x276f90)(1);
    member(0x682100, nullptr);
    member(0x6831c0, nullptr);
    member(0x6839f0, nullptr);
    member(0x683a70, nullptr);
    const Word title = names.at(L"_system_title");
    loopEntry=image+0x240f11;
    loopFiber=CreateFiberEx(0,0,FIBER_FLAG_FLOAT_SWITCH,eventLoop,engine);
    if (!loopFiber) return false;
    SwitchToFiber(loopFiber);
    if (!script.pc || script.scene>=script.header[20]) return false;
    if (GetEnvironmentVariableW(L"SIGLUS_MEDIA_CHECK", nullptr, 0)) {
        auto *movie = engine + 0x62538;
        using Play = void (__thiscall *)(Byte*,const std::wstring*,int,int,int,int);
        using Mode = Word (__thiscall *)(Byte*);
        const std::wstring name = L"OP00";
        Session test{};
        if (rewindable) {
            advanceTo(16);  // Let the audio fiber reach its first yield.
            snapshot_input(&test,nullptr,"save");
        }
        for (int i=0;i<(rewindable ? 3 : 1);++i) {
            if (i) snapshot_input(&test,nullptr,"restore");
            reinterpret_cast<Play>(image+0x1cac60)(movie,&name,0,0,width,height);
            printf("movie-state %u\n",reinterpret_cast<Mode>(image+0x1cb350)(movie));
            inspectPlayer();
            if (!playerLength) protocol_error("Expected embedded OP00 playback");
            using SetVolume = void (__thiscall *)(Byte*,int);
            movieSettings.requested=-1;
            reinterpret_cast<SetVolume>(image+0x1cb230)(movie,255);
            if (movieSettings.requested!=100) protocol_error("Movie volume update was not intercepted");
            inspectPlayer();
            member(0x5cacb0,movie);
            inspectPlayer();
            if (playerLength) protocol_error("Desktop movie controller still active after close");
        }
        if (rewindable) snapshot_input(&test,nullptr,"drop");
        else checkOmv(root);
        return true;
    }
    puts("local state initialized");
    using Input = void (__stdcall *)(UINT, WPARAM, LPARAM);
    auto input = reinterpret_cast<Input>(image + 0x2b2940);
    keyboard[VK_CONTROL] = keyboard[VK_LCONTROL] = -32768;
    input(WM_KEYDOWN, VK_CONTROL, 1);
    char watchList[4096]={};
    if (GetEnvironmentVariableA("SIGLUS_WATCH",watchList,sizeof watchList)>=sizeof watchList)
        protocol_error("Too many observed variables");
    configure_watch(watchList);
    char scope[64]={};
    if (GetEnvironmentVariableA("SIGLUS_INSTRUCTIONS",scope,sizeof scope)>=sizeof scope)
        protocol_error("Instruction range too long");
    if (configure_inspection(scope,GetEnvironmentVariableW(L"SIGLUS_DISPATCH",nullptr,0)!=0)) {
        if (rewindable && trace_fetches) profileDispatch();
        else observeDispatch(&script);
    }
    Session session{};
    session.trace = GetEnvironmentVariableW(L"SIGLUS_TRACE", nullptr, 0)!=0;
    session.prompt = GetEnvironmentVariableW(L"SIGLUS_PROMPT", nullptr, 0)!=0;
    track_history = GetEnvironmentVariableW(L"SIGLUS_HISTORY", nullptr, 0)!=0;
    session.clock_units = 1000;
    session.checkpoints = rewindable;
    for (Word step = 0; step < FRAME_LIMIT; ++step) {
        inspect_frame=step;
        Word click = session.click;
        session.now = Word(session.clock_units/60);
        advanceTo(session.now);
        waitForPlayback();
        int event=return_input(&session,step);
        if (event==CTRL_UP || event==CTRL_DOWN) {
            bool down=event==CTRL_DOWN;
            keyboard[VK_CONTROL]=keyboard[VK_LCONTROL]=down?-32768:0;
            input(down?WM_KEYDOWN:WM_KEYUP,VK_CONTROL,down?1:0xc0000001);
        } else if (event==RIGHT_DOWN || event==RIGHT_UP) {
            bool down=event==RIGHT_DOWN;
            keyboard[VK_RBUTTON]=down?-32768:0;
            input(down?WM_RBUTTONDOWN:WM_RBUTTONUP,down?MK_RBUTTON:0,MAKELPARAM(session.x,session.y));
        }
        if (click && (step == click || step == click+1)) {
            const bool down = step == click;
            keyboard[VK_LBUTTON] = down ? -32768 : 0;
            input(down ? WM_LBUTTONDOWN : WM_LBUTTONUP, down ? MK_LBUTTON : 0,
                  MAKELPARAM(session.x, session.y));
        }
        frameWait=0;
        SwitchToFiber(loopFiber);
        if (debug[0x1eb]) return false;
        inspectPlayer();
        session.clock_units += (frameTime-session.now)*60;
        session.now=frameTime;
        session.clock_units += frameWait>16 ? frameWait*60 : 1000;
        if (!observe_frame(&session, step, title, nullptr, nextMix, frameWait)) return true;
        step=session.step;
        if (session.click == step+2) {
            pointerPosition = {LONG(session.x), LONG(session.y)};
            if (!ClientToScreen(surface, &pointerPosition)) return false;
        }
    }
    return false;
}

int wmain(int argc, wchar_t **argv) {
    setvbuf(stdout, nullptr, _IOFBF, 65536);
    if (!join_batch_job()) { fputs("Cannot join the verification job\n",stderr); return 3; }
    if (argc != 2 && argc != 4) { fputs("Expected absolute path to SiglusEngine_Steam.exe [scene PRIVATE_DIRECTORY]\n", stderr); return 2; }
    image = reinterpret_cast<Byte*>(loadLocalImage(argv[1], 9570304,
        "116a1b6ab5902bb6dc49e25086b1ef6f07d941dbb090b497fb7a158e997dea2d"));
    if (!image) { fputs("Expected the original Steam 6751983 executable\n", stderr); return 2; }
    if (at<Byte*>(0x673c3f) != &at<Byte>(0x4ebe31c)) {
        fputs("The Windows loader did not relocate the dispatcher\n", stderr);
        return 2;
    }
    if (argc == 4) {
        scratch = argv[3];
        if (scratch.find(L"\\siglus-session-") == std::wstring::npos
            || GetFileAttributesW((scratch + L"\\movie.dat").c_str()) != INVALID_FILE_ATTRIBUTES) return 2;
        return !wcscmp(argv[2], L"scene") && firstScene(argv[1]) ? 0 : 1;
    }
    return dispatch_test(nullptr, execute_sample) ? 0 : 1;
}
