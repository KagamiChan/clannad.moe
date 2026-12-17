#pragma once

#include "checkpoint.h"
#include <stdint.h>
#include <stdbool.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif
// Checkpoint mode keeps device allocations in an address-stable arena.
// The x86 game still owns every interpreter, scheduler and controller call.
typedef uint8_t U8;
typedef uint32_t U32;
typedef uint64_t U64;
typedef struct { U32 *args; U32 value, count; } DeviceCall;
void initialize_storage(void);
U32 allocate(U32 bytes,bool clear);
U32 block_size(U32 ptr);
U32 resize(U32 ptr,U32 bytes,bool clear);
void release(U32 ptr);
void video(DeviceCall *r,U32 method);
void checkpoint_storage(Checkpoint *p);
void checkpoint_video(Checkpoint *p);
U32 video_callback(U32 slot);
__declspec(noreturn) void device_error(U32 value,const char *reason);
extern U32 width,height;
#ifdef __cplusplus
}
#else
#define fail device_error
typedef DeviceCall Abi;
enum { API_Direct3DCreate9=0xaa35f8 };
static inline void *address(U32 ptr,U32 bytes) {
    if (ptr<0x10000 || ptr>UINT32_MAX-bytes) fail(ptr,"Bad device pointer");
    return (void *)(uintptr_t)ptr;
}
#define D(ptr) (*(U32 *)address((ptr),4))
#define ARG(n) (r->args[n])
#define OUT(v,n) do { r->value=(v); r->count=(n); return; } while(0)
extern U32 capacity;
#endif
