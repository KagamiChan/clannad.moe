#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#undef OUT
#endif
#ifdef SIGLUS_X86_DEVICE
#include "../x86_device.h"
#include <intrin.h>
#else
#include "host.h"
#endif

// The arena reserves disjoint ranges for static image data, the native
// stacks represented in the original object layout, and dynamic data.
U8 *storage;
#ifdef SIGLUS_X86_DEVICE
U32 capacity=768u*1024*1024;
enum { FIRST=16, HEADER=16, IN_USE=1 };
static U32 actual(U32 offset) { return (U32)(storage+offset); }
static U32 relative(U32 ptr) { return ptr-(U32)storage; }
#else
U32 capacity=0x40000000;
enum { FIRST=0x08000000, HEADER=16, IN_USE=1 };
static U32 actual(U32 offset) { return offset; }
static U32 relative(U32 ptr) { return ptr; }
#endif
// Commitment is a host resource. The allocator never exposes a byte
// beyond frontier. A rewind still restores all bytes up to peak and
// zeros any later extension, independently of the backing reservation.
#ifdef _WIN32
static U32 committed;
static void commit_through(U32 end) {
    if (end<=committed) return;
    const U32 chunk=4u*1024*1024;
    U32 next=(end+chunk-1)&~(chunk-1);
    if (next>capacity) next=capacity;
    if (!VirtualAlloc(storage+committed,next-committed,MEM_COMMIT,PAGE_READWRITE))
        fail(end,"Unable to commit engine data");
    committed=next;
}
#endif

void initialize_storage(void) {
#ifdef _WIN32
    storage=VirtualAlloc(NULL,capacity,MEM_RESERVE,PAGE_READWRITE);
    if (!storage) fail(capacity,"Unable to reserve engine data");
    commit_through(FIRST);
#else
    storage=calloc(1,capacity);
    if (!storage) fail(capacity,"Unable to reserve engine data");
#endif
}

typedef struct { U32 size,previous,next,link; } Block;
static U32 heads[32];
static U32 frontier=FIRST;
static U32 tail, peak=FIRST;

static Block *block(U32 p) {
    if (p<FIRST || p>=frontier || p%16) fail(p,"Bad heap block");
    return (Block *)(storage+p);
}
static U32 size_class(U32 n) {
#ifdef _MSC_VER
    unsigned long index;
    _BitScanReverse(&index,n);
    return index;
#else
    return 31-__builtin_clz(n);
#endif
}
static void unlink_block(U32 p) {
    Block *b=block(p);
    if (b->link) block(b->link)->next=b->next;
    else heads[size_class(b->size)]=b->next;
    if (b->next) block(b->next)->link=b->link;
}
static void add_block(U32 p) {
    Block *b=block(p);
    U32 *head=&heads[size_class(b->size)];
    b->next=*head;
    b->link=0;
    if (*head) block(*head)->link=p;
    *head=p;
}
static U32 rounded(U32 n) {
    if (n>capacity-FIRST-32) fail(n,"Allocation too large");
    return ((n?n:1)+HEADER+15)&~15u;
}
static void split(U32 p,U32 size) {
    Block *b=block(p);
    U32 remain=b->size-size;
    if (remain>=32) {
        U32 right=p+size;
        U32 after=right+remain;
        if (after==frontier) tail=right;
        else block(after)->previous=right;
        *block(right)=(Block){.size=remain,.previous=p};
        add_block(right);
        b->size=size;
    }
    b->size|=IN_USE;
}
U32 allocate(U32 bytes,bool clear) {
    U32 size=rounded(bytes),p=0;
    for (U32 i=size_class(size);i<32 && !p;++i) {
        p=heads[i];
        while (p && block(p)->size<size) p=block(p)->next;
    }
    if (p) {
        unlink_block(p);
        split(p,size);
    } else {
        if (size>capacity-frontier) fail(bytes,"Engine heap exhausted");
        p=frontier;
        frontier+=size;
#ifdef _WIN32
        commit_through(frontier);
#endif
        if (frontier>peak) peak=frontier;
        *block(p)=(Block){.size=size|IN_USE,.previous=tail};
        tail=p;
    }
    if (clear) memset(storage+p+HEADER,0,bytes);
    return actual(p+HEADER);
}
U32 block_size(U32 data) {
    Block *b=block(relative(data)-HEADER);
    if (!(b->size&IN_USE)) fail(data,"Unallocated heap pointer");
    return b->size-IN_USE-HEADER;
}
void release(U32 data) {
    if (!data) return;
    U32 p=relative(data)-HEADER;
    Block *b=block(p);
    if (!(b->size&IN_USE)) fail(data,"Duplicate release");
    b->size&=~IN_USE;
    U32 next=p+b->size;
    if (next<frontier && !(block(next)->size&IN_USE)) {
        unlink_block(next);
        b->size+=block(next)->size;
    }
    if (b->previous && !(block(b->previous)->size&IN_USE)) {
        p=b->previous;
        unlink_block(p);
        block(p)->size+=b->size;
        b=block(p);
    }
    if (p+b->size==frontier) {
        tail=b->previous;
        frontier=p;
    } else {
        block(p+b->size)->previous=p;
        add_block(p);
    }
}
U32 resize(U32 data,U32 bytes,bool clear) {
    if (!data) return allocate(bytes,clear);
    if (!bytes) { release(data); return 0; }
    U32 old=block_size(data);
    if (bytes<=old) return data;
    U32 out=allocate(bytes,clear);
    memcpy(storage+relative(out),storage+relative(data),old);
    release(data);
    return out;
}
#ifndef SIGLUS_X86_DEVICE
U32 length16(U32 p) {
    U32 n=0;
    while (W(p+2*n)) ++n;
    return n;
}
U32 string_data(U32 obj) {
    return D(obj+20)<8 ? obj : D(obj);
}
void assign_string(Abi *r,U32 obj,const char *value) {
    U32 string=u16(value);
    CALL(r,0x52e720,obj,string,length16(string));
    release(string);
}
U32 new_string(Abi *r,const char *value) {
    U32 obj=allocate(24,true);
    D(obj+20)=7;
    assign_string(r,obj,value);
    return obj;
}
#endif

void checkpoint_storage(Checkpoint *p) {
    U32 previous=peak;
    PRESERVE(p,heads);
    PRESERVE(p,frontier);
    PRESERVE(p,tail);
    PRESERVE(p,peak);
#ifdef _WIN32
    if (p->restoring) commit_through(peak);
#endif
    // Include both stacks, the original image and all heap bytes ever
    // exposed to the engine, including free blocks and allocator metadata.
    preserve(p,storage,peak);
    if (p->restoring && previous>peak) memset(storage+peak,0,previous-peak);
}
