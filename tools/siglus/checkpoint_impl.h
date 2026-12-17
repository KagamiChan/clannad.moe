#pragma once
#include "checkpoint.h"
#ifdef _WIN32
#include <bcrypt.h>
#endif

enum { SAVE_PAGE = 4096, SAVE_BLOCK = 8*1024*1024 };

// Checkpoints form a stack. A page can only be borrowed from an ancestor,
// which is always dropped later. Free all new pages together on pop.
typedef struct SavedBlock {
    struct SavedBlock *previous;
    unsigned char *data;
    size_t used;
    int mapped;
#ifdef _WIN32
    HANDLE file;
    unsigned char digest[32];
#endif
} SavedBlock;

#ifdef _WIN32
static unsigned char *mapped_block(SavedBlock *owner) {
    static unsigned serial;
    WCHAR file[MAX_PATH];
    DWORD n=GetEnvironmentVariableW(L"SIGLUS_CHECKPOINT_DIR",file,MAX_PATH);
    if (!n && GetLastError()==ERROR_ENVVAR_NOT_FOUND) return NULL;
    if (!n || n>=MAX_PATH || swprintf(file+n,MAX_PATH-n,L"\\siglus-%lu-%u.tmp",
                                       GetCurrentProcessId(),++serial)<0)
        protocol_error("Invalid checkpoint directory");
    // Keep the backing file open for as long as any descendant can borrow
    // this view. Allow normal writeback when the working set is trimmed.
    HANDLE fd=CreateFileW(file,GENERIC_READ|GENERIC_WRITE,0,NULL,CREATE_NEW,
                          FILE_ATTRIBUTE_NORMAL|FILE_FLAG_DELETE_ON_CLOSE,NULL);
    if (fd==INVALID_HANDLE_VALUE) protocol_error("Cannot create temporary checkpoint block");
    owner->file=fd;
    HANDLE map=CreateFileMappingW(fd,NULL,PAGE_READWRITE,0,SAVE_BLOCK,NULL);
    if (!map) protocol_error("Cannot back checkpoint block");
    unsigned char *block=(unsigned char *)MapViewOfFile(map,FILE_MAP_WRITE,0,0,SAVE_BLOCK);
    CloseHandle(map);
    if (!block) protocol_error("Cannot map checkpoint block");
    return block;
}

static void mapping_error(Checkpoint *point,Checkpoint *owner,SavedBlock *block,unsigned index) {
    static const unsigned char zero[SAVE_PAGE]={0};
    unsigned count=0,first=0,last=0;
    for (unsigned off=0;off<block->used;off+=SAVE_PAGE) {
        size_t n=block->used-off;
        if (!memcmp(block->data+off,zero,n<SAVE_PAGE?n:SAVE_PAGE)) {
            if (!count++) first=off;
            last=off;
        }
    }
    LARGE_INTEGER size;
    if (!GetFileSizeEx(block->file,&size)) size.QuadPart=-1;
    fprintf(stderr,"Checkpoint depth=%u owner=%u block=%u bytes=%zu file=%lld "
            "zeroPages=%u firstZeroOffset=%u lastZeroOffset=%u\n",
            point->depth,owner->depth,index,block->used,size.QuadPart,count,first,last);
    protocol_error("Mapped checkpoint bytes changed");
}

// Keep all metadata outside file-backed memory. A restore can borrow a
// page from any ancestor, so check the entire live chain before writing
// anything back to the engine.
static void check_mapping(Checkpoint *point,int restoring) {
    static BCRYPT_ALG_HANDLE algorithm;
    for (Checkpoint *owner=point;owner;owner=restoring?owner->parent:NULL) {
        unsigned index=0;
        for (SavedBlock *block=owner->blocks;block;block=block->previous,++index) {
            if (!block->mapped) continue;
            if (!algorithm && BCryptOpenAlgorithmProvider(&algorithm,BCRYPT_SHA256_ALGORITHM,NULL,0))
                protocol_error("Cannot open checkpoint hash provider");
            unsigned char digest[32];
            if (BCryptHash(algorithm,NULL,0,block->data,(ULONG)block->used,digest,sizeof digest))
                protocol_error("Cannot hash checkpoint block");
            if (!restoring) memcpy(block->digest,digest,sizeof digest);
            else if (memcmp(block->digest,digest,sizeof digest))
                mapping_error(point,owner,block,index);
        }
    }
}
#endif

static unsigned char *save_bytes(Checkpoint *point,const unsigned char *data,size_t length) {
    SavedBlock *block=point->blocks;
    if (!block || length>SAVE_BLOCK-block->used) {
        block=(SavedBlock *)calloc(1,sizeof(SavedBlock));
        if (!block) protocol_error("Checkpoint block allocation failed");
#ifdef _WIN32
        block->data=mapped_block(block);
        block->mapped=block->data!=NULL;
#endif
        if (!block->mapped) block->data=(unsigned char *)malloc(SAVE_BLOCK);
        if (!block->data) protocol_error("Checkpoint memory exhausted");
        block->previous=point->blocks;
        point->blocks=block;
    }
    unsigned char *result=block->data+block->used;
    memcpy(result,data,length);
    block->used+=length;
    return result;
}

static Checkpoint *latest_point;

#ifdef SIGLUS_PERSISTENT_SNAPSHOT
typedef struct {
    uint32_t h[8];
    uint64_t total;
    unsigned char buf[64];
    size_t used;
} SnapSha256;

static uint32_t snap_rotr(uint32_t x, unsigned n) { return (x >> n) | (x << (32 - n)); }

static void snap_sha256_init(SnapSha256 *s) {
    static const uint32_t iv[8] = {
        0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
        0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u
    };
    memcpy(s->h, iv, sizeof iv);
    s->total = 0;
    s->used = 0;
}

static void snap_sha256_block(SnapSha256 *s, const unsigned char b[64]) {
    static const uint32_t k[64] = {
        0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
        0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
        0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
        0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
        0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
        0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
        0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
        0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
    };
    uint32_t w[64];
    for (int i = 0; i < 16; ++i)
        w[i] = ((uint32_t)b[4*i]<<24)|((uint32_t)b[4*i+1]<<16)|((uint32_t)b[4*i+2]<<8)|b[4*i+3];
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = snap_rotr(w[i-15],7)^snap_rotr(w[i-15],18)^(w[i-15]>>3);
        uint32_t s1 = snap_rotr(w[i-2],17)^snap_rotr(w[i-2],19)^(w[i-2]>>10);
        w[i] = w[i-16]+s0+w[i-7]+s1;
    }
    uint32_t a=s->h[0],c=s->h[1],d=s->h[2],e=s->h[3],f=s->h[4],g=s->h[5],x=s->h[6],y=s->h[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = snap_rotr(f,6)^snap_rotr(f,11)^snap_rotr(f,25);
        uint32_t ch = (f & g) ^ ((~f) & x);
        uint32_t t1 = y + S1 + ch + k[i] + w[i];
        uint32_t S0 = snap_rotr(a,2)^snap_rotr(a,13)^snap_rotr(a,22);
        uint32_t maj = (a & c) ^ (a & d) ^ (c & d);
        uint32_t t2 = S0 + maj;
        y=x; x=g; g=f; f=e+t1; e=d; d=c; c=a; a=t1+t2;
    }
    s->h[0]+=a; s->h[1]+=c; s->h[2]+=d; s->h[3]+=e;
    s->h[4]+=f; s->h[5]+=g; s->h[6]+=x; s->h[7]+=y;
}

static void snap_sha256_update(SnapSha256 *s, const void *data, size_t n) {
    const unsigned char *p = (const unsigned char *)data;
    s->total += n;
    if (s->used) {
        size_t take = 64 - s->used;
        if (take > n) take = n;
        memcpy(s->buf + s->used, p, take);
        s->used += take; p += take; n -= take;
        if (s->used == 64) { snap_sha256_block(s, s->buf); s->used = 0; }
    }
    while (n >= 64) { snap_sha256_block(s, p); p += 64; n -= 64; }
    if (n) { memcpy(s->buf, p, n); s->used = n; }
}

static void snap_sha256_final(SnapSha256 *s, unsigned char out[32]) {
    uint64_t bits = s->total * 8;
    unsigned char pad = 0x80;
    snap_sha256_update(s, &pad, 1);
    unsigned char zero = 0;
    while (s->used != 56) snap_sha256_update(s, &zero, 1);
    unsigned char len[8];
    for (int i = 0; i < 8; ++i) len[i] = (unsigned char)(bits >> (56 - 8*i));
    snap_sha256_update(s, len, 8);
    for (int i = 0; i < 8; ++i) {
        out[4*i]   = (unsigned char)(s->h[i] >> 24);
        out[4*i+1] = (unsigned char)(s->h[i] >> 16);
        out[4*i+2] = (unsigned char)(s->h[i] >> 8);
        out[4*i+3] = (unsigned char)(s->h[i]);
    }
}

static void snap_write(Checkpoint *p, const void *data, size_t n) {
    if (n && fwrite(data, 1, n, (FILE *)p->file) != n)
        protocol_error("Cannot write persistent snapshot");
    if (n) snap_sha256_update((SnapSha256 *)p->hasher, data, n);
}

static void snap_read(Checkpoint *p, void *data, size_t n) {
    if (n && fread(data, 1, n, (FILE *)p->file) != n)
        protocol_error("Truncated persistent snapshot");
    if (n) snap_sha256_update((SnapSha256 *)p->hasher, data, n);
}

static void preserve_stream(Checkpoint *point, void *data, size_t bytes) {
    static const unsigned char zero[SAVE_PAGE] = {0};
    unsigned char *p = (unsigned char *)data;
    if (!point->restoring) {
        uint64_t sz = (uint64_t)bytes;
        snap_write(point, &sz, sizeof sz);
        uint32_t idx = 0;
        for (size_t off = 0; off < bytes; off += SAVE_PAGE, ++idx) {
            uint32_t len = (uint32_t)(bytes - off > SAVE_PAGE ? SAVE_PAGE : bytes - off);
            if (memcmp(p + off, zero, len)) {
                snap_write(point, &idx, sizeof idx);
                snap_write(point, &len, sizeof len);
                snap_write(point, p + off, len);
            }
        }
        uint32_t end = UINT32_MAX;
        snap_write(point, &end, sizeof end);
        return;
    }
    uint64_t saved = 0;
    snap_read(point, &saved, sizeof saved);
    if (saved != (uint64_t)bytes) protocol_error("Snapshot region size mismatch");
    if (bytes) memset(p, 0, bytes);
    for (;;) {
        uint32_t idx = 0, len = 0;
        snap_read(point, &idx, sizeof idx);
        if (idx == UINT32_MAX) break;
        snap_read(point, &len, sizeof len);
        size_t off = (size_t)idx * SAVE_PAGE;
        if (!len || len > SAVE_PAGE || off >= bytes || len > bytes - off)
            protocol_error("Corrupt snapshot page header");
        snap_read(point, p + off, len);
    }
}
#endif

static size_t page_count(size_t n) {
    return (n+SAVE_PAGE-1)/SAVE_PAGE;
}

void preserve(Checkpoint *point, void *data, size_t bytes) {
#ifdef SIGLUS_PERSISTENT_SNAPSHOT
    if (point->file) {
        preserve_stream(point, data, bytes);
        return;
    }
#endif
    static const unsigned char zero[SAVE_PAGE]={0};
    unsigned char *p=(unsigned char *)data;
    const size_t index=point->next++;
    if (point->restoring) {
        if (index>=point->count || point->regions[index].size!=bytes) {
            fprintf(stderr,"Checkpoint depth=%u region=%zu count=%zu saved=%zu requested=%zu\n",
                    point->depth,index,point->count,index<point->count?point->regions[index].size:0,bytes);
            protocol_error("Checkpoint region layout changed");
        }
        SavedRegion *region=point->regions+index;
        for (size_t i=0; bytes; ++i) {
            size_t length=bytes>SAVE_PAGE ? SAVE_PAGE : bytes;
            const unsigned char *src=region->pages[i]?region->pages[i]:zero;
            if (memcmp(p,src,length)) memcpy(p,src,length);
            p+=length;
            bytes-=length;
        }
        return;
    }
    if (index!=point->count) protocol_error("Checkpoint capture order");
    point->regions=(SavedRegion *)realloc(point->regions,++point->count*sizeof(SavedRegion));
    if (!point->regions) protocol_error("Checkpoint region allocation failed");
    SavedRegion *region=point->regions+index;
    region->size=bytes;
    region->pages=(unsigned char **)calloc(page_count(bytes),sizeof(*region->pages));
    if (bytes && !region->pages) protocol_error("Checkpoint page table allocation failed");
    const SavedRegion *base=point->parent && index<point->parent->count ? point->parent->regions+index : NULL;
    for (size_t i=0; bytes; ++i) {
        const size_t length=bytes>SAVE_PAGE ? SAVE_PAGE : bytes;
        const size_t end=i*SAVE_PAGE+length;
        unsigned char *prev=base && base->size>=end ? base->pages[i] : NULL;
        if (prev && !memcmp(p,prev,length)) {
            region->pages[i]=prev;
        } else if (memcmp(p,zero,length)) {
            region->pages[i]=save_bytes(point,p,length);
        }
        p+=length;
        bytes-=length;
    }
}

static void discard_checkpoint(void) {
    Checkpoint *point=latest_point;
    if (!point) protocol_error("No checkpoint to discard");
    latest_point=point->parent;
    for (size_t n=0;n<point->count;++n) free(point->regions[n].pages);
    while (point->blocks) {
        SavedBlock *block=point->blocks;
        point->blocks=block->previous;
#ifdef _WIN32
        if (block->mapped) {
            if (!UnmapViewOfFile(block->data)) protocol_error("Cannot unmap checkpoint block");
            if (!CloseHandle(block->file)) protocol_error("Cannot close checkpoint file");
        }
#endif
        if (!block->mapped) free(block->data);
        free(block);
    }
    free(point->regions);
    free(point);
}

static void checkpoint_host(Checkpoint *, void *);

static void snapshot_input(Session *s, void *context, const char *command) {
    if (!strcmp(command,"drop")) {
        discard_checkpoint();
    } else {
        if (!strcmp(command,"save")) {
            Checkpoint *p=(Checkpoint *)calloc(1,sizeof(Checkpoint));
            if (!p) protocol_error("Cannot save checkpoint");
            p->parent=latest_point;
            p->depth=latest_point?latest_point->depth+1:1;
            latest_point=p;
        } else {
            if (!latest_point) protocol_error("No checkpoint to restore");
            latest_point->restoring=1;
            latest_point->next=0;
        }
        Checkpoint *p=latest_point;
#ifdef _WIN32
        if (p->restoring) check_mapping(p,1);
#endif
        PRESERVE(p,*s);
        preserve(p,watch,watches*sizeof(Watch));
        PRESERVE(p,inspect_frame);
        PRESERVE(p,fetch_hash);
        PRESERVE(p,fetch_count);
        if (used_sites || ordinal || pending_jump.op) protocol_error("Incomplete coverage interval");
        checkpoint_host(p,context);
        if (p->next!=p->count) protocol_error("Incomplete checkpoint");
#ifdef _WIN32
        if (!p->restoring) check_mapping(p,0);
        // Ask Windows to trim only the immutable snapshot pages. On an
        // unlocked range the API evicts it and reports ERROR_NOT_LOCKED.
        for (Checkpoint *owner=p;owner;owner=owner->parent) {
            for (SavedBlock *block=owner->blocks;block;) {
                SavedBlock *previous=block->previous;
                if (block->mapped && !VirtualUnlock(block->data,block->used) && GetLastError()!=ERROR_NOT_LOCKED)
                    protocol_error("Cannot release cold checkpoint pages");
                block=previous;
            }
        }
#endif
    }
    printf("checkpoint %s depth=%u frame=%u\n",command,latest_point?latest_point->depth:0,s->step);
    fflush(stdout);
}

#ifdef SIGLUS_PERSISTENT_SNAPSHOT
static void save_state_file(const char *path, Session *s, void *context) {
    if (used_sites || ordinal || pending_jump.op) protocol_error("Incomplete coverage interval");
    FILE *f = fopen(path, "wb");
    if (!f) protocol_error("Cannot create persistent snapshot file");
    SnapSha256 hasher;
    snap_sha256_init(&hasher);
    Checkpoint p = {0};
    p.file = f;
    p.hasher = &hasher;
    const char magic[8] = {'S','L','S','N','A','P','0','1'};
    uint32_t meta[3] = {0x01020304u, SAVE_PAGE, (uint32_t)sizeof(Session)};
    snap_write(&p, magic, sizeof magic);
    snap_write(&p, meta, sizeof meta);
    PRESERVE(&p, *s);
    PRESERVE(&p, inspect_frame);
    PRESERVE(&p, fetch_hash);
    PRESERVE(&p, fetch_count);
    checkpoint_host(&p, context);
    uint64_t end = UINT64_MAX;
    snap_write(&p, &end, sizeof end);
    unsigned char digest[32];
    snap_sha256_final(&hasher, digest);
    if (fwrite(digest, 1, sizeof digest, f) != sizeof digest || fclose(f) != 0)
        protocol_error("Cannot finalize persistent snapshot file");
}

static void load_state_file(const char *path, Session *s, void *context) {
    FILE *f = fopen(path, "rb");
    if (!f) protocol_error("Cannot open persistent snapshot file");
    SnapSha256 hasher;
    snap_sha256_init(&hasher);
    Checkpoint p = {0};
    p.restoring = 1;
    p.file = f;
    p.hasher = &hasher;
    char magic[8];
    uint32_t meta[3];
    snap_read(&p, magic, sizeof magic);
    snap_read(&p, meta, sizeof meta);
    if (memcmp(magic, "SLSNAP01", 8) || meta[0] != 0x01020304u ||
        meta[1] != SAVE_PAGE || meta[2] != (uint32_t)sizeof(Session))
        protocol_error("Incompatible persistent snapshot header");
    PRESERVE(&p, *s);
    PRESERVE(&p, inspect_frame);
    PRESERVE(&p, fetch_hash);
    PRESERVE(&p, fetch_count);
    checkpoint_host(&p, context);
    uint64_t end = 0;
    snap_read(&p, &end, sizeof end);
    if (end != UINT64_MAX) protocol_error("Unexpected trailing snapshot region");
    unsigned char expected[32], actual[32];
    snap_sha256_final(&hasher, actual);
    if (fread(expected, 1, sizeof expected, f) != sizeof expected || fgetc(f) != EOF)
        protocol_error("Truncated or trailing bytes in persistent snapshot");
    fclose(f);
    if (memcmp(expected, actual, sizeof expected))
        protocol_error("Persistent snapshot integrity check failed");
}
#endif
