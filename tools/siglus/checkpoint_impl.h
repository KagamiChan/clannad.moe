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

static size_t page_count(size_t n) {
    return (n+SAVE_PAGE-1)/SAVE_PAGE;
}

void preserve(Checkpoint *point, void *data, size_t bytes) {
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
