// Exercise the Windows mapping store with synthetic pages only.
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { unsigned step; } Session;
typedef unsigned Watch;
static Watch watch[1];
static unsigned watches=1,inspect_frame,fetch_hash,fetch_count,used_sites,ordinal;
static struct { unsigned op; } pending_jump;
static unsigned char bytes[8193];
static int expect_corruption;

static void protocol_error(const char *reason) {
    if (expect_corruption && !strcmp(reason,"Mapped checkpoint bytes changed") && bytes[0]==99) {
        puts("Corrupt ancestor rejected before restoring engine data");
        exit(0);
    }
    fprintf(stderr,"Unexpected failure: %s\n",reason);
    exit(1);
}

#include "../../checkpoint_impl.h"

static void checkpoint_host(Checkpoint *p,void *context) {
    PRESERVE(p,bytes);
}

int main(void) {
    Session session={0};
    bytes[0]=1;
    bytes[8192]=2;
    snapshot_input(&session,NULL,"save");
    bytes[8192]=3;
    snapshot_input(&session,NULL,"save");
    bytes[0]=99;
    bytes[8192]=4;
    snapshot_input(&session,NULL,"restore");
    SavedRegion *child=latest_point->regions+latest_point->count-1;
    SavedRegion *parent=latest_point->parent->regions+latest_point->count-1;
    if (bytes[0]!=1 || bytes[8192]!=3 || child->pages[0]!=parent->pages[0] ||
        child->pages[1] || child->pages[2]==parent->pages[2] || !latest_point->blocks->mapped)
        return 2;
    HANDLE backing=latest_point->blocks->file;
    LARGE_INTEGER size;
    if (!GetFileSizeEx(backing,&size) || size.QuadPart!=SAVE_BLOCK) return 4;
    snapshot_input(&session,NULL,"drop");
    DWORD flags;
    if (GetHandleInformation(backing,&flags) || GetLastError()!=ERROR_INVALID_HANDLE) return 5;
    if (!GetFileSizeEx(latest_point->blocks->file,&size) || size.QuadPart!=SAVE_BLOCK) return 6;
    snapshot_input(&session,NULL,"save");
    bytes[0]=99;
    parent->pages[0][0]^=1;
    expect_corruption=1;
    snapshot_input(&session,NULL,"restore");
    return 3;
}
