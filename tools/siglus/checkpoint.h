#pragma once
#include <stdint.h>
#include <stddef.h>

// Checkpoints never leave this process. Each host visits its own data in
// the same order on capture and restore. Only byte-identical pages at the
// same offset of a live parent can share storage. No histories are merged.
typedef struct {
    size_t size;
    unsigned char **pages;
} SavedRegion;
typedef struct Checkpoint {
    struct Checkpoint *parent;
    SavedRegion *regions;
    struct SavedBlock *blocks;
    size_t next, count;
    uint32_t depth;
    int restoring;
    void *file;
    void *hasher;
} Checkpoint;

#ifdef __cplusplus
extern "C" {
#endif
void preserve(Checkpoint *point, void *data, size_t bytes);
#ifdef __cplusplus
}
#endif
#define PRESERVE(point, field) preserve(point, &(field), sizeof(field))
