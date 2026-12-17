#pragma once
#include "abi.h"
#include "imports.h"
#include "../checkpoint.h"

#define ARG(n) D(r->esp.u+4u*(n))
#define OUT(value,n) do { r->eax.u=(U32)(value); r->esp.u+=4u*((n)+1); return; } while (0)
#define CALL(r,va,self,...) invoke(r,va,self,(const U32[]){0,__VA_ARGS__}, \
    sizeof((const U32[]){0,__VA_ARGS__})/4-1)

void bind_imports(void);
U32 invoke(Abi *r,U32 address,U32 self,const U32 *args,unsigned count);
void initialize_storage(void);
U32 allocate(U32 size,bool clear);
U32 resize(U32 data,U32 size,bool clear);
void release(U32 data);
U32 block_size(U32 data);
void text(U32 p,char *out,U32 size);
U32 u16(const char *in);
U32 length16(U32 p);
U32 string_data(U32 obj);
U32 new_string(Abi *r,const char *value);
void assign_string(Abi *r,U32 obj,const char *value);
U32 wide_chars(Abi *r,U32 *last);
U32 narrow_chars(Abi *r,U32 *last);
void device(Abi *r,U32 va);
bool resource(U32 name,char output[4096]);
void movie(Abi *r,U32 va);
void movie_ready(void);
void advance_to(U32 target);
extern U32 script,engine,config;
extern U32 tick_ms;
extern const char *directory;
int run_engine(Abi *r);

void checkpoint_audio(Checkpoint *p);
void checkpoint_device(Checkpoint *p);
void checkpoint_gdi(Checkpoint *p);
void checkpoint_movie(Checkpoint *p);
void checkpoint_storage(Checkpoint *p);
void checkpoint_video(Checkpoint *p);
