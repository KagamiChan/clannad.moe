#pragma once

// Storage for the 32-bit data layout of this version of the executable.
// The generated program consists of native functions and direct branches.
// Native addresses of objects, strings, vtable slots and SEH records stay
// 32-bit offsets, even when compiling for a 64-bit host.
#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <math.h>

typedef uint8_t U8;
typedef uint16_t U16;
typedef uint32_t U32;
typedef uint64_t U64;
typedef int8_t I8;
typedef int16_t I16;
typedef int32_t I32;
typedef int64_t I64;
typedef union {
    U32 u;
    U16 w;
    struct { U8 lo, hi; };
} Register;

typedef union {
    U8 b[16];
    U16 w[8];
    U32 u[4];
    U64 q[2];
    float s[4];
    double d[2];
} Vector;

typedef struct {
    Register eax, ebx, ecx, edx, esi, edi, esp, ebp;
    U32 teb, extra_flags;
    bool cf, pf, af, zf, sf, of, df;
    Vector xmm[8];
    Vector mm[8];
    long double st[8];
    U16 sw, cw;
} Abi;

typedef void (*Native)(Abi *);
extern U8 *storage;
extern U32 capacity;
_Noreturn void fail(U32 at, const char *reason);
void indirect(Abi *r, U32 target);
void platform(Abi *r, U32 address);
void initialize_statics(Abi *r);

static inline void *address(U32 p, U32 n) {
    if (p < 0x1000 || n > capacity || p > capacity - n) fail(p, "Address outside the engine data region");
    return storage + p;
}

// Access unaligned fields without assuming pointer-size alignment on the host.
#define FIELD(name, type) \
    typedef struct __attribute__((packed,may_alias)) { type v; } Field##name
FIELD(B,U8);
FIELD(W,U16);
FIELD(D,U32);
FIELD(Q,U64);
FIELD(F,float);
FIELD(G,double);
FIELD(X,Vector);
#define MEM(t, p) (((Field##t *)address((U32)(p),sizeof(Field##t)))->v)
#define B(p) MEM(B,p)
#define W(p) MEM(W,p)
#define D(p) MEM(D,p)
#define Q(p) MEM(Q,p)
#define F(p) MEM(F,p)
#define G(p) MEM(G,p)
#define X(p) MEM(X,p)

static inline void push(Abi *r, U32 v) {
    r->esp.u -= 4;
    D(r->esp.u) = v;
}
static inline U32 pop(Abi *r) {
    U32 v = D(r->esp.u);
    r->esp.u += 4;
    return v;
}
static inline U32 mask(unsigned bits) { return UINT32_MAX >> (32-bits); }
static inline U32 sign(unsigned bits) { return 1u << (bits-1); }
static inline U32 flags(Abi *r, U32 x, unsigned bits) {
    x &= mask(bits);
    r->sf = (x & sign(bits)) != 0;
    r->zf = x == 0;
    r->pf = !__builtin_parity(x & 255);
    return x;
}
static inline U32 logic(Abi *r, U32 x, unsigned bits) {
    r->cf = r->of = false;
    return flags(r,x,bits);
}
static inline U32 arithmetic(Abi *r, U32 x, U32 y, unsigned bits, bool sub, bool carry, bool keep_cf) {
    U32 top = mask(bits);
    x &= top;
    y &= top;
    U64 b = (U64)y + carry;
    U32 result = (U32)(sub ? x - b : x + b);
    if (!keep_cf) r->cf = sub ? x < b : (U64)x + b > top;
    r->of = (((sub ? x ^ y : ~(x ^ y)) & (x ^ result)) & sign(bits)) != 0;
    r->af = ((x ^ y ^ result) & 16) != 0;
    return flags(r,result,bits);
}
static inline U32 shift(Abi *r, U32 value, U32 count, unsigned bits, bool left, bool arithmetic_shift) {
    count &= 31;
    if (!count) return value;
    U32 data = value & mask(bits);
    bool negative = (data & sign(bits)) != 0;
    if (arithmetic_shift && negative) data |= ~mask(bits);
    U32 result = left ? data << count : (arithmetic_shift ? (U32)((I32)data >> count) : data >> count);
    if (count <= bits)
        r->cf = ((data >> (left ? bits-count : count-1)) & 1) != 0;
    if (count == 1) r->of = left ? ((result & sign(bits)) != 0) ^ r->cf : !arithmetic_shift && negative;
    return flags(r,result,bits);
}
static inline U32 rotate(Abi *r, U32 x, U32 count, unsigned bits, bool left, bool through_carry) {
    count = (count & 31) % (bits+through_carry);
    if (!count) return x;
    for (U32 i=0; i<count; i++) {
        bool end = (x & (left ? sign(bits) : 1)) != 0;
        bool start = through_carry ? r->cf : end;
        x = left ? ((x << 1) | start) & mask(bits) : (x >> 1) | (start ? sign(bits) : 0);
        r->cf = end;
    }
    if (count == 1)
        r->of = ((x & sign(bits)) != 0) ^ (left ? r->cf : ((x & (sign(bits)>>1)) != 0));
    return x;
}
static inline U32 double_shift(Abi *r, U32 x, U32 y, U32 count, bool left) {
    count &= 31;
    if (!count) return x;
    U32 value = left ? (x << count) | (y >> (32-count)) : (x >> count) | (y << (32-count));
    r->cf = (x >> (left ? 32-count : count-1)) & 1;
    if (count == 1) r->of = (I32)(x ^ value) < 0;
    return flags(r,value,32);
}
static inline U32 product(Abi *r, I64 x, unsigned bits) {
    r->cf = r->of = x < -(I64)sign(bits) || x >= (I64)sign(bits);
    return (U32)x & mask(bits);
}
static inline U32 status_word(Abi *r) {
    return 2u | r->extra_flags | r->cf | (r->pf << 2) | (r->af << 4) | (r->zf << 6) |
           (r->sf << 7) | (r->df << 10) | (r->of << 11);
}
static inline void set_status(Abi *r, U32 s) {
    r->extra_flags = s & 0x200000;
    r->cf = s & 1; r->pf = s & 4; r->af = s & 16; r->zf = s & 64;
    r->sf = s & 128; r->df = s & 1024; r->of = s & 2048;
}
static inline void fp_push(Abi *r, long double value) {
    memmove(r->st+1,r->st,7*sizeof(*r->st));
    r->st[0] = value;
    r->sw = (r->sw & ~0x3800) | ((r->sw-0x800) & 0x3800);
}
static inline void fp_pop(Abi *r) {
    memmove(r->st,r->st+1,7*sizeof(*r->st));
    r->sw = (r->sw & ~0x3800) | ((r->sw+0x800) & 0x3800);
}
static inline void fp_compare(Abi *r, long double x, long double y) {
    U16 c = isnan(x) || isnan(y) ? 0x4500 : x < y ? 0x0100 : x == y ? 0x4000 : 0;
    r->sw = (r->sw & ~0x4700) | c;
}
static inline void fp_examine(Abi *r) {
    long double x=r->st[0];
    U16 c;
    switch (fpclassify(x)) {
        case FP_NAN: c=0x0100; break;
        case FP_INFINITE: c=0x0500; break;
        case FP_ZERO: c=0x4000; break;
        case FP_SUBNORMAL: c=0x4400; break;
        default: c=0x0400; break;
    }
    r->sw=(r->sw&~0x4700) | c | (signbit(x)?0x0200:0);
}
// Guest memory uses an explicit integer bit and a 15-bit exponent,
// including on targets where long double is not the x87 storage format.
static inline long double fp_load80(U32 p) {
#if __LDBL_MANT_DIG__ == 64 && __LDBL_MAX_EXP__ == 16384
    long double x=0;
    memcpy(&x,address(p,10),10);
    return x;
#else
    U64 significand=Q(p);
    U16 word=W(p+8), exponent=word&0x7fff;
    long double x=exponent==0x7fff ? (significand==UINT64_C(0x8000000000000000)?INFINITY:NAN)
        : ldexpl((long double)significand,(exponent?exponent:1)-16383-63);
    return (word&0x8000)?-x:x;
#endif
}
static inline void fp_store80(U32 p,long double x) {
#if __LDBL_MANT_DIG__ == 64 && __LDBL_MAX_EXP__ == 16384
    memcpy(address(p,10),&x,10);
#else
    U16 exponent=0;
    U64 significand=0;
    if (!isfinite(x)) {
        exponent=0x7fff;
        significand=isnan(x)?UINT64_C(0xc000000000000000):UINT64_C(0x8000000000000000);
    } else if (x!=0) {
        int e;
        long double f=frexpl(fabsl(x),&e);
        exponent=e+16382>0?e+16382:0;
        long double rounded=nearbyintl(ldexpl(f,exponent?64:e+16445));
        if (rounded==0x1p64L) {
            ++exponent;
            significand=UINT64_C(0x8000000000000000);
        } else significand=(U64)rounded;
    }
    Q(p)=significand;
    W(p+8)=exponent | (signbit(x)?0x8000:0);
#endif
}
static inline void vector_compare(Abi *r, double x, double y) {
    r->of = r->sf = r->af = false;
    r->pf = isnan(x) || isnan(y);
    r->zf = r->pf || x == y;
    r->cf = r->pf || x < y;
}
static inline I32 bound(I32 x, I32 floor, I32 ceiling) {
    return x < floor ? floor : x > ceiling ? ceiling : x;
}
static inline I32 truncate_i32(double x) {
    return !(x >= -2147483648. && x < 2147483648.) ? INT32_MIN : (I32)x;
}
static inline long double fp_round(Abi *r, long double x) {
    switch ((r->cw >> 10) & 3) {
        case 1: return floorl(x);
        case 2: return ceill(x);
        case 3: return truncl(x);
        default: return nearbyintl(x);
    }
}
static inline I64 fp_integer(Abi *r, unsigned bits) {
    long double rounded = fp_round(r,r->st[0]);
    long double limit = (long double)(UINT64_C(1) << (bits-1));
    if (!(rounded >= -limit && rounded < limit)) {
        r->sw |= 1;
        if (!(r->cw & 1)) fail(0,"Unmasked x87 invalid operation");
        return (I64)(-limit); // x87 integer indefinite for a masked invalid conversion.
    }
    if (rounded != r->st[0]) r->sw |= 0x20;
    return (I64)rounded;
}
float reciprocal(float x, bool square_root);
static inline long double fp_result(Abi *r, long double x) {
    switch ((r->cw >> 8) & 3) {
        case 0: return (float)x;
        case 2: return (double)x;
        default: return x;
    }
}
void cpu_info(Abi *r);
