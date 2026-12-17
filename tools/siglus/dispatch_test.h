#pragma once
#include <stdint.h>
#include <stdio.h>
#include <string.h>

// Synthetic programs only. Both hosts execute them using the engine's
// single-line mode. The compiler and player never use these as scripts.
typedef struct {
    uint8_t code[64];
    uint32_t length, label;
    uint32_t line, pc, depth, top;
} Sample;

static void word(Sample *s, uint32_t value) {
    memcpy(s->code+s->length, &value, 4);
    s->length += 4;
}
static void integer(Sample *s, uint32_t value) {
    s->code[s->length++] = 2;
    word(s, 10);
    word(s, value);
}
static void expression(Sample *s, uint32_t x, uint32_t y, uint8_t op) {
    integer(s, x);
    integer(s, y);
    s->code[s->length++] = 0x22;
    word(s, 10);
    word(s, 10);
    s->code[s->length++] = op;
}
static void stop_line(Sample *s, uint32_t line) {
    s->code[s->length++] = 1;
    word(s, line);
}

typedef int (*Execute)(void *, Sample *);
static int dispatch_test(void *host, Execute execute) {
    static const uint32_t inputs[] = {8, 7, UINT32_MAX};
    for (unsigned i=0; i<3; ++i) {
        Sample s = {0};
        expression(&s, inputs[i], 7, 0x12); // signed >
        s.code[s.length++] = 0x12; // goto_false
        word(&s, 0);
        integer(&s, 41);
        stop_line(&s, 101);
        s.label = s.length;
        integer(&s, 73);
        stop_line(&s, 102);
        if (!execute(host, &s)) return 0;
        printf("input=%d line=%u pc=%u depth=%u top=%u\n",
               (int32_t)inputs[i], s.line, s.pc, s.depth, s.top);
        if (s.depth!=1 || s.top!=(i ? 73u : 41u) || s.line!=(i ? 102u : 101u) ||
            s.pc!=(i ? s.length : s.label)) return 0;
    }

    // The two integer jump tables in 0x6744e0 select 19 handlers. Include
    // the sign boundary, overflows and shift counts on both sides of 32.
    static const uint8_t operators[] = {
        1,2,3,4,5, 16,17,18,19,20,21, 32,33, 49,50,51,52,53,54
    };
    static const uint32_t values[] = {
        0, 1, 2, 7, 31, 32, 33, 0x7fffffff, 0x80000000, 0x80000001,
        0xffffffe1, 0xfffffffe, 0xffffffff
    };
    // Verify the dispatcher's 0x10, 0x11 and 0x12 paths with raw integers.
    // Duplicate and drop the condition before each conditional transfer.
    unsigned branches=0;
    for (unsigned op=0x10; op<=0x12; ++op) {
        for (unsigned a=0; a<sizeof values/sizeof *values; ++a) {
            if (op==0x10 && a) break;
            Sample s = {0};
            if (op!=0x10) {
                integer(&s,values[a]);
                s.code[s.length++]=4;
                word(&s,10);
                s.code[s.length++]=3;
                word(&s,10);
            }
            s.code[s.length++]=(uint8_t)op;
            word(&s,0);
            integer(&s,41);
            stop_line(&s,101);
            s.label=s.length;
            integer(&s,73);
            stop_line(&s,102);
            int jump=op==0x10 || (op==0x11 ? values[a]!=0 : values[a]==0);
            if (!execute(host,&s) || s.depth!=1 || s.top!=(jump ? 73u : 41u) ||
                s.line!=(jump ? 102u : 101u) || s.pc!=(jump ? s.length : s.label)) return 0;
            ++branches;
        }
    }
    printf("transfers=3 cases=%u\n",branches);

    // The three integer entries of 0x6744a0 are reached by 0x21. Exercise
    // each on a duplicated value and subtract it from the original.
    static const uint8_t unary[] = {1,2,48};
    uint64_t unary_digest = UINT64_C(14695981039346656037);
    unsigned unary_count = 0;
    for (unsigned i=0; i<sizeof unary; ++i) {
        for (unsigned a=0; a<sizeof values/sizeof *values; ++a) {
            Sample s = {0};
            integer(&s,values[a]);
            s.code[s.length++]=4;
            word(&s,10);
            s.code[s.length++]=0x21;
            word(&s,10);
            s.code[s.length++]=unary[i];
            s.code[s.length++]=0x22;
            word(&s,10);
            word(&s,10);
            s.code[s.length++]=2; // binary subtraction
            stop_line(&s,101);
            if (!execute(host,&s) || s.line!=101 || s.pc!=s.length || s.depth!=1) return 0;
            unary_digest=(unary_digest ^ s.top)*UINT64_C(1099511628211);
            ++unary_count;
        }
    }
    printf("unary=%u cases=%u digest=%016llx\n",(unsigned)sizeof unary,unary_count,
           (unsigned long long)unary_digest);

    uint64_t digest = UINT64_C(14695981039346656037);
    unsigned count = 0;
    for (unsigned i=0; i<sizeof operators; ++i) {
        for (unsigned a=0; a<sizeof values/sizeof *values; ++a) {
            for (unsigned b=0; b<sizeof values/sizeof *values; ++b) {
                uint32_t x=values[a], y=values[b];
                uint8_t op=operators[i];
                // These inputs enter the engine error UI or raise #DE. The
                // isolated one-line fixture has no exception or UI context.
                if ((op==4 || op==5) && (!y || (x==0x80000000 && y==UINT32_MAX))) continue;
                Sample s = {0};
                expression(&s, x, y, op);
                stop_line(&s, 101);
                if (!execute(host, &s) || s.line!=101 || s.pc!=s.length || s.depth!=1) {
                    fprintf(stderr, "Unexpected dispatch state for %u %u %u\n", x, op, y);
                    return 0;
                }
                if ((op==32 && s.top != (uint32_t)(x && y)) ||
                    (op==33 && s.top != (uint32_t)(x || y))) {
                    fprintf(stderr, "Unexpected logical value for %u %u %u: %u\n", x, op, y, s.top);
                    return 0;
                }
                digest = (digest ^ s.top) * UINT64_C(1099511628211);
                ++count;
            }
        }
    }
    printf("operators=%u cases=%u digest=%016llx\n", (unsigned)sizeof operators, count,
           (unsigned long long)digest);
    return 1;
}
