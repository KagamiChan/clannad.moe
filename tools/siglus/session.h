#pragma once
// Observe the same live objects in the loaded PE and the compiled program.
// Each host supplies its own read32/read16/read8, global32 and option_text.
// No interpreter state is written here. Input goes through the frame's
// keyboard and mouse events after the player has selected a live rectangle.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { FRAME_LIMIT = 1000000, STALL_LIMIT = 36000 };
typedef struct {
    uint32_t last, repeat, click, x, y, now;
    uint64_t clock_units;
    uint32_t step, first, count;
    int trace, prompt, title, panel, checkpoints, dialog;
    uint32_t cancel_step, return_phase;
} Session;

static void protocol_error(const char *reason) {
    fprintf(stderr, "Session failed: %s\n", reason);
    exit(3);
}

// Fingerprint values, never pointers, padding, capacity or text buffers
// beyond their actual size. These are differential checks, not save data.
static uint64_t mix_word(uint64_t h, uint32_t word) {
    return (h ^ word) * UINT64_C(1099511628211);
}
static uint64_t hash_string(uint64_t h, uint32_t obj) {
    uint32_t size = read32(obj+16), cap = read32(obj+20);
    if (size > cap) protocol_error("Invalid live string length");
    uint32_t data = cap < 8 ? obj : read32(obj);
    h = mix_word(h, size);
    for (uint32_t j=0; j<size; ++j) h = mix_word(h, read16(data+2*j));
    return h;
}
static uint64_t hash_values(uint64_t h, uint32_t data, uint32_t size, int strings) {
    h = mix_word(h, size);
    if (strings) {
        for (uint32_t j=0; j<size; ++j) h = hash_string(h, data+24*j);
    } else {
        for (uint32_t j=0; j<size; ++j) h = mix_word(h, read32(data+4*j));
    }
    return h;
}
static uint64_t hash_operands(uint64_t seed, uint32_t ops) {
    if (read32(ops+4) > read32(ops+8)) protocol_error("Invalid operand depth");
    uint64_t operands = hash_values(seed, read32(ops), read32(ops+4), 0);
    uint32_t str = read32(ops+12), bytes = read32(ops+16)-str;
    if (bytes%24) protocol_error("Invalid string operand stack");
    return hash_values(operands, str, bytes/24, 1);
}

// Both hosts observe the input to the fetch at 0x673c90, before it
// increments the script PC. No address from one host is used in the other.
static uint32_t inspect_scene=UINT32_MAX, inspect_begin, inspect_end, inspect_frame;
static int trace_fetches, inspect_banks;
static const char ids[] = "ABCDEFXGZSMHIJgl";
static uint32_t fetch_count;
static uint64_t fetch_hash=UINT64_C(14695981039346656037);
#include "census.h"
#include "bank_trace.h"

static int configure_inspection(const char *scope, int all_fetches) {
    trace_fetches=all_fetches;
    start_census();
    if (!scope || !*scope) return trace_fetches;
    if (!strcmp(scope,"banks")) {
        if (!trace_fetches) protocol_error("Bank inspection needs dispatch tracing");
        inspect_banks=1;
        return 1;
    }
    uint32_t header=read32(global32(0xbac45c)+0x10);
#ifdef _MSC_VER
    int fields=sscanf_s(scope,"%u:%u-%u",&inspect_scene,&inspect_begin,&inspect_end);
#else
    int fields=sscanf(scope,"%u:%u-%u",&inspect_scene,&inspect_begin,&inspect_end);
#endif
    if (fields!=3 ||
        inspect_begin>inspect_end || inspect_scene>=read32(header+80))
        protocol_error("Bad instruction observation range");
    return 1;
}

static void report_instruction(uint32_t active) {
    uint32_t scene=read32(active+0x64);
    if (!trace_fetches && scene!=inspect_scene) return;
    uint32_t ip=read32(active+0x60);
    uint32_t op=read8(ip), line=op==1?read32(ip+1):read32(active+0x68);
    uint32_t operands=global32(0xbac49c), n=read32(operands+4);
    uint32_t entry=read32(active+0x54)+0x54*scene;
    uint32_t calls=read32(global32(0xbac460)+0xb8), pc=ip-read32(entry+8);
    if (census) visit_instruction(scene,line,pc,op,entry,ip,operands,n);
    if (inspect_banks) inspect_access(scene,line,pc,op,ip,operands,n);
    if (trace_fetches) {
        // Include every operand between successive state transitions. Two
        // divergent paths may have the same PC and empty stacks by vblank.
        ++fetch_count;
        uint64_t h=mix_word(fetch_hash,scene);
        h=mix_word(h,line);
        h=mix_word(h,pc);
        h=mix_word(h,op);
        h=mix_word(h,calls);
        fetch_hash=hash_operands(h,operands);
    }
    if (scene!=inspect_scene || line<inspect_begin || line>inspect_end) return;
    printf("instruction frame=%u scene=%u line=%u pc=%u opcode=%u calls=%u depth=%u",
           inspect_frame,scene,line,pc,op,calls,n);
    if (n) printf(" top=%d",(int32_t)read32(read32(operands)+4*(n-1)));
    if (n>1) printf(" second=%d",(int32_t)read32(read32(operands)+4*(n-2)));
    // Immediates are read at 0x673ca1, 0x673e16 and 0x674103. The next
    // fetch determines whether control went to the label from 0x698200.
    if (op==2 && read32(ip+1)==10) printf(" integer=%d",(int32_t)read32(ip+5));
    if (op==0x21) printf(" operandType=%u operator=%u",read32(ip+1),read8(ip+5));
    if (op==0x22)
        printf(" leftType=%u rightType=%u operator=%u",read32(ip+1),read32(ip+5),read8(ip+9));
    if (op>=0x10 && op<=0x12) {
        uint32_t label=read32(ip+1);
        printf(" label=%u",label);
        if (label<read32(read32(entry+4)+32)) printf(" target=%u",read32(read32(entry+12)+4*label));
    }
    putchar('\n');
}

// The OMV path is independent of the opening film's WMP controller.
// Compare frame selection and decoded texture bytes without exporting them.
static uint32_t omv_size(uint32_t decoder) {
    uint32_t w=read32(decoder+0xc8), h=read32(decoder+0xcc);
    if (w!=640 || h!=480 || read32(decoder+0x11c)!=7200)
        protocol_error("Unexpected SZZC dimensions or frame count");
    return w*h;
}
static uint32_t omv_time(uint32_t decoder, uint32_t frame) {
    return read32(read32(decoder+0x134)+32*frame+28);
}
static void report_omv(uint32_t decoder, uint32_t pixels, uint32_t frame) {
    if (read32(decoder+0x124)!=frame) protocol_error("OMV frame did not advance");
    uint64_t digest=hash_values(UINT64_C(14695981039346656037),pixels,omv_size(decoder),0);
    printf("movie-omv frame=%u frames=%u duration=%u digest=%016llx\n",frame,
           read32(decoder+0x11c),read32(decoder+0xdc),(unsigned long long)digest);
}

static uint64_t hash_locals(uint64_t h, uint32_t frame) {
    // 0x5b5590 constructs the per-call L and K banks. 0x5b5810 clears
    // them on frame reuse. Only the active portion of each vector is live.
    for (uint32_t i=0; i<2; ++i) {
        uint32_t bank = frame+0x158+i*0xb8;
        uint32_t data = read32(bank+0xa4), bytes = read32(bank+0xa8)-data;
        uint32_t unit = i ? 24u : 4u;
        if (bytes%unit || bytes/unit>read32(bank+0xb0)) protocol_error("Invalid local bank");
        h = hash_values(h, data, bytes/unit, (int)i);
    }
    // 0x675700 checks the argument count and 0x5b7600 constructs
    // 0x16c-byte typed arguments. Never include host addresses in the hash.
    uint32_t first = read32(frame+0x144), bytes = read32(frame+0x148)-first;
    if (bytes%0x16c) protocol_error("Invalid call argument array");
    h = mix_word(h, read32(frame+0x2d4));
    h = mix_word(h, bytes/0x16c);
    for (uint32_t i=0; i<bytes; i+=0x16c) {
        uint32_t row = first+i, type = read32(row+4);
        h = mix_word(h, type);
        if (type==10) h = mix_word(h, read32(row+8));
        h = hash_string(h, row+12);
    }
    return h;
}

static uint64_t hash_audio(uint64_t h) {
    // The mixer at 0x6dfb80 polls a set of streams. Compare the refill
    // half, play counters and timing fields read by 0x6de9d0 and 0x6df510.
    uint32_t first = global32(0x4ebe300), bytes = global32(0x4ebe304)-first;
    if (bytes%4) protocol_error("Invalid audio stream vector");
    h = mix_word(h, bytes/4);
    for (uint32_t i=0; i<bytes; i+=4) {
        uint32_t stream = read32(first+i);
        h = mix_word(h, read32(stream+4)!=0);
        if (read32(stream+4)) {
            h = mix_word(h, read32(stream+8));
            for (uint32_t off=0x14; off<=0x20; off+=4)
                h = mix_word(h, read32(stream+off));
            if (read16(stream+0x4c)) {
                h = mix_word(h, read16(stream+0x4c));
                for (uint32_t off=0x50; off<=0x5c; off+=4)
                    h = mix_word(h, read32(stream+off));
            }
        }
    }
    return h;
}

typedef struct {
    uint32_t bank, index, value;
} Watch;
static Watch *watch;
static size_t watches;

static void configure_watch(const char *input) {
    if (!input || !*input) return;
    size_t count=1;
    for (const char *s=input; *s; ++s) count+=(*s==',');
    watch=(Watch *)calloc(count,sizeof(Watch));
    if (!watch) protocol_error("Cannot allocate observations");
    for (;;) {
        const char *bank=strchr(ids,input[0]);
        if (!*input || !bank || strchr("SMgl",*input) || input[1]!=':')
            protocol_error("Expected a numeric bank and an index");
        char *end;
        unsigned long idx=strtoul(input+2,&end,10);
        if (end==input+2 || (*end && *end!=',') || idx>=UINT32_MAX)
            protocol_error("Bad variable index");
        watch[watches].bank=(uint32_t)(bank-ids);
        watch[watches++].index=(uint32_t)idx;
        if (!*end) return;
        input=end+1;
    }
}

static void observe_variables_at(uint32_t step,uint32_t scene,uint32_t line,uint32_t pc,int force) {
    for (size_t i=0;i<watches;++i) {
        Watch *w=watch+i;
        uint32_t bank=global32(0xbac418)+0xb8*w->bank;
        uint32_t first=read32(bank+0xa4);
        if (w->index>=read32(bank+0xb0) || w->index>=(read32(bank+0xa8)-first)/4)
            protocol_error("Variable index outside the active bank");
        uint32_t value=read32(first+4*w->index);
        if (force || w->value!=value) {
            printf("variable frame=%u scene=%u line=%u pc=%u bank=%c index=%u value=%d\n",
                   step,scene,line,pc,ids[w->bank],w->index,(int32_t)value);
            w->value=value;
        }
    }
}
static void observe_variables(uint32_t step,uint32_t scene,uint32_t line,uint32_t pc) {
    observe_variables_at(step,scene,line,pc,!step);
}

static void trace_state(void) {
    const uint64_t seed = UINT64_C(14695981039346656037);
    uint32_t vars = global32(0xbac418), ops = global32(0xbac49c);
    uint32_t calls = global32(0xbac460);
    uint32_t count = read32(calls+0xb8), start = read32(calls+0xa4);
    if (count > (read32(calls+0xa8)-start)/0x30c) protocol_error("Invalid call depth");
    uint64_t frames = mix_word(seed, count), locals = mix_word(seed, count);
    for (uint32_t i=0; i<count; ++i) {
        // 0x65a2f0 stores return scene, line and relative PC. 0x65d530
        // records the source, destination and label in the new frame.
        uint32_t obj = start+0x30c*i;
        uint32_t kind = read32(obj+0x2c8);
        locals = hash_locals(locals, obj);
        frames = mix_word(frames, kind);
        frames = mix_word(frames, read16(obj+0x2cc));
        frames = mix_word(frames, read32(obj+0x2d0));
        // The top frame has no pending return. The root (kind zero)
        // has no incoming call. Neither field is initialized by 0x5b5810.
        if (i+1<count) {
            frames = hash_string(frames, obj+0x2e0);
            frames = mix_word(frames, read32(obj+0x2f8));
            frames = mix_word(frames, read32(obj+0x2fc));
        }
        if (kind) {
            for (uint32_t k=0x300; k<0x30c; k+=4) frames = mix_word(frames, read32(obj+k));
        }
    }
    uint64_t operands=hash_operands(seed,ops);
    if (trace_fetches) {
        printf(" fetches=%u dispatch=%016llx",fetch_count,(unsigned long long)fetch_hash);
        fetch_hash=seed;
        fetch_count=0;
    }
    printf(" stack=%016llx operands=%016llx", (unsigned long long)frames, (unsigned long long)operands);
    printf(" locals=%016llx audio=%016llx", (unsigned long long)locals, (unsigned long long)hash_audio(seed));
    // 0x5bcd90 / 0x5bd000 construct A..F, X, G, Z, S, M, H..J and
    // the two name banks. 0x5c3640 uses int32 and 0x5c36c0 uses wstring.
    for (uint32_t i=0; i<sizeof(ids)-1; ++i) {
        uint32_t bank = vars+0xb8*i;
        uint32_t data = read32(bank+0xa4), n = read32(bank+0xb0);
        int strings = i==9 || i==10 || i>=14;
        if (read32(bank+0xa8)-data != n*(strings ? 24u : 4u))
            protocol_error("Invalid variable bank layout");
        uint64_t h = hash_values(seed, data, n, strings);
        printf(" %c=%016llx", ids[i], (unsigned long long)h);
    }
}

// The message collector at 0x5d2a40 appends to the live history ring.
// The engine clears the ring before the title becomes actionable. Keep a
// host-only copy of the last nonempty ring for requested title inspections.
typedef struct {
    uint32_t scene, line, initial;
    char speaker[512], text[8192];
} Message;
static Message *history_rows;
static int track_history;
static uint32_t history_count, history_head, history_cap;

static void flatten(char *text) {
    char *out=text;
    while (*text) {
        size_t n=strspn(text,"\r\n\t");
        if (n) { *out++=' '; text+=n; }
        else *out++=*text++;
    }
    *out=0;
}

static void history_string(uint32_t obj, char *out, uint32_t size) {
    uint32_t length=read32(obj+16);
    if (length>read32(obj+20) || length>(size-1)/3) protocol_error("Invalid history string");
    option_text(obj,out,size);
    flatten(out);
}

static void capture_history(int refresh) {
    uint32_t hist=global32(0xbac484), count=read32(hist+0x118);
    if (!count) return;
    uint32_t first=read32(hist+0x10c), end=read32(hist+0x110);
    uint32_t cap=read32(hist+0x108), head=read32(hist+0x11c);
    if (!cap || end<first || (end-first)%0x2e60 || cap>(end-first)/0x2e60 || count>cap || head>=cap)
        protocol_error("Invalid message ring");
    if (history_cap!=cap) {
        free(history_rows);
        history_rows=(Message*)calloc(cap,sizeof(Message));
        if (!history_rows) protocol_error("Cannot allocate history");
        history_cap=cap;
        refresh=1;
    }
    // Re-read the previous tail too, since a message may span frames.
    uint32_t added=(head+count+2*cap-history_head-history_count)%cap;
    uint32_t start=refresh || !history_count || added>=count ? 0 : count-added-1;
    for (uint32_t k=start;k<count;k++) {
        uint32_t slot=(head+k)%cap, row=first+slot*0x2e60;
        Message *m=history_rows+slot;
        m->scene=read32(row+0x2e48);
        m->line=read32(row+0x2e4c);
        history_string(row+4,m->text,sizeof m->text);
        m->initial=m->text[0] ? read16(read32(row+24)<8 ? row+4 : read32(row+4)) : 0;
        history_string(row+(read32(row+0x44)?0x34:0x1c),m->speaker,sizeof m->speaker);
    }
    history_count=count;
    history_head=head;
}

static Message *message_at(uint32_t k) {
    return history_rows+(history_head+k)%history_cap;
}

// fn_5b8c60 resolves string offsets relative to +0xc4. The bilingual
// text tables have columns 50 (name), 0 (JA), 2 (ZH), 500 (serial).
// The log joins successive script messages with U+0007. Require an
// exact match for every segment before returning the number of rows.
static uint32_t matching_rows(uint32_t pool, uint32_t cells, uint32_t left, const Message *m) {
    uint32_t zh=pool+read32(cells+8);
    if (!m->initial || read16(zh)!=m->initial) return 0;
    const char *part=m->text;
    for (uint32_t n=1;n<=left;n++,cells+=16) {
        char value[8192];
        db_text(pool+read32(cells+8),value,sizeof value);
        flatten(value);
        size_t size=strlen(value);
        if (!size || strncmp(value,part,size)) return 0;
        part+=size;
        if (!*part) return n;
        if (*part++!='\a') return 0;
    }
    return 0;
}

static void japanese(uint32_t serial, uint32_t k, uint32_t anchor, char *result, char *original) {
    uint32_t mgr=global32(0xbac478), first=read32(mgr+0xa4), end=read32(mgr+0xa8);
    if (end<first || (end-first)%200) protocol_error("Invalid database vector");
    int best=-1;
    result[0]=0;
    for (uint32_t db=first;db<end;db+=200) {
        uint32_t cols=read32(db+0xbc), rows=read32(db+0xb0), pool=read32(db+0xc4);
        if (!read32(db+0xc0) || read32(db+0xb4)!=4 || read32(db+0xa0)!=1 ||
            read32(cols)!=50 || read32(cols+8)!=0 || read32(cols+16)!=2 || read32(cols+24)!=500 ||
            read32(cols+12)!=0x53 || read32(cols+20)!=0x53 || read32(cols+28)!=0x56)
            continue;
        uint32_t cells=read32(db+0xc0);
        for (uint32_t i=0;i<rows;i++,cells+=16) {
            int score=0;
            uint32_t span=1;
            if (serial) {
                if (read32(cells+12)!=serial) continue;
                db_text(pool+read32(cells+8),original,8192);
                flatten(original);
            } else {
                span=matching_rows(pool,cells,rows-i,message_at(k));
                if (!span) continue;
                // Repeated ZH lines can have different originals. Only
                // disambiguate with matching adjacent dialogue.
                if (k && i && matching_rows(pool,cells-16,1,message_at(k-1))) score++;
                uint32_t next=cells+16*span, left=rows-i-span;
                if (k+1<history_count && left && matching_rows(pool,next,left,message_at(k+1))) score++;
                // A blank separator can precede the first choice row.
                if (anchor && k+1==history_count && left) {
                    if (left>1 && !read16(pool+read32(next+8))) next+=16;
                    if (read32(next+12)==anchor) score+=3;
                }
            }
            if (score<best) continue;
            char value[8192];
            uint32_t used=0;
            for (uint32_t j=0;j<span;j++) {
                if (used>=sizeof value-1) protocol_error("Japanese message too long");
                if (j) value[used++]=' ';
                db_text(pool+read32(cells+16*j+4),value+used,(uint32_t)sizeof value-used);
                if (!value[used]) { value[0]=0; break; }
                used+=(uint32_t)strlen(value+used);
            }
            flatten(value);
            if (score>best) {
                memcpy(result,value,strlen(value)+1);
                best=score;
            } else if (strcmp(result,value)) result[0]=0;
            if (serial) return;
        }
    }
    if (serial) protocol_error("Missing bilingual choice");
}

static void report_history(uint32_t take, int ja, uint32_t anchor, int title) {
    if (!title) {
        history_count=0;
        capture_history(1);
    }
    for (uint32_t k=history_count>take?history_count-take:0;k<history_count;k++) {
        Message *m=message_at(k);
        if (!m->text[0]) continue;
        char value[8192]={0};
        if (ja) japanese(0,k,anchor,value,NULL);
        printf("history %u %u %s\t%s\t%s\n",m->scene,m->line,m->speaker,m->text,value);
    }
    puts("history-end");
    fflush(stdout);
}

// The working string has already been cleared at a menu. Read only
// the final displayed line from the last message, as in older witnesses.
static void prompt_line(void) {
    uint32_t hist=global32(0xbac484), ev=global32(0xbac458);
    uint32_t idx=read32(hist+0x120), first=read32(hist+0x10c);
    uint32_t bytes=read32(hist+0x110)-first;
    if (bytes%0x2e60) protocol_error("Invalid message history");
    if (idx>=bytes/0x2e60) return;
    uint32_t row=first+idx*0x2e60;
    uint32_t length=read32(row+4+16);
    if (!length || length>read32(row+4+20)) return;
    char line[8192];
    if (length>(sizeof line-1)/3) protocol_error("Message too long");
    option_text(row+4,line,sizeof line);
    size_t end=strlen(line);
    while (end && (line[end-1]=='\r' || line[end-1]=='\n')) line[--end]=0;
    size_t start=end;
    while (start && line[start-1]!='\r' && line[start-1]!='\n') --start;
    if (start<end)
        printf("prompt scene=%u line=%u messageScene=%u serial=%u %s\n",
               read32(row+0x2e48),read32(row+0x2e4c),read32(ev+0x340),read32(ev+0x344),line+start);
}

#include "checkpoint_impl.h"

// State 14 owns rows in the text window. State 15 is a different
// controller. At 0x673510 the original wait polls the second layer
// (stride 0x8ec) and 0x608dba registers that layer's selection panel.
// 0x5af700 registers a button at row+0x2c0 only for enabled panel rows.
typedef struct {
    uint32_t stride, enabled, label, box;
} ChoiceLayout;
static const ChoiceLayout layouts[]={{0x8c,0,12,0x40}, {0x580,0x2a8,0x290,0x2c4}};

static int registered_button(uint32_t button) {
    uint32_t buttons=global32(0xbac4e8);
    for (uint32_t i=read32(buttons+44); i<read32(buttons+48); i+=4)
        if (read32(i)==button) return 1;
    return 0;
}

static uint32_t panel_rows(void) {
    return read32(global32(0xbac408)+0xa4)+0x8ec+0x4cc+0xa4;
}

// A script can accept a panel answer and re-enter the very same wait
// during one update. Its old control IDs go to -1 before registration
// starts again. Poll the live vector, since the old storage may be gone.
static int panel_unregistered(void) {
    uint32_t rows=panel_rows(), first=read32(rows), bytes=read32(rows+4)-first;
    const ChoiceLayout *layout=layouts+1;
    if (bytes%layout->stride) protocol_error("Invalid panel row vector");
    for (uint32_t offset=0; offset<bytes; offset+=layout->stride) {
        uint32_t button=first+offset+layout->box-4;
        if (read32(button)!=UINT32_MAX && registered_button(button)) return 0;
    }
    return 1;
}

static uint32_t get_choice(Session *s, void *context) {
    char command[4096], *end;
    while (fgets(command, sizeof command, stdin)) {
        if (!strncmp(command,"history ",8)) {
            unsigned long n=strtoul(command+8,&end,10);
            int ja=!strncmp(end," ja ",4);
            uint32_t anchor=ja ? (uint32_t)strtoul(end+4,&end,10) : 0;
            if (!n || n>1000 || strcmp(end,"\n")) protocol_error("Invalid history request");
            report_history((uint32_t)n,ja,anchor,s->title);
            continue;
        }
        if (!strncmp(command,"japanese ",9)) {
            unsigned long serial=strtoul(command+9,&end,10);
            if (!serial || strcmp(end,"\n")) protocol_error("Invalid message serial");
            char value[8192], original[8192];
            japanese((uint32_t)serial,0,0,value,original);
            printf("japanese %s\t%s\n",original,value);
            fflush(stdout);
            continue;
        }
#ifdef SIGLUS_PERSISTENT_SNAPSHOT
        if (!strncmp(command,"save-file ",10)) {
            size_t len=strlen(command);
            while (len && (command[len-1]=='\n' || command[len-1]=='\r')) command[--len]=0;
            if (len<=10) protocol_error("Missing snapshot path");
            save_state_file(command+10,s,context);
            printf("checkpoint save-file depth=%u frame=%u\n",latest_point?latest_point->depth:0,s->step);
            fflush(stdout);
            continue;
        }
#endif
        if (s->checkpoints && (!strcmp(command,"save\n") || !strcmp(command,"restore\n") ||
                               !strcmp(command,"drop\n"))) {
            command[strlen(command)-1]=0;
            snapshot_input(s,context,command);
            if (!strcmp(command,"restore")) history_count=0;
            continue;
        }
        unsigned long selected = strtoul(command, &end, 10);
        if (*end=='@' && !s->dialog && selected && selected<=s->count) {
            // A player can release Ctrl and open the system menu during
            // the following scene. The offset counts from the input stop.
            if (s->title) {
                uint32_t box=read32(s->first+4*(selected-1))+4;
                if (!((selected==1 && read32(box)==896 && read32(box+4)==410 &&
                                     read32(box+8)==1120 && read32(box+12)==456) ||
                      (selected==3 && read32(box)==864 && read32(box+4)==518 &&
                                     read32(box+8)==1160 && read32(box+12)==564)))
                    protocol_error("Timed input must start at a story entry");
            }
            unsigned long delay=strtoul(end+1,&end,10);
            if (s->return_phase || delay<4 || delay>=FRAME_LIMIT-s->step)
                protocol_error("Invalid return timing");
            s->cancel_step=s->step+(uint32_t)delay;
            s->return_phase=1;
        }
        if (!selected || selected>s->count || strcmp(end,"\n")) protocol_error("Invalid selection");
        if (s->title) history_count=0;
        return (uint32_t)selected;
    }
    return 0;
}

// _system_dialog's menuSelect command polls its registered controls in
// state 1. Only type 6 is a story decision. Other dialogs include load,
// exit and timed notices and must never accept story input here.
static uint32_t story_dialog(int returning) {
    uint32_t calls=global32(0xbac460), count=read32(calls+0xb8), base=read32(calls+0xa4);
    if (count<2 || count>(read32(calls+0xa8)-base)/0x30c) protocol_error("Invalid dialog stack");
    uint32_t frame=base+(count-1)*0x30c;
    uint32_t first=read32(frame+0x144), end=read32(frame+0x148);
    if (end-first!=3*0x16c || read32(first+4)!=10 || read32(first+0x16c+4)!=10 ||
        read32(first+2*0x16c+4)!=10) protocol_error("Invalid dialog arguments");
    if (read32(first+8)!=(returning?0u:6u) || read32(first+0x16c+8)!=(returning?1u:0u)) return 0;
    if (read32(first+2*0x16c+8)!=UINT32_MAX-1) protocol_error("Dialog is not waiting for input");
    uint32_t controls=global32(0xbac4e8), rows=read32(controls+44);
    if (read32(controls+48)-rows!=16) protocol_error("Unexpected story dialog controls");
    // The base and unused checkbox have no hit area. The middle two
    // rectangles are the left and right buttons. IDs vary across runs.
    for (uint32_t i=0;i<4;++i) {
        uint32_t p=read32(rows+4*i);
        if (i==0 || (i==3 && !returning)) {
            if (read32(p+4)!=read32(p+12) || read32(p+8)!=read32(p+16))
                protocol_error("Unexpected active dialog control");
        } else if (read32(p)==UINT32_MAX || read32(p+4)>=read32(p+12) || read32(p+8)>=read32(p+16)) {
            protocol_error("Inactive dialog answer");
        }
    }
    if (read32(read32(rows+4)+12)>read32(read32(rows+8)+4))
        protocol_error("Ambiguous dialog button order");
    return rows;
}

static void click_box(Session *s,uint32_t box) {
    uint32_t debug=global32(0xbac4a0);
    uint32_t x=(read32(box)+read32(box+8))/2;
    uint32_t y=(read32(box+4)+read32(box+12))/2;
    s->x=read32(debug+16)+x*read32(debug+32)/read32(debug+8);
    s->y=read32(debug+20)+y*read32(debug+36)/read32(debug+12);
    s->click=s->step+2;
}

// These are input messages to the private game loop. Neither host
// synthesizes a title state or calls an internal story transition.
enum { NO_KEY, CTRL_UP, RIGHT_DOWN, RIGHT_UP, CTRL_DOWN };
static int return_input(Session *s,uint32_t step) {
    if (s->return_phase==4) {
        s->return_phase=0;
        return CTRL_DOWN;
    }
    if (s->return_phase!=1) return NO_KEY;
    if (step==s->cancel_step) return CTRL_UP;
    if (step==s->cancel_step+1) return RIGHT_DOWN;
    if (step==s->cancel_step+2) return RIGHT_UP;
    return NO_KEY;
}

static void return_menu(Session *s,uint32_t scene,uint32_t line,uint32_t pc,uint32_t run,uint32_t title) {
    if (s->step<s->cancel_step) return;
    if (s->step==s->cancel_step) {
        printf("return-input frame=%u scene=%u line=%u pc=%u state=%u\n",s->step,scene,line,pc,run);
    }
    if (s->step-s->cancel_step>900) protocol_error("Timed return did not reach the title");
    if (s->return_phase==3 && scene==title) {
        printf("return-title frame=%u scene=%u line=%u pc=%u state=%u\n",s->step,scene,line,pc,run);
        s->return_phase=4;
        return;
    }
    if (run!=1 || s->repeat!=10) return;
    uint32_t rows, box;
    if (s->return_phase==1 && scene==3 && line==164 && pc==3528) {
        uint32_t controls=global32(0xbac4e8);
        rows=read32(controls+44);
        if (read32(controls+48)-rows!=8*4) protocol_error("Unknown system menu");
        // The seventh registered control opens the return-to-title dialog.
        box=read32(rows+6*4)+4;
        if (read32(box)!=490 || read32(box+4)!=660 || read32(box+8)!=790 || read32(box+12)!=710)
            protocol_error("Unrecognized return-to-title control");
    } else if (s->return_phase==2 && scene==8 && line==139 && pc==1846) {
        rows=story_dialog(1);
        if (!rows) protocol_error("Unexpected confirmation for return to title");
        box=read32(rows+4)+4;
    } else return;
    if (read32(box-4)==UINT32_MAX) protocol_error("Disabled return control");
    click_box(s,box);
    printf("return-%s frame=%u scene=%u line=%u pc=%u button=%u x=%u y=%u\n",
           s->return_phase==1?"menu":"confirm",s->step,scene,line,pc,read32(box-4),s->x,s->y);
    ++s->return_phase;
}

// Resolve the rectangle only after the last restore, using the restored
// input boundary and frame number.
static int player_input(Session *s, void *context) {
    if (access_pending.op) protocol_error("Unfinished bank access at input");
    fflush(stdout);
    uint32_t selected=get_choice(s,context), box=0;
    if (!selected) {
        if (!s->title) puts("awaiting choice");
        return 0;
    }
    if (s->title) {
        box=read32(s->first+4*(selected-1))+4;
        printf("title-click %u\n",selected);
    } else if (s->dialog) {
        uint32_t rows=story_dialog(0);
        if (!rows || rows!=s->first) protocol_error("Dialog controls changed");
        box=read32(rows+4*selected)+4;
    } else {
        const ChoiceLayout *layout=layouts+s->panel;
        uint32_t row=s->first+layout->stride*(selected-1);
        if (read32(row+layout->enabled)!=1) protocol_error("Disabled option");
        box=row+layout->box;
        if (s->panel && !registered_button(box-4)) protocol_error("Inactive selection panel");
    }
    uint32_t x=(read32(box)+read32(box+8))/2;
    uint32_t y=(read32(box+4)+read32(box+12))/2;
    if (!s->title) printf("choose %u at %u,%u\n",selected,x,y);
    click_box(s,box);
    return 1;
}

// A frame can end at the same script IP while the interpreter continues
// polling controls. Report the live callers and hit boxes on a timeout.
static void report_wait(uint32_t scene,uint32_t line,uint32_t pc,uint32_t run) {
    uint32_t calls=global32(0xbac460), buttons=global32(0xbac4e8);
    uint32_t count=read32(calls+0xb8), start=read32(calls+0xa4);
    fprintf(stderr,"Wait scene=%u line=%u pc=%u state=%u active=%d calls=%u\n",
            scene,line,pc,run,(int32_t)read32(buttons),count);
    if (count<=(read32(calls+0xa8)-start)/0x30c) {
        for (uint32_t i=0;i<count;++i) {
            uint32_t obj=start+0x30c*i;
            fprintf(stderr,"  frame %u",i);
            if (i+1<count) {
                char name[512];
                option_text(obj+0x2e0,name,sizeof name);
                fprintf(stderr," caller=%s:%u pc=%u",name,read32(obj+0x2f8),read32(obj+0x2fc));
            }
            uint32_t first=read32(obj+0x144), end=read32(obj+0x148);
            for (uint32_t at=first;at<end;at+=0x16c)
                if (read32(at+4)==10) fprintf(stderr," int=%d",(int32_t)read32(at+8));
            fputc('\n',stderr);
        }
    }
    for (uint32_t i=read32(buttons+44);i<read32(buttons+48);i+=4) {
        uint32_t p=read32(i);
        fprintf(stderr,"  button %d rect=%d,%d,%d,%d\n",(int32_t)read32(p),
                (int32_t)read32(p+4),(int32_t)read32(p+8),(int32_t)read32(p+12),(int32_t)read32(p+16));
    }
}

static int observe_frame(Session *s, uint32_t step, uint32_t title, void *context,
                         uint32_t next_mix_time, uint32_t wait) {
    uint32_t script = global32(0xbac45c), scene = read32(script+0x64);
    uint32_t ip = read32(script+0x60), line = read32(script+0x68);
    uint32_t pc = ip-read32(read32(script+0x54)+0x54*scene+8);
    uint32_t run = read32(global32(0xbac458));
    observe_variables(step,scene,line,pc);
    if (track_history) capture_history(0);
    s->repeat = ip==s->last ? s->repeat+1 : 0;
    if (run==15 && s->repeat>3 && s->panel && panel_unregistered()) s->repeat=0;
    s->last = ip;
    int choice=(run==14 || run==15) && s->repeat==3;
    if (census && s->trace) {
        // Compare future deadlines before rounding the next tick to milliseconds.
        printf("schedule frame=%u units=%llu mix=%u wait=%u click=%u cancel=%u phase=%u repeat=%u x=%u y=%u\n",
               step,(unsigned long long)s->clock_units,next_mix_time,wait,s->click,
               s->cancel_step,s->return_phase,s->repeat,s->x,s->y);
        ++scheduled_frames;
    }
    if (choice || s->trace || !s->repeat || !(s->repeat%1800) || (s->click && step<=s->click+5)) {
        printf("frame=%u scene=%u line=%u pc=%u calls=%u state=%u ctrl=%u wipe=%d",
               step, scene, line, pc, read32(global32(0xbac460)+0xb8), run,
               read8(global32(0xbac4a0)+0xcd), (int32_t)read32(global32(0xbac450)));
        if (s->trace) {
            uint32_t debug = global32(0xbac4a0), input = global32(0xbac4c8);
            printf(" ms=%u rng=%u",s->now,random_state());
            printf(" origin=%d,%d size=%u,%u client=%u,%u pointer=%d,%d button=%d focus=%d",
                   (int32_t)read32(debug+16), (int32_t)read32(debug+20),
                   read32(debug+32), read32(debug+36), read32(debug+48), read32(debug+52),
                   (int32_t)read32(input), (int32_t)read32(input+4), (int32_t)read32(input+20),
                   (int32_t)read32(global32(0xbac4e8)));
            trace_state();
        }
        putchar('\n');
    }
    s->step=step;
    // A right click can be ignored during a transition. An incomplete
    // attempt may only roll back to a real checkpoint. Never offer a
    // selection or report a successful title at the timeout.
    if (s->return_phase==1 && step==s->cancel_step+901 && s->checkpoints && latest_point) {
        flush_census();
        printf("return-timeout frame=%u scene=%u line=%u pc=%u state=%u\n",step,scene,line,pc,run);
        fflush(stdout);
        char command[16];
        if (!fgets(command,sizeof command,stdin) || strcmp(command,"restore\n"))
            protocol_error("Timed return did not reach the title");
        snapshot_input(s,context,"restore");
        history_count=0;
        return player_input(s,context);
    }
    if (s->return_phase) return_menu(s,scene,line,pc,run,title);
    if (run==1 && scene==8 && line==139 && pc==1846 && s->repeat==3) {
        uint32_t rows=story_dialog(0);
        if (rows) {
            flush_census();
            printf("menu scene=%u line=%u pc=%u count=2 dialog=6",scene,line,pc);
            for (uint32_t i=0;i<4;++i) {
                uint32_t p=read32(rows+4*i);
                printf(" control%u=%d(%d,%d,%d,%d)",i,(int32_t)read32(p),
                       (int32_t)read32(p+4),(int32_t)read32(p+8),
                       (int32_t)read32(p+12),(int32_t)read32(p+16));
            }
            puts("\noption 1 enabled=1 dialog-left\noption 2 enabled=1 dialog-right");
            s->dialog=1;
            s->title=s->panel=0;
            s->first=rows;
            s->count=2;
            return player_input(s,context);
        }
    }
    if (scene==title && s->repeat==10 && run==1) {
        uint32_t buttons = global32(0xbac4e8), first = read32(buttons+44), end = read32(buttons+48);
        if (first!=end) {
            flush_census();
            uint32_t count = (end-first)/4;
            printf("title step=%u state=%u pc=%u active=%d count=%u", step, run, pc, (int32_t)read32(buttons), count);
            for (uint32_t pos=first; pos<end; pos+=4) {
                uint32_t p = read32(pos);
                printf(" %d(%d,%d,%d,%d)", (int32_t)read32(p), (int32_t)read32(p+4),
                       (int32_t)read32(p+8), (int32_t)read32(p+12), (int32_t)read32(p+16));
            }
            puts("\ntitle-ready");
            s->title=1;
            s->dialog=0;
            s->first=first;
            s->count=count;
            return player_input(s,context);
        }
    }
    // 0x672b00 handles the movie wait. A normal left click requests
    // a skip. The interpreter decides whether that input is accepted.
    if (run==34 && s->repeat==3) {
        uint32_t enabled = read8(global32(0xbac458)+0x140);
        if (enabled) {
            s->x = read32(global32(0xbac4a0)+48)/2;
            s->y = read32(global32(0xbac4a0)+52)/2;
            s->click = step+2;
        }
        printf("movie-wait step=%u skip=%u\n", step, enabled);
    }
    if (choice) {
        flush_census();
        if (s->prompt) prompt_line();
        s->panel=run==15;
        const ChoiceLayout *layout=layouts+s->panel;
        uint32_t rows=s->panel ? panel_rows() : active_menu(context)+0x19a4;
        uint32_t first=read32(rows), bytes=read32(rows+4)-first;
        if (!bytes || bytes%layout->stride) protocol_error("Invalid choice row vector");
        uint32_t n=bytes/layout->stride;
        printf("menu scene=%u line=%u pc=%u count=%u%s\n", scene, line, pc, n,s->panel?" panel=1":"");
        for (uint32_t i=0; i<n; ++i) {
            uint32_t row=first+layout->stride*i;
            uint32_t enabled=read32(row+layout->enabled);
            if (s->panel && (enabled==1)!=registered_button(row+layout->box-4))
                protocol_error("Panel and registered controls disagree");
            char label[2048];
            option_text(row+layout->label, label, sizeof label);
            if (strpbrk(label,"\r\n")) protocol_error("Multiline menu label");
            printf("option %u enabled=%u %s\n", i+1, enabled, label);
        }
        s->title=0;
        s->dialog=0;
        s->first=first;
        s->count=n;
        return player_input(s,context);
    }
    if (s->repeat==STALL_LIMIT) {
        report_wait(scene,line,pc,run);
        protocol_error("No script progress");
    }
    return 1;
}

#ifdef SIGLUS_PERSISTENT_SNAPSHOT
static int emit_restored_boundary(Session *s, void *context) {
    uint32_t script=global32(0xbac45c), scene=read32(script+0x64);
    uint32_t ip=read32(script+0x60), line=read32(script+0x68);
    uint32_t pc=ip-read32(read32(script+0x54)+0x54*scene+8);
    uint32_t run=read32(global32(0xbac458));
    observe_variables_at(s->step,scene,line,pc,1);
    if (s->title) {
        uint32_t buttons=global32(0xbac4e8), first=read32(buttons+44), end=read32(buttons+48);
        if (first==end) protocol_error("Restored title has no active buttons");
        uint32_t count=(end-first)/4;
        printf("title step=%u state=%u pc=%u active=%d count=%u",s->step,run,pc,(int32_t)read32(buttons),count);
        for (uint32_t pos=first; pos<end; pos+=4) {
            uint32_t p=read32(pos);
            printf(" %d(%d,%d,%d,%d)",(int32_t)read32(p),(int32_t)read32(p+4),
                   (int32_t)read32(p+8),(int32_t)read32(p+12),(int32_t)read32(p+16));
        }
        puts("\ntitle-ready");
        s->first=first;
        s->count=count;
        return player_input(s,context);
    }
    if (s->dialog) {
        uint32_t rows=story_dialog(0);
        if (!rows) protocol_error("Restored story dialog is inactive");
        printf("menu scene=%u line=%u pc=%u count=2 dialog=6",scene,line,pc);
        for (uint32_t i=0;i<4;++i) {
            uint32_t p=read32(rows+4*i);
            printf(" control%u=%d(%d,%d,%d,%d)",i,(int32_t)read32(p),
                   (int32_t)read32(p+4),(int32_t)read32(p+8),
                   (int32_t)read32(p+12),(int32_t)read32(p+16));
        }
        puts("\noption 1 enabled=1 dialog-left\noption 2 enabled=1 dialog-right");
        s->first=rows;
        s->count=2;
        return player_input(s,context);
    }
    if (s->prompt) prompt_line();
    const ChoiceLayout *layout=layouts+s->panel;
    uint32_t rows=s->panel ? panel_rows() : active_menu(context)+0x19a4;
    uint32_t first=read32(rows), bytes=read32(rows+4)-first;
    if (!bytes || bytes%layout->stride) protocol_error("Invalid restored choice row vector");
    uint32_t n=bytes/layout->stride;
    printf("menu scene=%u line=%u pc=%u count=%u%s\n",scene,line,pc,n,s->panel?" panel=1":"");
    for (uint32_t i=0;i<n;++i) {
        uint32_t row=first+layout->stride*i;
        uint32_t enabled=read32(row+layout->enabled);
        if (s->panel && (enabled==1)!=registered_button(row+layout->box-4))
            protocol_error("Panel and registered controls disagree");
        char label[2048];
        option_text(row+layout->label,label,sizeof label);
        if (strpbrk(label,"\r\n")) protocol_error("Multiline menu label");
        printf("option %u enabled=%u %s\n",i+1,enabled,label);
    }
    s->first=first;
    s->count=n;
    return player_input(s,context);
}
#endif
