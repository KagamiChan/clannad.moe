#pragma once
// Optional live coverage. Observe the fetch *after* a conditional transfer
// to distinguish its actual successor from a possible target. Each interval
// starts with a player action and ends at the next title or choice.
typedef struct {
    uint32_t scene, line, pc, op, target, next, count, first, last;
    uint32_t literal, left, right;
} Location;
static Location *sites;
static uint32_t *buckets;
static size_t allocated_sites, used_sites;
static uint32_t ordinal;
static int census;
static Location pending_jump;

// Record actual integer AND/OR reductions, including their result on
// the next fetch. Never derive a component from the enclosing branch.
typedef struct {
    uint32_t scene, line, pc, depth, op, left, right;
} Reduction;
static Reduction pending_reduction;
static uint32_t reductions;

// Recognize a line marker followed by two integer constants, equality
// and a conditional. Require consecutive *executed* fetches, both stack
// values, and the result on the stack at the jump. The successor is
// still collected independently at the next fetch.
typedef struct {
    uint32_t stage, scene, line, pc, depth, left, right;
} Equality;
static Equality eq;

static int literal_equality(uint32_t scene, uint32_t line, uint32_t pc, uint32_t op,
                            uint32_t ip, uint32_t operands, uint32_t depth) {
    if (op==1) {
        eq.stage=1;
        eq.scene=scene;
        eq.line=line;
        eq.pc=pc+5;
        eq.depth=depth;
        return 0;
    }
    uint32_t stage=eq.stage;
    eq.stage=0;
    if (!stage || scene!=eq.scene || line!=eq.line || pc!=eq.pc) return 0;
    if ((stage==1 || stage==2) && op==2 && read32(ip+1)==10 && depth==eq.depth+stage-1) {
        if (stage==1) eq.left=read32(ip+5);
        else eq.right=read32(ip+5);
        eq.stage=stage+1;
        eq.pc+=9;
    } else if (stage==3 && op==0x22 && read32(ip+1)==10 && read32(ip+5)==10 &&
               read8(ip+9)==16 && depth==eq.depth+2) {
        uint32_t values=read32(operands)+4*eq.depth;
        if (read32(values)!=eq.left || read32(values+4)!=eq.right)
            protocol_error("Literal operands differ from fetched integers");
        eq.stage=4;
        eq.pc+=10;
    } else if (stage==4 && (op==0x11 || op==0x12) && depth==eq.depth+1) {
        if (read32(read32(operands)+4*eq.depth)!=(uint32_t)(eq.left==eq.right))
            protocol_error("Literal equality result disagrees with the tested value");
        return 1;
    }
    return 0;
}

static size_t census_slot(const Location *p) {
    uint32_t key = p->scene * 2654435761u + p->pc * 16777619u + p->next;
    size_t i = (key ^ (key >> 16)) & (2 * allocated_sites - 1);
    while (buckets[i]) {
        const Location *old = sites + buckets[i] - 1;
        if (old->scene==p->scene && old->pc==p->pc && old->line==p->line &&
            old->op==p->op && old->next==p->next && old->target==p->target) break;
        i=(i+1)&(2*allocated_sites-1);
    }
    return i;
}

static void hit(Location point) {
    if (used_sites==allocated_sites) {
        allocated_sites=allocated_sites?2*allocated_sites:1024;
        sites=(Location *)realloc(sites,allocated_sites*sizeof(Location));
        free(buckets);
        buckets=(uint32_t *)calloc(2*allocated_sites,sizeof(uint32_t));
        if (!sites || !buckets) protocol_error("Cannot allocate live coverage");
        for (size_t i=0; i<used_sites; ++i) buckets[census_slot(sites+i)]=(uint32_t)i+1;
    }
    uint32_t *slot=buckets+census_slot(&point);
    if (!*slot) {
        point.first=ordinal;
        sites[used_sites++]=point;
        *slot=(uint32_t)used_sites;
    }
    Location *site=sites+*slot-1;
    if (!point.literal || point.left!=site->left || point.right!=site->right) site->literal=0;
    ++site->count;
    site->last=ordinal;
}

static void visit_instruction(uint32_t scene, uint32_t line, uint32_t pc, uint32_t op,
                              uint32_t entry, uint32_t ip, uint32_t operands, uint32_t depth) {
    if (pending_reduction.op) {
        const Reduction *r=&pending_reduction;
        if (scene!=r->scene || pc!=r->pc+10 || depth+1!=r->depth)
            protocol_error("Unexpected logical reduction successor");
        printf("logical %u %u %u %u %u %u %u %u %u %u\n",r->scene,r->line,r->pc,ordinal,
               r->depth,r->op,r->left,r->right,read32(read32(operands)+4*(depth-1)),op);
        ++reductions;
        pending_reduction.op=0;
    }
    if (op==0x22 && read32(ip+1)==10 && read32(ip+5)==10) {
        uint32_t kind=read8(ip+9);
        if (kind==32 || kind==33) {
            if (depth<2) protocol_error("Missing logical operands");
            uint32_t data=read32(operands)+4*(depth-2);
            Reduction r={scene,line,pc,depth,kind,read32(data),read32(data+4)};
            pending_reduction=r;
        }
    }
    if (pending_jump.op) {
        if (pending_jump.scene!=scene ||
            (pc!=pending_jump.target && pc!=pending_jump.pc+5))
            protocol_error("Unrecognized conditional successor");
        pending_jump.next=pc;
        hit(pending_jump);
        pending_jump.op=0;
    }
    if (!++ordinal) protocol_error("Coverage sequence overflow");
    int literal=literal_equality(scene,line,pc,op,ip,operands,depth);
    if (op==1 || op==0x11 || op==0x12) {
        Location p={scene,line,pc,op,0,0,0,0,0,0,0,0};
        if (op==1) { hit(p); return; }
        if (literal) {
            p.literal=1;
            p.left=eq.left;
            p.right=eq.right;
        }
        uint32_t label=read32(ip+1);
        if (label>=read32(read32(entry+4)+32)) protocol_error("Conditional label outside scene");
        p.target=read32(read32(entry+12)+4*label);
        pending_jump=p;
    }
}

static uint32_t scheduled_frames;

static void flush_census(void) {
    if (!census) return;
    if (pending_jump.op || pending_reduction.op)
        protocol_error("Unresolved conditional or reduction at an input boundary");
    printf("schedule-end frames=%u\n",scheduled_frames);
    scheduled_frames=0;
    printf("logical-end count=%u fetches=%u\n",reductions,ordinal);
    reductions=0;
    eq.stage=0;
    uint32_t literals=0;
    for (size_t i=0; i<used_sites; ++i) {
        const Location *p=sites+i;
        printf("site %u %u %u %u %u %u %u %u %u\n",p->scene,p->line,p->pc,p->op,
               p->target,p->next,p->count,p->first,p->last);
        if (p->literal) {
            printf("literal %u %u %u\n",(uint32_t)i,p->left,p->right);
            ++literals;
        }
    }
    printf("literal-end count=%u fetches=%u\n",literals,ordinal);
    printf("interval sites=%u fetches=%u\n",(uint32_t)used_sites,ordinal);
    if (buckets) memset(buckets,0,2*allocated_sites*sizeof(uint32_t));
    used_sites=ordinal=0;
}

// The engine's lookup at 0x6980b0 uses the name tree at script+0x3c.
// Report identifiers only. Derive no outcome from the table itself.
static void scene_names(uint32_t node, uint32_t nil, uint32_t depth, uint32_t *remaining) {
    if (node==nil) return;
    if (depth>64 || !*remaining) protocol_error("Invalid scene name tree");
    --*remaining;
    scene_names(read32(node),nil,depth+1,remaining);
    char name[1024];
    if (read32(node+0x20)>255) protocol_error("Scene identifier too long");
    option_text(node+0x10,name,sizeof name);
    if (strpbrk(name,"\r\n")) protocol_error("Multiline scene identifier");
    printf("scene-name %u %s\n",read32(node+0x28),name);
    scene_names(read32(node+8),nil,depth+1,remaining);
}

static void start_census(void) {
    int emit_names=0;
#ifdef _MSC_VER
    census=GetEnvironmentVariableW(L"SIGLUS_CENSUS",NULL,0)!=0;
    emit_names=census || GetEnvironmentVariableW(L"SIGLUS_SCENE_NAMES",NULL,0)!=0;
#else
    census=getenv("SIGLUS_CENSUS")!=NULL;
    emit_names=census || getenv("SIGLUS_SCENE_NAMES")!=NULL;
#endif
    if (census && !trace_fetches) protocol_error("Live coverage requires dispatcher tracing");
    if (!emit_names) return;
    uint32_t script=global32(0xbac45c);
    uint32_t nil=read32(script+0x3c), remaining=read32(script+0x40);
    scene_names(read32(nil+4),nil,0,&remaining);
    if (remaining) protocol_error("Incomplete scene name tree");
}
