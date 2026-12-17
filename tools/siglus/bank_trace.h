#pragma once
// The dispatcher reads the final expression boundary at operands+0x1c.
// Its direct numeric references have three words (selector, -1, index).
// Writes consume one more integer before resolving the same expression.
typedef struct {
    uint32_t frame, scene, line, pc, op, depth, order, bank, index, before, argument;
} BankAccess;
static BankAccess access_pending;

static uint32_t bank_value(uint32_t slot, uint32_t index) {
    uint32_t bank=global32(0xbac418)+0xb8*slot;
    uint32_t data=read32(bank+0xa4), end=read32(bank+0xa8);
    if (index>=read32(bank+0xb0) || index>=(end-data)/4)
        protocol_error("Direct access outside the active bank");
    return read32(data+4*index);
}

static void inspect_access(uint32_t scene,uint32_t line,uint32_t pc,uint32_t op,
                           uint32_t ip,uint32_t operands,uint32_t depth) {
    if (access_pending.op) {
        BankAccess *p=&access_pending;
        uint32_t after=bank_value(p->bank,p->index);
        int write=p->op==0x20;
        if (scene!=p->scene || pc!=p->pc+(write?13:1) || depth+(write?4:2)!=p->depth)
            protocol_error("Unexpected direct bank access successor");
        if (!write && (after!=p->before || read32(read32(operands)+4*(depth-1))!=after))
            protocol_error("Direct bank read differs from the next operand");
        printf("instruction frame=%u scene=%u line=%u pc=%u opcode=%u depth=%u ordinal=%u "
               "bank=%c index=%u before=%d after=%d next=%u",
               p->frame,p->scene,p->line,p->pc,p->op,p->depth,p->order,ids[p->bank],
               p->index,(int32_t)p->before,(int32_t)after,pc);
        if (write) printf(" argument=%d",(int32_t)p->argument);
        putchar('\n');
        p->op=0;
    }
    int write=op==0x20 && read32(ip+5)==10;
    if (op!=5 && !write) return;
    uint32_t count=write?4:3, top=read32(operands+0x1c);
    if (depth<count || top==read32(operands+0x18) || read32(top-4)!=depth-count) return;
    uint32_t data=read32(operands)+4*(depth-count);
    if (read32(data+4)!=UINT32_MAX) return;
    // Selector dispatch at 0x54ccac, including the nonconsecutive X slot.
    uint32_t selector=read32(data), bank;
    if (selector>=25 && selector<=30) bank=selector-25;
    else if (selector==137) bank=6;
    else if (selector==31 || selector==32) bank=selector-24;
    else return;
    uint32_t index=read32(data+8);
    BankAccess sample={inspect_frame,scene,line,pc,op,depth,census?ordinal:fetch_count+1,
                       bank,index,bank_value(bank,index),write?read32(data+12):0};
    access_pending=sample;
}
