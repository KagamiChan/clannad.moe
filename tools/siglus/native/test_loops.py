"""Compare lifted data loops with full instruction lowering from the local image."""

import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from build import OUT, SOURCE, toolchain
from generate import emit_function, instruction, name
from program import Program


def codec_tests():
    """Exercise decoder arithmetic, including lane signs and x87 retry flags."""
    return f"""
#include <assert.h>
static void codec_tests(void) {{
    Abi state={{0}}, *r=&state;
    Vector x={{.u={{0x80000000,0xffffffff,2,9}}}}, y={{.u={{1,0xffffffff,1,10}}}};
    r->xmm[0]=x;
    r->xmm[1]=y;
    {instruction("pabsd","xmm2, xmm0")}
    assert(r->xmm[2].u[0]==0x80000000 && r->xmm[2].u[1]==1 && r->xmm[2].u[3]==9);
    {instruction("pcmpgtd","xmm0, xmm1")}
    assert(r->xmm[0].q[0]==0 && r->xmm[0].q[1]==UINT32_MAX);
    r->xmm[0]=x;
    {instruction("pmaxsd","xmm0, xmm1")}
    assert(r->xmm[0].q[0]==y.q[0] && r->xmm[0].u[2]==2 && r->xmm[0].u[3]==10);
    {instruction("movmskpd","eax, xmm0")}
    assert(r->eax.u==1);
    {instruction("paddq","xmm0, xmm1")}
    assert(r->xmm[0].q[0]==2*y.q[0] && r->xmm[0].u[3]==20);
    r->xmm[1].q[0]=31;
    {instruction("pslld","xmm0, xmm1")}
    assert(r->xmm[0].q[1]==0x80000000);
    r->xmm[1].q[0]=0x100000000ULL;
    {instruction("pslld","xmm0, xmm1")}
    assert(!r->xmm[0].q[0] && !r->xmm[0].q[1]);
    r->sw=0xffff;
    {instruction("fnclex","")}
    assert(r->sw==0x7f00);
    r->sw=0;
    {instruction("fldlg2","")}
    {instruction("fldl2e","")}
    {instruction("fucomp","st(1)")}
    assert(r->sw==0x3800 && fabsl(r->st[0]-log10l(2))<1e-16L);
    r->cw=0x400;
    r->st[0]=-0.25L;
    {instruction("frndint","")}
    {instruction("ftst","")}
    assert(r->st[0]==-1 && r->sw==0x3920);
    {instruction("f2xm1","")}
    assert(fabsl(r->st[0]+0.5L)<1e-16L);
    r->st[0]=0x1p65L;
    {instruction("fsincos","")}
    assert(r->st[0]==0x1p65L && (r->sw&0x3c00)==0x3c00);
    r->st[1]=3;
    {instruction("fprem1","")}
    assert((r->sw&0x400) && fabsl(r->st[0])<0x1p65L);
    {instruction("fprem1","")}
    assert(!(r->sw&0x400) && r->st[0]==-1);
    r->st[0]=20;
    {instruction("fprem1","")}
    assert((r->sw&0x4700)==0x4300 && r->st[0]==-1);
    r->st[0]=0;
    {instruction("fsincos","")}
    assert(r->st[0]==1 && r->st[1]==0 && !(r->sw&0x3c00));
}}
"""


HARNESS = r"""
enum { SIZE = 0x9000 };
static U8 initial[SIZE], slow[SIZE], fast[SIZE];
U8 *storage;
U32 capacity=SIZE;
_Noreturn void fail(U32 pc, const char *reason) {
    fprintf(stderr,"%x %s\n",pc,reason);
    exit(2);
}
// A deterministic spare buffer lets both versions exercise reallocation.
void platform(Abi *r,U32 pc) {
    U32 sp=r->esp.u, dest=D(sp+4);
    switch (pc) {
        case 0x745f3f: dest=0x7000; break;
        case 0x745f3a: dest=0; break;
        case 0x745f90: memmove(storage+dest,storage+D(sp+8),D(sp+12)); break;
        case 0x74c500: memset(storage+dest,D(sp+8),D(sp+12)); break;
        default: fail(pc,"Unexpected platform call");
    }
    r->eax.u=dest;
    r->esp.u+=4;
}
static U32 tests;
static void compare(Abi *input, Native a, Native b) {
    Abi left, right;
    memcpy(&left,input,sizeof(left));
    memcpy(&right,input,sizeof(right));
    memcpy(slow,initial,SIZE);
    memcpy(fast,initial,SIZE);
    storage=slow; a(&left);
    storage=fast; b(&right);
    if (memcmp(&left,&right,sizeof(left)) || memcmp(slow,fast,SIZE)) {
        fprintf(stderr,"Full machine state differs on case %u\n",tests);
        exit(1);
    }
    storage=initial;
    ++tests;
}
int main(void) {
    codec_tests();
    Abi r;
    memset(&r,0,sizeof(r));
    r.ebp.u=0x12345678;
    r.esp.u=0x5800;
    r.esi.u=0x77889900;
    r.edi.u=0x55667788;
    r.ebx.u=0x11223344;
    storage=initial;
    for (U32 i=0;i<SIZE;++i) initial[i]=(U8)(i*173);
    for (U32 count=0;count<=12;++count)
    for (U32 hit=0;hit<=count;++hit)
    for (U32 len=0;len<24;++len)
    for (U32 nulls=0;nulls<4;++nulls) {
        U32 table=0x1800, base=0x3100, key=0x3800;
        r.edx.u=0x9abcdeff;
        D(r.esp.u+4)=table;
        D(r.esp.u+8)=nulls&1 ? 0 : key;
        D(table+0x20)=base;
        D(table+0xa0)=count;
        D(table+0xa4)=0x2000;
        for (U32 j=0;j<len;++j) B(key+j)=1+(j*43)%254;
        B(key+len)=0;
        for (U32 j=0;j<count;++j) {
            U32 pos=base+32*j;
            D(0x2000+180*j+40)=32*j;
            D(pos)=(nulls&2) && j%3==2 ? 0 : 1;
            memcpy(address(pos+4,len+1),address(key,len+1),len+1);
            if (j!=hit) B(pos+4+j%(len+1))^=0xff;
        }
        compare(&r,slow_4442f3,fn_4442f3);
    }
    static const U32 offsets[]={0,1,2,9,17,4095};
    for (U32 mask=0;mask<256;++mask)
    for (U32 length=0;length<16;++length)
    for (U32 k=0;k<sizeof(offsets)/sizeof(*offsets);++k) {
        U32 in=0x1501, next=in+8, produced=0;
        r.ecx.u=in;
        r.edx.u=0x3801;
        r.df=true;
        for (U32 m=0;m<2;++m) {
            U8 bits=(U8)(m ? ~mask : mask);
            B(next++)=bits;
            for (U32 j=0;j<8;++j) {
                if ((bits>>j)&1) { B(next++)=(U8)(mask+j); ++produced; }
                else {
                    W(next)=(U16)((offsets[k]<<4)|length);
                    next+=2;
                    produced+=length+2;
                }
            }
        }
        D(in+4)=1+((mask*149+length*11+k)%produced);
        compare(&r,slow_6ddb40,fn_6ddb40);

        r.edx.u=0x6001;
        next=in+8;
        produced=0;
        U32 tokens=1+((mask+length+k)%16);
        for (U32 j=0;j<tokens;++j) {
            U8 bits=(U8)(j<8?mask:~mask);
            if (!(j%8)) B(next++)=bits;
            if ((bits>>(j%8))&1) {
                B(next++)=(U8)(19*j);
                B(next++)=(U8)(29*j);
                B(next++)=(U8)(39*j);
                produced+=4;
            } else {
                W(next)=(U16)((offsets[k]<<4)|length);
                next+=2;
                produced+=4*(length+1);
            }
        }
        D(in+4)=produced;
        compare(&r,slow_6ddbd0,fn_6ddbd0);
    }
    for (U32 used=0;used<24;++used)
    for (U32 spare=0;spare<16;++spare)
    for (U32 count=0;count<40;++count) {
        U32 vec=0x1901;
        U32 base=0x3000+(used%4);
        r.ecx.u=vec;
        D(vec)=base;
        D(vec+4)=base+used;
        D(vec+8)=base+used+spare;
        D(r.esp.u+4)=count;
        compare(&r,slow_5979b0,fn_5979b0);
    }
    printf("%u full ABI and memory comparisons passed\n",tests);
    return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("game", type=Path)
    args = parser.parse_args()
    image = Program(args.game/"SiglusEngine_Steam.exe")
    functions = (0x4442f3, 0x6ddb40, 0x6ddbd0, 0x597940, 0x5979b0)
    lines = ['#include "abi.h"']
    for addr in functions:
        image.read_function(addr, lambda pc: pc in functions)
        slow = emit_function(image, addr, functions, lift=False)
        if addr==0x597940:
            lines.append(slow)
            continue
        fast = emit_function(image, addr, functions)
        if slow == fast:
            raise RuntimeError(f"Missing lifted loop at {addr:x}")
        lines.extend((slow.replace(name(addr), f"slow_{addr:x}"), fast))
    OUT.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(dir=OUT) as temp:
        root = Path(temp)
        source = root/"compare.c"
        source.write_text("\n".join([*lines, codec_tests(), HARNESS]), encoding="utf8")
        binary = root/("compare.exe" if os.name == "nt" else "compare")
        env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(OUT/"zig-cache"), ZIG_LOCAL_CACHE_DIR=str(root/"cache"))
        subprocess.run([toolchain(), "cc", "-O1", "-fno-strict-aliasing", "-fwrapv", "-std=c11",
                        "-fno-sanitize=all", "-I", SOURCE, source, "-o", binary], env=env, check=True)
        subprocess.run([binary], check=True)


if __name__ == "__main__":
    main()
