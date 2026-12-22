"""Ahead-of-time C emission for the verified, locally supplied x86 image.

The compiler resolves control flow at build time. Nothing in the target
program reads or interprets x86 instructions. Each guest function becomes
an ordinary compiled C function, with direct calls and local branch labels.
"""

import argparse
from functools import lru_cache
from pathlib import Path
import re

from codepages import codepage_tables
from program import Program, START, STOP, TABLE, DISPATCH

SIZES = {"byte": 8, "word": 16, "dword": 32, "qword": 64, "xmmword": 128}
ACCESS = {8: "B", 16: "W", 32: "D", 64: "Q", 128: "X"}
REGISTERS = {}
for word in ("ax", "bx", "cx", "dx", "si", "di", "bp", "sp"):
    REGISTERS["e" + word] = (f"r->e{word}.u", 32)
    REGISTERS[word] = (f"r->e{word}.w", 16)
    if word.endswith("x"):
        REGISTERS[word[0] + "l"] = (f"r->e{word}.lo", 8)
        REGISTERS[word[0] + "h"] = (f"r->e{word}.hi", 8)

REG = re.compile(r"\be(?:[abcd]x|si|di|bp|sp)\b")
CONDITION = {
    "e": "r->zf", "ne": "!r->zf", "o": "r->of", "no": "!r->of",
    "s": "r->sf", "ns": "!r->sf", "p": "r->pf", "np": "!r->pf",
    "b": "r->cf", "ae": "!r->cf", "be": "r->cf || r->zf", "a": "!r->cf && !r->zf",
    "l": "r->sf != r->of", "ge": "r->sf == r->of",
    "le": "r->zf || r->sf != r->of", "g": "!r->zf && r->sf == r->of",
}
EAX, EBX, ECX, EDX, ESI, EDI, ESP, EBP = (REGISTERS["e"+word][0] for word in
                                          ("ax","bx","cx","dx","si","di","sp","bp"))

@lru_cache(None)
def effective_address(operand):
    expression = operand[operand.index("[")+1:-1]
    expression = REG.sub(lambda m: REGISTERS[m[0]][0], expression)
    if "fs:" in operand:
        expression = "r->teb + " + expression
    return expression

@lru_cache(None)
def value(operand):
    if operand in REGISTERS:
        return REGISTERS[operand]
    if "[" in operand:
        addr = effective_address(operand)
        if " ptr " not in operand:
            return addr, 32
        bits = SIZES[operand.split()[0]]
        return f"{ACCESS[bits]}({addr})", bits
    if operand.startswith("mm"):
        return f"r->mm[{operand[2:]}]", 64
    if operand.startswith("xmm"):
        return f"r->xmm[{operand[3:]}]", 128
    if operand.startswith("st("):
        return f"r->st[{operand[3]}]", 80
    return f"0x{int(operand,0)&0xffffffff:x}u",32

def floating(op, operands, a, width):
    if op in ("fnstsw", "fnstcw"):
        return f"{a} = r->{'sw' if op=='fnstsw' else 'cw'};"
    if op == "fldcw":
        return f"r->cw = {a};"
    if op == "fistp":
        return f"{a} = fp_integer(r,{width}); fp_pop(r);"
    if op.startswith("fi"):
        a = f"(I{width}){a}"
    elif width in (32,64) and a:
        a = ("F" if width==32 else "G")+a[1:]
    top = "r->st[0]"
    if op in ("fld", "fild"):
        return f"fp_push(r, {a});"
    if op in ("fst", "fstp"):
        return f"{a} = {top};" + (" fp_pop(r);" if op == "fstp" else "")
    if op in ("fcom","fcomp","fucomp","fucompp","fcompp"):
        return f"fp_compare(r,{top},{a or 'r->st[1]'});" + " fp_pop(r);" * (len(op)-len(op.rstrip("p")))
    if op in ("fsin","fcos","fsincos","fptan"):
        # For large finite arguments the linked CRT checks C2, reduces
        # the original argument with FPREM1 and retries the instruction.
        evaluate = {
            "fsin": f"{top}=sinl(z);", "fcos": f"{top}=cosl(z);",
            "fsincos": f"{top}=sinl(z); fp_push(r,cosl(z));",
            "fptan": f"{top}=tanl(z); fp_push(r,1);",
        }[op]
        return (f"{{ long double z={top}; if (isfinite(z) && fabsl(z)>=0x1p63L) r->sw|=0x400;"
                f" else {{ r->sw&=~0x400; {evaluate} }} }}")
    cases = {
        "fldz": "fp_push(r,0);", "fld1": "fp_push(r,1);",
        "fldpi": "fp_push(r,0xc90fdaa22168c235p-62L);",
        "fldl2e": "fp_push(r,0xb8aa3b295c17f0bcp-63L);",
        "fldlg2": "fp_push(r,0x9a209a84fbcff799p-65L);",
        "fnclex": "r->sw &= 0x7f00;",
        "ftst": f"fp_compare(r,{top},0);",
        "frndint": f"{{ long double x=fp_round(r,{top}); if (isfinite(x) && x!={top}) r->sw|=0x20; {top}=x; }}",
        "f2xm1": f"{top}=expm1l({top}*0.693147180559945309417232121458176568L);",
        # The linked trigonometric routines retry FPREM1 while C2 is set.
        # An incomplete reduction removes 32 to 63 quotient bits.
        "fprem1": """{
            long double x=r->st[0], y=r->st[1];
            if (!isfinite(x) || !isfinite(y) || y==0) fail(0,"Unexpected trig reduction operand");
            int d=x==0?0:ilogbl(x)-ilogbl(y);
            if (d>=64) {
                r->st[0]=fmodl(x,scalbnl(y,d-(32+d%32)));
                r->sw|=0x400;
            } else {
                int q=0;
                r->st[0]=remquol(x,y,&q);
                unsigned bits=q<0?0u-(unsigned)q:(unsigned)q;
                r->sw=(r->sw&~0x4700) | ((bits&4)<<6) | ((bits&2)<<13) | ((bits&1)<<9);
            }
        }""",
        "fxam": "fp_examine(r);",
        "fldln2": "fp_push(r,0.693147180559945309417232121458176568L);",
        "fxch": f"{{ long double t={top}; {top}={a}; {a}=t; }}",
        "fchs": f"{top} = -{top};", "fabs": f"{top}=fabsl({top});",
        "fsqrt": f"{top}=sqrtl({top});",
        "fpatan": f"r->st[1]=atan2l(r->st[1],{top}); fp_pop(r);",
        "fyl2x": f"r->st[1]*=log2l({top}); fp_pop(r);",
    }
    if op in cases:
        return cases[op]
    pop = op.endswith("p")
    reverse = op.rstrip("p").endswith("r")
    operator = {"add":"+","mul":"*","sub":"-","div":"/"}[op.lstrip("fi").rstrip("rp")]
    dest, src = (a,top) if pop else (top,a)
    if len(operands)==2:
        dest,src = (value(x)[0] for x in operands)
    x,y = (src,dest) if reverse else (dest,src)
    return f"{dest}=fp_result(r,{x} {operator} {y});" + (" fp_pop(r);" if pop else "")

def mmx(op, operands, a, b, width, width_b):
    if op == "movd":
        return f"{a}.q[0]={b};" if operands[0].startswith("mm") else f"{a}={b}.u[0];"
    if op == "movq":
        left = a+".q[0]" if operands[0].startswith("mm") else a
        right = b+".q[0]" if operands[1].startswith("mm") else b
        return f"{left}={right};"
    if "[" in operands[1]:
        b = f"((Vector){{.q={{{b}}}}})"
    if op in ("pxor","pand","por","pandn"):
        sym = {"pxor":"^","pand":"&","por":"|","pandn":"&"}[op]
        return f"{a}.q[0]={'~' if op=='pandn' else ''}{a}.q[0]{sym}{b}.q[0];"
    if op.startswith("punpck"):
        field,count = {"w":("b",8),"d":("w",4),"q":("u",2)}[op[-1]]
        start = count//2 if "h" in op else 0
        values = ",".join(f"{v}.{field}[{k}]" for k in range(start,start+count//2) for v in (a,b))
        return f"{a}=(Vector){{.{field}={{{values}}}}};"
    if op.startswith("pack"):
        src,field,count,cast,limits = {
            "packssdw":("u","w",2,"I32","-32768,32767"),
            "packsswb":("w","b",4,"I16","-128,127"),
            "packuswb":("w","b",4,"I16","0,255"),
        }[op]
        expressions = [f"bound(({cast}){v}.{src}[{i}],{limits})" for v in (a,b) for i in range(count)]
        return f"{a}=(Vector){{.{field}={{{','.join(expressions)}}}}};"
    if op == "pmaddwd":
        pairs = [f"(U32)((I16){a}.w[{i}]*(I16){b}.w[{i}])" for i in range(4)]
        return f"{a}=(Vector){{.u={{{pairs[0]}+{pairs[1]},{pairs[2]}+{pairs[3]}}}}};"
    field,count,bits = {"b":("b",8,8),"w":("w",4,16),"d":("u",2,32),"q":("q",1,64)}[op[-1]]
    x,y = f"{a}.{field}[i]", f"{b}.{field}[i]"
    if op.startswith(("psll","psra","psrl")):
        n = int(operands[1],0)
        assert n < bits
        if op.startswith("psra"):
            result = f"(I{bits}){x}>>{b}"
        else:
            result = f"{x}{'<<' if op.startswith('psll') else '>>'}{b}"
    elif op.startswith("pcmp"):
        result = f"-((I{bits}){x}{'==' if op.startswith('pcmpeq') else '>'}(I{bits}){y})"
    elif op.startswith("pmul"):
        result = f"(U32){x}*{y}" if op=="pmullw" else f"((I16){x}*(I16){y})>>16"
    else:
        assert op.startswith(("padd","psub"))
        sig = "+" if op.startswith("padd") else "-"
        if op.endswith("sw"):
            result = f"bound((I16){x}{sig}(I16){y},-32768,32767)"
        elif op.endswith("usb"):
            result = f"bound({x}{sig}{y},0,255)"
        else:
            result = f"{x}{sig}{y}"
    return f"for(int i=0;i<{count};++i) {x}={result};"

def vector(op, operands, a, b, c, width, width_b):
    if op == "pextrw":
        return f"{a}={b}.w[{c}];"
    if op == "pinsrw":
        return f"{a}.w[{c}]={b};"
    if op in ("psrlq","psllq"):
        count = b+".q[0]" if width_b==128 else b
        symbol = ">>" if op=="psrlq" else "<<"
        return f"{{ U64 n={count}; for(int i=0;i<2;i++) {a}.q[i]=n<64?{a}.q[i]{symbol}n:0; }}"
    if op in ("orpd","andnpd","psubq","paddq"):
        prefix="~" if op=="andnpd" else ""
        sym={"orpd":"|","andnpd":"&","psubq":"-","paddq":"+"}[op]
        return f"for(int i=0;i<2;i++) {a}.q[i]={prefix}{a}.q[i]{sym}{b}.q[i];"
    if op=="movmskpd":
        return f"{a}=({b}.q[0]>>63) | (({b}.q[1]>>63)<<1);"
    if op=="pcmpgtd":
        return f"for(int i=0;i<4;i++) {a}.u[i]=-((I32){a}.u[i]>(I32){b}.u[i]);"
    if op=="pmaxsd":
        return f"for(int i=0;i<4;i++) if ((I32){a}.u[i]<(I32){b}.u[i]) {a}.u[i]={b}.u[i];"
    if op=="pabsd":
        return f"for(int i=0;i<4;i++) {{ U32 x={b}.u[i]; {a}.u[i]=x>>31?0u-x:x; }}"
    if op == "pcmpeqd":
        return f"for(int i=0;i<4;i++) {a}.u[i]=-({a}.u[i]=={b}.u[i]);"
    if op in ("cmpeqsd","cmpltsd","cmpltpd","cmpnlepd"):
        sym={"cmpeqsd":"==","cmpltsd":"<","cmpltpd":"<","cmpnlepd":"<="}[op]
        other = f"{b}.d[i]" if width_b==128 else "G"+b[1:]
        count=1 if op.endswith("sd") else 2
        invert="!" if op=="cmpnlepd" else ""
        return f"for(int i=0;i<{count};i++) {a}.q[i]=-({invert}({a}.d[i]{sym}{other}));"
    if op=="cvtsi2sd":
        return f"{a}.d[0]=(I32){b};"
    if op in ("cvtsd2si","sqrtsd"):
        src=f"{b}.d[0]" if width_b==128 else "G"+b[1:]
        if op=="cvtsd2si":
            return f"{a}=truncate_i32(nearbyint({src}));"
        return f"{a}.d[0]=sqrt({src});"
    if op=="unpckhpd":
        return f"{a}=(Vector){{.q={{{a}.q[1],{b}.q[1]}}}};"
    if op=="shufpd":
        order=int(operands[2],0)
        return f"{a}=(Vector){{.q={{{a}.q[{order&1}],{b}.q[{(order>>1)&1}]}}}};"
    if op in ("movlps","movhps"):
        lane=op=="movhps"
        if width==128:
            return f"{a}.q[{int(lane)}]={b};"
        return f"{a}={b}.q[{int(lane)}];"
    if op in ("movlhps","movhlps"):
        return f"{a}.q[{int(op=='movlhps')}]={b}.q[{int(op=='movhlps')}];"
    if op in ("orps","andps","andnps","pand","por"):
        prefix="~" if op=="andnps" else ""
        sym="|" if op in ("por","orps") else "&"
        return f"for(int i=0;i<2;++i) {a}.q[i]={prefix}{a}.q[i]{sym}{b}.q[i];"
    if op in ("cmpneqps","pcmpeqw"):
        count=4 if op=="cmpneqps" else 8
        x,y,sym=("u","s","!=") if count==4 else ("w","w","==")
        return f"for(int i=0;i<{count};++i) {a}.{x}[i]=-({a}.{y}[i]{sym}{b}.{y}[i]);"
    if op=="cvtpi2ps":
        v=b if operands[1].startswith("mm") else f"((Vector){{.q={{{b}}}}})"
        return f"for(int i=0;i<2;++i) {a}.s[i]=(I32){v}.u[i];"
    if op=="unpckhps":
        return f"{a}=(Vector){{.u={{{a}.u[2],{b}.u[2],{a}.u[3],{b}.u[3]}}}};"
    if op in ("punpcklwd","punpckhwd"):
        start=0 if op=="punpcklwd" else 4
        vals = ",".join(f"{v}.w[{i}]" for i in range(start,start+4) for v in (a,b))
        return f"{a}=(Vector){{.w={{{vals}}}}};"
    if op=="pslld":
        count = b+".q[0]" if width_b==128 else b
        return f"{{ U64 n={count}; for(int i=0;i<4;++i) {a}.u[i]=n<32?{a}.u[i]<<n:0; }}"
    if op in ("rcpss","rsqrtss","rcpps"):
        count=4 if op=="rcpps" else 1
        source=f"{b}.s[i]" if width_b==128 else f"F({effective_address(operands[1])})"
        return f"for(int i=0;i<{count};++i) {a}.s[i]=reciprocal({source},{int(op=='rsqrtss')});"
    if op in ("addps","mulps","subps"):
        sym={"addps":"+","mulps":"*","subps":"-"}[op]
        return f"for(int i=0;i<4;++i) {a}.s[i]{sym}={b}.s[i];"
    if op=="xorpd":
        op = "xorps"
    if op in ("pmovsxwd","pmovzxwd"):
        cast = "I16" if op=="pmovsxwd" else "U16"
        return f"for(int i=3;i>=0;--i) {a}.u[i]=({cast}){b}.w[i];"
    if op=="psrad":
        return f"{{ U64 n={b}.q[0]; for(int i=0;i<4;++i) {a}.u[i]=(I32){a}.u[i]>>(n>31?31:n); }}"
    if op=="paddb":
        return f"for(int i=0;i<16;++i) {a}.b[i]+={b}.b[i];"
    if op=="shufps":
        order = int(operands[2],0)
        vals = ",".join(f"{v}.u[{(order>>(2*i))&3}]" for i,v in enumerate((a,a,b,b)))
        return f"{a}=(Vector){{.u={{{vals}}}}};"
    if op in ("movdqu","movdqa","movups","movaps","movapd","movupd"):
        return f"{a}={b};"
    if op in ("movd","movq","movsd","movss","movlpd"):
        field = "u[0]" if op in ("movd","movss") else "q[0]"
        if width == 128:
            if width_b == 128:
                if op == "movq":
                    return f"{a}=(Vector){{.q={{{b}.q[0],0}}}};"
                return f"{a}.{field}={b}.{field};"
            if op == "movlpd":
                return f"{a}.q[0]={b};"
            return f"{a}=(Vector){{.{field}={b}}};"
        return f"{a}={b}.{field};"
    if op in ("xorps","pxor","andpd","pandn","paddd","psubd","psubb","pmulld"):
        field, count, sym = {
            "xorps":("q",2,"^"), "pxor":("q",2,"^"), "andpd":("q",2,"&"),
            "pandn":("q",2,"&"), "paddd":("u",4,"+"), "psubd":("u",4,"-"),
            "psubb":("b",16,"-"), "pmulld":("u",4,"*"),
        }[op]
        x = f"{a}.{field}[i]"
        neg = "~" if op == "pandn" else ""
        return f"for(int i=0;i<{count};++i) {x}={neg}{x}{sym}{b}.{field}[i];"
    if op in ("unpcklps", "punpckldq", "unpcklpd"):
        if op == "unpcklpd":
            return f"{a}.q[1]={b}.q[0];"
        return f"{a}=(Vector){{.u={{{a}.u[0],{b}.u[0],{a}.u[1],{b}.u[1]}}}};"
    if op == "psrldq":
        count = min(16,int(operands[1],0))
        return f"memmove({a}.b,{a}.b+{count},{16-count}); memset({a}.b+{16-count},0,{count});"
    if op == "pshufd":
        order = int(operands[2],0)
        vals = ",".join(f"{b}.u[{(order>>(2*i))&3}]" for i in range(4))
        return f"{a}=(Vector){{.u={{{vals}}}}};"
    if op in ("cvtdq2pd","cvtdq2ps","cvtps2pd","cvtpd2ps","cvttpd2dq"):
        field, count, src, cast = {
            "cvtdq2pd":("d",2,"u","(I32)"), "cvtdq2ps":("s",4,"u","(I32)"),
            "cvtps2pd":("d",2,"s",""), "cvtpd2ps":("s",2,"d",""),
            "cvttpd2dq":("u",2,"d","truncate_i32"),
        }[op]
        x = b if width_b == 128 else f"((Vector){{.q={{{b}}}}})"
        vals = ",".join(f"{cast}({x}.{src}[{i}])" for i in range(count))
        return f"{a}=(Vector){{.{field}={{{vals}}}}};"
    double = op[-1]=="d" or op in ("cvttsd2si","cvtsd2ss")
    if op=="cvtss2sd":
        double = False
    field = "d" if double else "s"
    src = f"{b}.{field}[0]" if width_b == 128 else ("G" if double else "F")+b[1:]
    if op in ("cvttsd2si","cvttss2si"):
        return f"{a} = truncate_i32({src});"
    if op in ("cvtsd2ss","cvtss2sd"):
        return f"{a}.{'s' if double else 'd'}[0]={src};"
    if "comis" in op:
        return f"vector_compare(r,{a}.{field}[0],{src});"
    sym = {"add":"+","sub":"-","mul":"*","div":"/"}[op[:3]]
    if op.endswith("pd"):
        return f"for(int i=0;i<2;++i) {a}.d[i]{sym}={b}.d[i];"
    return f"{a}.{field}[0]{sym}={src};"

def string_op(op):
    repeat, _, kind = op.rpartition(" ")
    step = {"b":1, "w":2, "d":4}[op[-1]]
    acc = {1:"r->eax.lo",2:"r->eax.w",4:EAX}[step]
    mem = ACCESS[step*8]
    src, dst = f"{mem}({ESI})", f"{mem}({EDI})"
    code = {"movs":f"{dst}={src};", "stos":f"{dst}={acc};", "lods":f"{acc}={src};",
            "cmps":f"arithmetic(r,{src},{dst},{step*8},1,0,0);"}[kind[:-1]]
    if not kind.startswith("stos"):
        code += f" {ESI} += r->df ? -{step} : {step};"
    if not kind.startswith("lods"):
        code += f" {EDI} += r->df ? -{step} : {step};"
    if repeat:
        stop = " if (!r->zf) break;" if repeat == "repe" else ""
        code = f"while({ECX}) {{ {code} --{ECX};{stop} }}"
    return code

@lru_cache(maxsize=75000)
def instruction(op, raw):
    if op=="xlatb":
        return "r->eax.lo=B(r->ebx.u+r->eax.lo);"
    if raw.startswith("xword ptr ") and op in ("fld","fstp"):
        addr = effective_address(raw)
        if op=="fld":
            return f"fp_push(r,fp_load80({addr}));"
        return f"fp_store80({addr},r->st[0]); fp_pop(r);"
    operands = raw.split(", ") if raw else []
    (a, width), (b, width_b), (c, _) = [value(x) for x in operands] + [("",0)]*(3-len(operands))
    if op=="mov":
        return f"{a}={b};"
    if op=="lea":
        return f"{a}={effective_address(operands[1])};"
    if op=="push":
        return f"push(r,{a});"
    if op=="pop":
        return f"{a}=pop(r);"
    if op in ("add","sub","adc","sbb","cmp","inc","dec","neg"):
        sub = int(op in ("sub","sbb","cmp","dec","neg"))
        carry = "r->cf" if op in ("adc","sbb") else "0"
        keep = int(op in ("inc","dec"))
        x,y = ("0",a) if op=="neg" else (a,b or "1")
        store = "" if op=="cmp" else a+"="
        return f"{store}arithmetic(r,{x},{y},{width},{sub},{carry},{keep});"
    if op in ("xor","and","or","test"):
        symbol = {"xor":"^","and":"&","or":"|","test":"&"}[op]
        store = "" if op=="test" else a+"="
        return f"{store}logic(r,{a}{symbol}{b},{width});"
    if op=="not":
        return f"{a}=~{a};"
    if op in ("movzx","movsx"):
        return f"{a}=({'I' if op=='movsx' else 'U'}{width_b}){b};"
    if op.startswith("cmov"):
        return f"if ({CONDITION[op[4:]]}) {a}={b};"
    if op.startswith("set"):
        return f"{a}=({CONDITION[op[3:]]});"
    if op in ("shl","sar","shr"):
        return f"{a}=shift(r,{a},{b},{width},{int(op=='shl')},{int(op=='sar')});"
    if op in ("shld","shrd"):
        assert width == 32
        return f"{a}=double_shift(r,{a},{b},{c},{int(op=='shld')});"
    if op in ("rol","ror","rcr"):
        return f"{a}=rotate(r,{a},{b},{width},{int(op=='rol')},{int(op=='rcr')});"
    if op=="bts":
        return f"{{ U32 t=1u<<({b}&31); r->cf=({a}&t)!=0; {a}|=t; }}"
    if op=="imul" and b:
        x,y = (b,c) if c else (a,b)
        return f"{a}=product(r,(I64)(I{width}){x}*(I{width}){y},{width});"
    if op=="imul" and width==8:
        return f"{{ I16 v=(I8)r->eax.lo*(I8){a}; r->eax.w=v; r->cf=r->of=(v!=(I8)v); }}"
    if op in ("mul","imul"):
        assert width==32
        k = "I" if op=="imul" else "U"
        fail = "z!=(I32)z" if op=="imul" else "z>UINT32_MAX"
        return (f"{{ {k}64 z=({k}64)({k}32){a}*({k}32){EAX}; {EDX}=(U32)((U64)z>>32); "
                f"{EAX}=(U32)z; r->cf=r->of=({fail}); }}")
    if op in ("div","idiv"):
        assert width==32
        k = "I" if op=="idiv" else "U"
        invalid = "!y || (x==INT64_MIN && y==-1)" if op=="idiv" else "!y"
        overflow = "q<INT32_MIN || q>INT32_MAX" if op=="idiv" else "q>UINT32_MAX"
        return (f"{{ {k}64 x=({k}64)(((U64){EDX}<<32)|{EAX}), y=({k}32){a}; "
                f"if({invalid}) fail(0,\"Invalid division\"); {k}64 q=x/y; "
                f"if({overflow}) fail(0,\"Division overflow\"); "
                f"{EAX}=(U32)q; {EDX}=(U32)(x%y); }}")
    if op=="xchg":
        return f"{{ U32 t={a}; {a}={b}; {b}=t; }}"
    if op=="lock xadd":
        return f"{{ U32 t={a}; {a}=arithmetic(r,t,{b},{width},0,0,0); {b}=t; }}"
    if op=="lock cmpxchg":
        return f"if(!arithmetic(r,{EAX},{a},32,1,0,0)) {a}={b}; else {EAX}={a};"
    if op=="pmovmskb":
        count = 16 if width_b==128 else 8
        return f"{a}=0; for(int i=0;i<{count};++i) {a}|=((U32){b}.b[i]>>7)<<i;"
    if op=="pmaxsw":
        count=8 if width==128 else 4
        if width==64 and "[" in operands[1]:
            b=f"((Vector){{.q={{{b}}}}})"
        return f"for(int i=0;i<{count};++i) if ((I16){a}.w[i]<(I16){b}.w[i]) {a}.w[i]={b}.w[i];"
    if op=="wait":
        return ";"
    if op=="sahf":
        return "set_status(r,(status_word(r)&~255u)|r->eax.hi);"
    if op=="stmxcsr":
        return f"{a}=0x1f80;"
    if op=="fscale":
        return "r->st[0]=scalbnl(r->st[0],(int)r->st[1]);"
    if op=="fucom":
        return f"fp_compare(r,r->st[0],{a});"
    if op=="ffree":
        return f"{a}=NAN;"
    if op=="femms":
        return "r->sw &= ~0x3800;"
    if op.startswith("pf") or op in ("pi2fd","pswapd"):
        # These are the retired AMD 3DNow! fast paths. They cannot be
        # selected on the tested CPUs. Never approximate their results.
        return 'fail(0,"Unexpected 3DNow! path");'
    if op.startswith("f"):
        return floating(op, operands, a, width)
    if "mm" in raw and "xmm" not in raw:
        return mmx(op,operands,a,b,width,width_b)
    if "xmm" in raw or op.startswith("cvtt"):
        return vector(op, operands, a,b,c,width,width_b)
    if op.startswith(("rep ","repe ","movs","stos","lods","cmps")):
        return string_op(op)
    fixed = {
        "nop":";", "emms":"r->sw &= ~0x3800;",
        "std":"r->df=true;", "cld":"r->df=false;",
        "cdq":f"{EDX}=(U32)((I32){EAX}>>31);", "cwde":f"{EAX}=(I16){EAX};",
        "leave":f"{ESP}={EBP}; {EBP}=pop(r);",
        "lahf":"r->eax.hi=(U8)status_word(r);",
        "pushfd":"push(r,status_word(r));", "popfd":"set_status(r,pop(r));",
        "cpuid":"cpu_info(r);",
        "pushal":"{ U32 sp=r->esp.u; "+" ".join(f"push(r,{reg});" for reg in
                  (EAX,ECX,EDX,EBX,"sp",EBP,ESI,EDI))+" }",
        "popal":" ".join(f"{reg}=pop(r);" if reg else "pop(r);" for reg in
                         (EDI,ESI,EBP,None,EBX,EDX,ECX,EAX)),
    }
    return fixed[op]

# Track the x86 arithmetic flags across both successors of a branch. At
# calls, indirect transfers, exits and instructions not classified here,
# assume all flags are read. No script or runtime profile enters this pass.
CF, PF, AF, ZF, SF, OF = 1, 2, 4, 8, 16, 32
ALL_FLAGS = CF | PF | AF | ZF | SF | OF
FLAG_NAMES = dict(cf=CF, pf=PF, af=AF, zf=ZF, sf=SF, of=OF)
READS = {key: sum(bit for name, bit in FLAG_NAMES.items() if "r->"+name in expr)
         for key, expr in CONDITION.items()}


def required_flags(code):
    flow = []
    for pc in sorted(code, reverse=True):
        size, op, raw = code[pc]
        reads = writes = 0
        if op in ("add", "sub", "neg", "cmp", "adc", "sbb"):
            reads = CF if op in ("adc", "sbb") else 0
            writes = ALL_FLAGS
        elif op in ("inc", "dec"):
            writes = ALL_FLAGS ^ CF
        elif op in ("and", "or", "xor", "test"):
            writes = ALL_FLAGS ^ AF
        elif op.startswith("cmov"):
            reads = READS[op[4:]]
        elif op.startswith("set"):
            reads = READS[op[3:]]
        elif op.startswith("j") and op != "jmp":
            reads = READS[op[1:]]
        elif op not in ("mov", "movzx", "movsx", "lea", "not", "cdq", "push",
                         "pop", "xchg", "leave", "nop", "jmp", "loop"):
            continue
        branch = op.startswith("j") or op == "loop"
        target = int(raw, 16) if branch and raw.startswith("0x") else None
        following = target if op == "jmp" else pc+size
        flow.append((pc, following, target, reads, writes))

    # Propagate reads backwards to a fixed point, including back edges.
    # Unknown instructions and exits remain outside the map and read all
    # flags. A loop with no writes must propagate only its actual uses.
    live = {row[0]: 0 for row in flow}
    required = {}
    changing = True
    while changing:
        changing = False
        for pc, following, target, reads, writes in flow:
            out = live.get(following, ALL_FLAGS)
            if target is not None:
                out |= live.get(target, ALL_FLAGS)
            before = reads | (out & ~writes)
            if writes:
                required[pc] = out & writes
            if before != live[pc]:
                live[pc] = before
                changing = True
    return required


def emit_arithmetic(op, raw, used):
    if not used and op in ("inc", "dec", "add", "sub", "or", "and", "xor", "neg"):
        words = raw.split(", ")
        dest = value(words[0])[0]
        if op == "neg":
            return f"{dest}=0u-{dest};"
        arg = value(words[1])[0] if len(words)>1 else "1u"
        symbol = {"inc":"+", "dec":"-", "add":"+", "sub":"-", "or":"|", "and":"&", "xor":"^"}[op]
        return f"{dest}{symbol}={arg};"
    if op in ("cmp", "test") and not (used & ~(CF | ZF)):
        (x, bits), (y, _) = map(value, raw.split(", "))
        if not used:
            # Preserve address checks even when every flag is overwritten.
            return f"(void)({x}); (void)({y});"
        if op == "test" and used == ZF:
            return f"r->zf=((U{bits})({x}&{y})==0);"
        if op == "cmp":
            code = f"{{ U32 a=(U{bits}){x}, b=(U{bits}){y};"
            if used & CF:
                code += " r->cf=a<b;"
            if used & ZF:
                code += " r->zf=a==b;"
            return code+" }"
    return instruction(op, raw)


def name(address):
    return f"fn_{address:x}"

def call(address, functions):
    if address in functions:
        return f"{name(address)}(r);"
    return f"platform(r,0x{address:x});"

# Keep the original initialization basic blocks between host-owned boundaries.
# The rest of the same functions are also compiled in full. Every exit out of
# a region except its declared continuation is a startup failure.
STARTUP = {
    0x629add: 0x629f69,  # Default execution state, including command-line overrides.
    0x62a029: 0x62a0a1,  # Hardware and timing preferences from the empty profile.
    0x62aa2c: 0x62aaae,  # Client sizing and D3D setup.
    0x62aae6: 0x62af44,  # Scene, operand stacks, variables, banks, system defaults.
    0x62af95: 0x62afa9,  # Auxiliary controllers.
}

# Hot data operations in the hash-pinned executable. Keep the surrounding
# native functions, including the instructions that establish live flags.
# These carry no game-script assumptions. test_loops.py compares all ABI
# bytes and the entire test data region against ordinary code generation.
def lift_loops(address, output):
    if address == 0x4442f3:
        # Advance across mismatching non-null names. On the loop edge,
        # EAX, ECX and the flags are overwritten before being read. ESI
        # is loaded for the next string or popped. DL can survive a null
        # entry. Leave the last iteration, including misses, to the image.
        output[0x444315] = """
{
    U32 sp=r->ebp.u, table=r->ebx.u;
    while (D(sp-4)+1 < D(table+0xa0)) {
        U32 name=D(r->edi.u)+D(table+0x20), key=D(sp+12);
        if (!D(name) || !key) break;
        name+=4;
        while (B(name) && B(name)==B(key)) { ++name; ++key; }
        if (B(name)==B(key)) break;
        r->edx.lo=B(name);
        ++D(sp-4);
        r->edi.u+=0xb4;
    }
}
""" + output[0x444315]
    if address == 0x6ddb40:
        # CLD precedes the loop. LZ backreferences use forward byte copies
        # even when ranges overlap. Preserve the compressed cursor, mask,
        # remaining bits, ECX and the exit CMP. The epilogue reloads EAX,
        # EBX, ESI and EDI, including the exact input position on the stack.
        for pc in list(output):
            if 0x6ddb84 < pc < 0x6ddbbc:
                del output[pc]
        output[0x6ddb84] = """
{
    U32 from=r->esi.u, to=r->edi.u;
    U8 mask=0, left=0;
    while ((I32)to < (I32)D(r->ebp.u-8)) {
        if (!left) { mask=B(from); ++from; left=8; }
        if (mask&1) {
            B(to)=B(from);
            ++from; ++to;
        } else {
            U32 pair=W(from), n=(pair&15)+2, src=to-(pair>>4);
            from+=2;
            U8 *input=address(src,n), *output=address(to,n);
            for (U32 i=0;i<n;++i) output[i]=input[i];
            to+=n;
            r->ecx.u=0;
        }
        mask>>=1;
        --left;
    }
    r->esi.u=from;
    r->edi.u=to;
    r->edx.u=mask | ((U32)left<<8);
}
""" + output[0x6ddb84]
    if address == 0x6ddbd0:
        # The pixel decoder consumes three literal bytes or copies whole
        # words forward. Unlike the byte decoder it exits only on equality.
        # Keep the original final CMP and the loads from the saved stack.
        for pc in list(output):
            if 0x6ddc14 < pc < 0x6ddc52:
                del output[pc]
        output[0x6ddc11] = """
{
    U32 from=r->esi.u, to=r->edi.u;
    U8 mask=0, left=0;
    while (to!=D(r->ebp.u-4)) {
        if (!left) { mask=B(from); ++from; left=8; }
        if (mask&1) {
            W(to)=W(from);
            B(to+2)=B(from+2);
            B(to+3)=255;
            from+=3; to+=4;
        } else {
            U32 pair=W(from), src=to-4*(pair>>4), n=(pair&15)+1;
            from+=2;
            for (U32 i=0;i<n;++i) { D(to)=D(src); to+=4; src+=4; }
            r->ecx.u=0;
        }
        mask>>=1;
        --left;
    }
    r->esi.u=from;
    r->edi.u=to;
    r->edx.u=mask | ((U32)left<<8);
}
""" + output[0x6ddc11]
    if address == 0x5979b0:
        # In-place byte vector growth. EAX already holds the extra count.
        # The reserve call and memset leave four words in the caller's
        # stack below ESP. Preserve them and the final ADD, including flags.
        # An alias with the call's scratch area needs the original loads.
        output[0x5979d0] = """
{
    U32 sp=r->esp.u, vec=r->ecx.u, next=r->edx.u, extra=r->eax.u;
    if (sp>=0x1010 && (vec>=sp+4 || vec+12<=sp-16)) {
        U32 limit=D(vec+8);
        if (next<=limit && extra<=limit-next) {
            D(sp-16)=r->edi.u;
            D(sp-12)=0x5979e7;
            D(sp-8)=next;
            D(sp-4)=0;
            memset(address(next,extra),0,extra);
            r->ecx.u=next;
            r->edx.u=limit;
            r->eax.u=D(vec);
            r->esp.u=sp+4;
            goto L5979ec;
        }
    }
}
""" + output[0x5979d0]


def emit_function(p, address, functions, region=None, *, lift=True):
    code = p.functions[address]
    entry = address
    if region:
        entry, limit = region
        assert entry in code and limit in code
        code = {pc: row for pc,row in code.items() if entry <= pc < limit}
    needed = required_flags(code)
    labels = set()
    output = {}
    def jump(target):
        if region and entry == 0x640f31 and target == entry:
            return "return;"
        if region and target == limit and entry != 0x640f31:
            return "return;"
        if region and target not in code:
            return f'fail(0x{target:x},"Original engine exited the active region");'
        if target in code:
            labels.add(target)
            return f"goto L{target:x};"
        return "{ "+call(target,functions)+" return; }"

    for pc,(size,op,raw) in sorted(code.items()):
        next_pc = pc+size
        try:
            if op=="call":
                if raw.startswith("0x"):
                    stmt = call(int(raw,16),functions)
                    statement = f"push(r,0x{next_pc:x}); {stmt}"
                else:
                    expr = value(raw)[0]
                    statement = f"{{ U32 fn={expr}; push(r,0x{next_pc:x}); indirect(r,fn); }}"
            elif op=="jmp":
                if raw.startswith("0x"):
                    statement = jump(int(raw,16))
                elif TABLE.fullmatch(raw):
                    table = p.targets(pc,raw)
                    statement = f"switch({value(raw)[0]}) {{ " + " ".join(
                        f"case 0x{x:x}: {jump(x)}" for x in sorted(set(table))
                    ) + f' default: fail(0x{pc:x},"Invalid switch target"); }}'
                else:
                    statement = f"indirect(r,{value(raw)[0]}); return;"
            elif op in ("ret","repz ret"):
                statement = f"{ESP}+={4+int(raw or '0',0)}; return;"
            elif op.startswith("j") or op=="loop":
                check = f"--{ECX}" if op=="loop" else CONDITION[op[1:]]
                statement = f"if ({check}) " + jump(int(raw,16))
            elif op in STOP:
                statement = f'fail(0x{pc:x},"Native trap: {op}");'
            else:
                statement = emit_arithmetic(op,raw,needed.get(pc,ALL_FLAGS))
            if pc==0x673c90:
                assert address==DISPATCH and op=="inc" and raw=="dword ptr [esi + 0x60]"
                statement = "if (inspect_enabled) inspect_instruction(r->esi.u); " + statement
            # The original mixer thread yields after Sleep(20). Keep the
            # saved ABI and continue after that same call on its next tick.
            if pc==0x6dfc94:
                assert op=="call" and raw=="dword ptr [0xaa3228]"
                labels.add(next_pc)
                statement += " return;"
            if op not in STOP and op!="jmp" and next_pc not in code:
                if region and next_pc == limit and entry != 0x640f31:
                    statement += " return;"
                elif op=="call" and raw=="0x6d42e0":
                    statement += f' fail(0x{pc:x},"PNG error returned unexpectedly");'
                else:
                    raise ValueError(f"Missing fallthrough to {next_pc:x}")
            output[pc] = statement
        except Exception as err:
            raise RuntimeError(f"Error at {address:x}/{pc:x} {op} {raw}: {err}") from err
    if lift and not region:
        lift_loops(address, output)
    symbol = f"section_{entry:x}" if region else name(address)
    lines = [f"void {symbol}(Abi *r) {{"]
    if address in (0x6e2930, 0x6e3790):
        lines.append(f"extern bool silent_omv(Abi *,U32); if (silent_omv(r,0x{address:x})) return;")
    if address==0x6dfb80:
        lines.append("if (r->ebp.u) goto L6dfc9a;")
    if min(code) != entry:
        lines.append(jump(entry))
    for pc,stmt in output.items():
        label = f"L{pc:x}:" if pc in labels else ""
        lines.append(f"{label} {stmt}")
    lines.append("}")
    return "\n".join(lines)

def write(path, text):
    content = text.encode("utf-8")
    if not path.exists() or path.read_bytes()!=content:
        path.write_bytes(content)

def callback_address(x):
    # The linked audio codec dispatches mapping, floor and residue operations
    # through data tables. Its sorting and vector callbacks also occur as
    # immediate arguments in the decoder itself.
    return 0x401000<=x<0x745f2b or 0x99a000<=x<0x9ab180


def generate(exe, out):
    p = Program(exe)
    # Native C++ virtual functions reachable via vtables as well as every
    # direct edge, static initializer and entry point. The linked MSVCRT
    # starts at the security cookie checker.
    callbacks = {p.word(k) for k in p.reloc if 0xaac13c<=k<0xb94c00 and callback_address(p.word(k))}
    # The linked atan2 classifies both x87 arguments, then tail-calls
    # one of sixteen table entries through EBX at 0x75cf71.
    callbacks.update(p.word(k) for k in range(0xb185b0,0xb185f0,4))
    # The linked exp has a four-way classification at 0x75cee5.
    callbacks.update(p.word(k) for k in range(0xad556a,0xad557a,4))
    # The codec calls the linked ldexp through its math table at 0x99d257.
    callbacks.add(p.word(0xb1d9c0))
    def external(x):
        # The original OMV/Theora loader uses the linked CRT's calloc.
        # Retain its product check, errno path and HEAP_ZERO_MEMORY request.
        if 0x74c590 <= x < 0x74c5d0 or 0x75bada <= x < 0x75bb54 or 0x74c73f <= x < 0x74c765:
            return False
        return x >= 0x745f2b and not (0x75ce80 <= x < 0x75d400
                                      or 0x74bed0<=x<0x74bf96 or 0x7503ba<=x<0x750548
                                      or 0x750610<=x<0x750e67 or 0x75a7f9<=x<0x75aaa9
                                      or 0x75ecea<=x<0x75ed12 or 0x76097a<=x<0x760b66
                                      or 0x75f16c<=x<0x75f275 or 0x7625c7<=x<0x7625d1
                                      or 0x9d3281 <= x < 0x9d3330 or 0x760c01 <= x < 0x760c77
                                      or 0x761337 <= x < 0x761365 or 0x761449 <= x < 0x76147c
                                      or 0x746b2c <= x < 0x746bae or 0x74d9d0 <= x < 0x74da38 or 0x762160<=x<0x7621fb
                                      or 0x761c30<=x<0x762040 or 0x76188a<=x<0x7619f4
                                      or 0x767310<=x<0x9aea40
                                      or 0x7614c0<=x<0x761518 or 0x761640<=x<0x76169d
                                      or 0x762040<=x<0x762160 or 0x7622d0<=x<0x762328
                                      or 0x74c3d0<=x<0x74c500 or 0x763220<=x<0x766269)
    roots = START | p.constructors() | callbacks
    while roots:
        previous = set(p.functions)
        p.walk(roots | previous,external)
        roots = set()
        for address in p.functions.keys() - previous:
            code = p.functions[address]
            for pc,(size,op,raw) in code.items():
                pointer = pc+size-4
                if (size >= 5 and pointer in p.reloc and op in ("push","mov")
                        and re.search(r"(?:^|, )0x[0-9a-f]+$",raw)):
                    target = p.word(pointer)
                    if callback_address(target) and target not in code and target not in p.functions:
                        roots.add(target)
    functions = sorted(p.functions)
    out.mkdir(parents=True,exist_ok=True)
    print(len(functions),"native functions",sum(map(len,p.functions.values())),"instructions",len(p.tables),"tables")
    chunks = {}
    for va in functions:
        group = va >> 14
        chunks.setdefault(group,[]).append(va)
    index = []
    for group, entries in chunks.items():
        deps = set(entries)
        for va in entries:
            deps.update(p.edges[va].intersection(p.functions))
        lines = ['#include "abi.h"']
        if DISPATCH in entries:
            lines.append("extern bool inspect_enabled; void inspect_instruction(U32);")
        lines += [f"void {name(a)}(Abi *);" for a in sorted(deps)]
        lines += [emit_function(p,va,p.functions) for va in entries]
        if 0x69b8e0 in entries:
            for block in [(0x69b90b,0x69b95f),(0x69b982,0x69ba31)]:
                lines.append(emit_function(p,0x69b8e0,p.functions,block))
        if 0x67ceb0 in entries:
            lines.append(emit_function(p,0x67ceb0,p.functions,(0x67ceda,0x67d15b)))
        if 0x629ab0 in entries:
            lines += [emit_function(p,0x629ab0,p.functions,region) for region in STARTUP.items()]
        if 0x640ea0 in entries:
            # Yield exactly on the outer loop back edge. Interior branches,
            # deferred actions, render, periodic work and waits stay native.
            for block in [(0x640f11,0x640f31), (0x640f31,0x64173f)]:
                lines.append(emit_function(p,0x640ea0,p.functions,block))
        filename = f"unit_{group:x}.c"
        write(out / filename,"\n".join(lines))
        index.append(filename)
    # Native function pointers replace 32-bit vtable entries when crossing
    # the ABI. This registry never dispatches x86 opcodes.
    registry = ['#include "abi.h"']
    registry.extend(f"extern void {name(va)}(Abi *);" for va in functions)
    registry.append("struct NativeEntry { U32 id; Native fn; };")
    registry.append("static const struct NativeEntry entries[] = {")
    registry.extend(f"{{0x{va:x},{name(va)}}}," for va in functions)
    registry.append("};")
    registry.append("""void indirect(Abi *r, U32 target) {
    unsigned first=0,last=sizeof(entries)/sizeof(*entries);
    while(first<last) {
        unsigned mid=first+(last-first)/2;
        if (target==entries[mid].id) { entries[mid].fn(r); return; }
        if (target<entries[mid].id) last=mid;
        else first=mid+1;
    }
    platform(r,target);
}
void initialize_statics(Abi *r) {
    for (U32 slot=0xaa3664;slot<0xaac13c;slot+=4) {
        if (D(slot)) {
            push(r,0);
            indirect(r,D(slot));
        }
    }
}
void bind_imports(void) {""")
    for va in p.imports:
        registry.append(f"D(0x{va:x})=0x{va:x};")
    registry.append("}")
    write(out / "registry.c","\n".join(registry))
    write(out / "codepages.c",codepage_tables())
    write(out / "units.txt","\n".join(index + ["registry.c","codepages.c"]))
    write(out / "imports.h","\n".join(f"#define API_{symbol} 0x{va:x}"
                                       for va,symbol in p.imports.items()))

if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe",type=Path)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    generate(args.exe,args.output)
