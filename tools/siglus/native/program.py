"""Discover the native functions and jump tables of the local Steam build."""

import hashlib
import re
import struct
from collections import Counter, defaultdict
from pathlib import Path

import capstone
import pefile

IMAGE_HASH = "116a1b6ab5902bb6dc49e25086b1ef6f07d941dbb090b497fb7a158e997dea2d"
BASE = 0x400000
TEXT = 0x401000
TEXT_END = 0xaa2c5e
DISPATCH = 0x673c10
# The actual native entry points of dispatch_probe.cpp, including the original
# application's constructors, update functions and controllers.
START = {
    0x69b8e0, 0x67ceb0, 0x629ab0, 0x640ea0, 0x641910, 0x622ab0, 0x610f20, 0x613430, 0x683c20,
    0x69baa0, 0x688e90, 0x68d6f0, 0x62b090, 0x52e720, 0x697330,
    0x6a4cc0, 0x62cdb0, 0x62d9d0, 0x630c60, 0x680ea0, 0x650690,
    0x6506e0, 0x60c850, 0x6b0090, 0x5bcd90, 0x60d060, 0x67e390,
    0x67d270, 0x6a5a60, 0x630b50, 0x630a70, 0x69e6e0, 0x630fa0,
    0x680d10, 0x6a6090, 0x67dd80, 0x67dde0, 0x6e1c90, 0x6dfb80,
    0x5fd630, 0x65db30, 0x621bb0, 0x6b2940, 0x64da40, DISPATCH,
}
TABLE = re.compile(r"dword ptr \[\w+\*4 \+ (0x[a-f0-9]+)\]$")
STOP = {"ret", "repz ret", "int3", "ud2", "retf", "hlt"}
BRANCH = {"loop", "loope", "loopne"}

class Program:
    def __init__(self, exe):
        data = Path(exe).read_bytes()
        if hashlib.sha256(data).hexdigest() != IMAGE_HASH:
            raise ValueError("Expected the local CLANNAD Steam build 6751983")
        pe = pefile.PE(data=data, fast_load=True)
        pe.parse_data_directories(directories=[1])
        self.pe = pe
        self.text = pe.sections[0].get_data()
        self.imports = {i.address: (i.name.decode() if i.name else f"ordinal{i.ordinal}")
                        for lib in pe.DIRECTORY_ENTRY_IMPORT for i in lib.imports}
        self.md = capstone.Cs(capstone.CS_ARCH_X86, capstone.CS_MODE_32)
        self.reloc = set()
        info = pe.OPTIONAL_HEADER.DATA_DIRECTORY[5]
        table = pe.get_data(info.VirtualAddress, info.Size)
        index = 0
        while index < len(table):
            page, length = struct.unpack_from("<II", table, index)
            if length < 8:
                raise ValueError("Invalid relocation directory")
            for (value,) in struct.iter_unpack("<H", table[index+8:index+length]):
                if value >> 12 == 3:
                    self.reloc.add(BASE + page + (value & 4095))
            index += length
        self.tables = {}
        self.functions = {}
        self.edges = defaultdict(set)

    def word(self, va):
        if TEXT <= va < TEXT_END:
            return struct.unpack_from("<I", self.text, va - TEXT)[0]
        return struct.unpack("<I", self.pe.get_data(va-BASE, 4))[0]

    def constructors(self):
        return {self.word(va) for va in range(0xaa3664, 0xaac13c, 4) if self.word(va)}

    def targets(self, address, operand):
        if operand.startswith("0x"):
            return [int(operand, 16)]
        match = TABLE.fullmatch(operand)
        if not match:
            return []
        base = int(match[1], 16)
        if base not in self.tables:
            entry = base
            targets = []
            while entry in self.reloc and TEXT <= self.word(entry) < TEXT_END:
                targets.append(self.word(entry))
                entry += 4
            if not targets:
                raise ValueError(f"Unresolved switch {address:x}: {operand}")
            self.tables[base] = targets
        return self.tables[base]

    def read_function(self, address, boundary):
        todo = [address]
        block = {}
        edges = self.edges[address]
        while todo:
            start = todo.pop()
            if start in block:
                continue
            if start != address and boundary(start):
                edges.add(start)
                continue
            if not TEXT <= start < TEXT_END:
                raise ValueError(f"Branch outside .text {address:x} -> {start:x}")
            # Capstone's iterator stops at invalid bytes, so restart at each
            # target rather than disassembling embedded jump data linearly.
            offset = start - TEXT
            for pc, size, op, operands in self.md.disasm_lite(self.text[offset:offset+256], start):
                if pc in block:
                    break
                block[pc] = (size, op, operands)
                if op == "call" and operands.startswith("0x"):
                    edges.add(int(operands, 16))
                    if operands == "0x6d42e0":  # png_error ends with longjmp or ExitProcess.
                        break
                if op.startswith("j") or op in BRANCH:
                    todo.extend(self.targets(pc, operands))
                if op in STOP or op == "jmp":
                    break
                if pc + size - start > 234:
                    todo.append(pc + size)
                    break
            else:
                raise ValueError(f"Invalid native code at {start:x} in {address:x}")
        self.functions[address] = block

    def walk(self, roots, external):
        todo = set(roots)
        known = set(roots)
        while todo:
            addr = todo.pop()
            if addr in self.functions or external(addr):
                continue
            self.read_function(addr, lambda x: x in known or external(x))
            todo.update(self.edges[addr] - known)
            known.update(self.edges[addr])

    def stats(self):
        opcodes = Counter()
        jumps = Counter()
        for code in self.functions.values():
            for size, mnemonic, ops in code.values():
                opcodes[mnemonic] += 1
                if mnemonic == "jmp" and not ops.startswith("0x") and not TABLE.fullmatch(ops):
                    jumps[ops] += 1
        print(len(self.functions), "functions", sum(opcodes.values()), "instructions", len(self.tables), "tables")
        print(opcodes.most_common())
        print(jumps.most_common(24))
