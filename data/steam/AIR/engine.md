# AIR title and chapter evidence

**Title availability remains unknown.** The Windows executable contains the four scene names used by the [guide entries](graph.json). The names establish a useful cross-check on the entry inventory. They do not establish which button selects a scene, which chapters are initially visible, or which prior clears unlock a chapter.

## Executable observations

The local AIR installation supplied a 12,951,112-byte PE32+ x86-64 `AIR.exe` with SHA-256 `48439f7e46fbe2a9ec23ddce76a8d0424f3518b428a1d7fd87c1242ad44cb48a`. This digest identifies the inspected binary independently of the [build 25389580 script digest](acceptance.md). All observations below use the file on disk. No executable was run or modified.

The preferred image base is `0x140000000`. Addresses below are hexadecimal. The relative virtual address (RVA) of a byte in `.rdata` is its file offset plus `0x1200`. The following are all matches for a NUL-terminated ASCII `seen` followed by three decimal digits in this file.

| File offset | RVA | Literal | Chapter in the script model |
| --- | --- | --- | --- |
| 494778 | 495978 | `seen170` | DREAM |
| 494780 | 495980 | `seen163` | AIR, bird perspective |
| 494788 | 495988 | `seen700` | SUMMER |
| 494790 | 495990 | `seen800` | Hatsuzora |

The chapter labels come from the guide. The storage order gives no evidence of menu order. The surrounding data contains C++ runtime type information (RTTI) for item-selection callbacks and a scenario selector. The executable also contains a distinct title task. The table identifies each type through its complete object locator and virtual function table.

| RTTI class | Type name file offset | Locator RVA | First virtual slot RVA | First slot target RVA |
| --- | --- | --- | --- | --- |
| `task::cScenarioSelect` | 578c48 | 4aea70 | 495a10 | 312a90 |
| `task::cTitleMenu` | 579988 | 4af900 | 496c38 | 31dc90 |
| `task::cTitleMenu::cLabelSelect` | 579ac8 | 4afb10 | 496fe0 | 3288a0 |
| `task::cTitleMenu::cScrSelect` | 579b00 | 4afb38 | 497110 | 325f40 |

For example, the second title slot at RVA `496c40` points to RVA `3200f0`. The exception directory entry at file offset `58b74c` gives the function range `[3200f0, 320147)`. Direct disassembly of that range yields invalid instructions, including one at RVA `32010c`. No reliable comparison or dispatch instruction tying the title task to the scene names or completion slots was established. No role is assigned to the individual virtual methods.

## Script observations

The [retained script](../../../formal/Steam/AIR.json) and [chapter postconditions](../../../formal/Air/Reduction.lean) identify final writes for five chapter-local results. Each row gives a write of 1 and the subsequent exit in decimal scene offsets. The model starts these completion slots at zero.

| Slot | Last write | Exit |
| --- | --- | --- |
| 12073 | `seen241+414292` | `seen241+415282` |
| 12074 | `seen501+483402` | `seen501+483426` |
| 12075 | `seen610+295924` | `seen610+295948` |
| 12076 | `seen703+119658` | `seen703+119682` |
| 12077 | `seen420+355774` | `seen420+355798` |

The [source audit](../source-audit.md) records the earlier writes to 12077 and the absence of story writes to 12070–12072. The DREAM copy into 12001–12069 supplies prior history conditional on entry to AIR. The July 19 choice carried in 12019 affects the July 20 detour. None of these facts resolves title availability. Keep chapter admission separate from the saved answers until isolated observations establish which title options appear and which scenes they start.

## Local reproduction

Set `exe` to the private binary. These commands read local files only. The Python check follows each virtual table's preceding locator pointer, checks its self-reference and reads the type name through the type descriptor. The section offsets apply only to this digest.

```sh
sha256sum "$exe"
objdump -h "$exe"
objdump -d -j .text -Mintel --start-address=0x1403200f0 --stop-address=0x140320147 "$exe"
python3 -B - "$exe" <<'PY'
import re
import struct
import sys
from pathlib import Path

data = Path(sys.argv[1]).read_bytes()
base = 0x140000000
for match in re.finditer(rb"seen[0-9]{3}\x00", data):
    print(hex(match.start()), hex(match.start() + 0x1200), match.group()[:-1])
for rva in (0x495a10, 0x496c38, 0x496fe0, 0x497110):
    locator, first = struct.unpack_from("<QQ", data, rva - 0x1200 - 8)
    pos = locator - base - 0x1200
    sig, _, _, descriptor, _, own = struct.unpack_from("<6I", data, pos)
    assert sig == 1 and own == locator - base
    name = descriptor - 0x1800 + 16
    print(hex(name), hex(own), hex(rva), hex(first - base), data[name:data.index(0, name)])
print(hex(struct.unpack_from("<Q", data, 0x496c40 - 0x1200)[0] - base))
print([hex(x) for x in struct.unpack_from("<III", data, 0x58b74c)])
PY
```
