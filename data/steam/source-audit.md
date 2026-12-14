# Steam source audit

The [Kanon inventory](Kanon/source-audit.json) and [AIR inventory](AIR/source-audit.json) supplement the compiled story programs. Each inventory carries the archive digest, build and compiler format. Byte offsets are decimal. The private audit uses the same record decoder as the compiler. It provides structural checks and reproducible source evidence. Engine behavior requires separate observation.

## Record accounting

| Inventory | Kanon | AIR |
| --- | ---: | ---: |
| Story and event entries | 32 | 26 |
| Other archive entries | 10 | 9 |
| Named registers | 97 | 211 |
| Story records | 81,163 | 155,021 |
| Assumed inert | 78,867 | 134,467 |
| Writes filtered by register | 412 | 18,822 |
| Retained instructions | 1,884 | 1,732 |
| Inter-scene calls / transfers | 33 / 29 | 0 / 27 |
| Static selections / selection-register tests | 163 / 330 | 124 / 263 |
| Explicit zero assignments retained | 9 | 7 |

For each opcode, `operands` gives the record count, distinct byte lengths, minimum, maximum and SHA-256 of concatenated records in archive order without alignment padding. The normalized operands are in the corresponding [Kanon](../../formal/Steam/Kanon.json) or [AIR](../../formal/Steam/AIR.json) program. The audit checks every inter-scene destination against raw instruction boundaries, including the nonzero calls into Kanon's event000. Local jumps 0x00f and 0x10f and guards 0x113 undergo the same boundary check during decoding.

`filteredWrites` lists opcode, register and count. The checker rejects dropped writes to a tested register, a copy source or the 12000–12999 history range. These counts concern the current model. For example, AIR register 101 is used in background changes. Suppressing its writes can preserve control flow while losing presentation differences. Kanon's 6001 and AIR's 6003 are date registers. Their assignments remain recoverable from the private inputs. `registerNames` hashes the original UTF-8 symbol bytes individually. Symbols can identify likely roles without implying that the engine honors any particular reset policy.

## Input and system boundaries

`menuFields` stores words at offsets 8, 10, 12 and the penultimate word of each 0x128. The first counts preceding options globally. The second counts preceding menus in this scene. The third starts at 0x4000 in each scene and advances by twice the option count plus one. The last is 0 or 1, with no assumed effect. A delimiter scan also finds the UTF-16 option separator within 49 Kanon and 53 AIR message records (0x324). Delimiters alone cannot identify menus.

Every legal answer has an ordered equality test and jump pair except the three identical AIR options at seen230+145892. The checker covers even the excluded menu, rejects outside jumps into a dispatch, and accounts for every read of selection register 6004 in Kanon or 6001 in AIR. At seen190+102110 the intervening 0x171 is assumed inert. The three matched destinations are +102378, +110094 and +112518. No legal index reaches the unmatched fallthrough. At seen230+145892 the selection remains unread before overwrite or exit. These observations leave presentation and engine-specific effects open.

Each auxiliary entry has a length and digest under `auxiliary`. The audit decodes record tables for strings, flags, background color where present, and shake definitions. All 267 Kanon and 96 AIR reference operands of 0x10b resolve in the string table. Kanon uses three global keys per record and AIR uses one key scoped to the current scene. The build data, numeric table and compressed labels remain opaque metadata. No map, image input or title handler has been established from these records. All assumed inert opcodes remain enumerated in the public model.

Each archive also has a separate system flag utility. It contains three 0x17e selectors targeting temporary register 22001, with three options each, and three 0x319 exits. The selector offsets are +0, +138, +2332 in Kanon and +8, +146, +2536 in AIR. Their choices concern bulk off, bulk on and cancel. No story call or transfer targets this entry. The utility is outside normal play. The audit records its opcode counts and selector and exit operands separately. Invoking it, changing debug settings or loading an altered profile falls outside the starting histories here.

## Independent executable and parameter checks

The [Kanon executable](Kanon/engine.md) and [AIR executable](AIR/engine.md) each contain a table of command names. Using the low byte of each observed story opcode as an index gives matching names across the two builds. This interpretation agrees with the record shapes for equality assignments, jumps, calls, conditions, menus and returns. It also distinguishes several potentially ambiguous records.

| Record | Name | Evidence |
| --- | --- | --- |
| 0x113 | IFN | Consistent with jumping on a failed comparison. |
| 0x128 / 0x17e | SELECT / DIALOG | The second type occurs in the auxiliary utility only. |
| 0x171 | SE | Consistent with a sound effect between the AIR choice and its first test. |
| 0x17a | TROPHY | A marker alone does not establish which scene follows. |
| 0x318 / 0x319 | JUMPPOINT / END | Separate names for the position marker and termination. |
| 0x089 | SCENARIO | All 11,966 AIR records are four-byte headers without operands. |

The command names do not determine the handler implementations. In particular, the executable has a FLAGCLR name at index 0x0e but neither story contains that low byte. The two task directories contain 13 Kanon names and eight AIR names. Interpreting the task IDs as one-based indexes resolves all 521 Kanon and 26 AIR task records to names present in the corresponding executable. AIR's unused second name is absent from its executable. No referenced task names a title selector or save manager.

The two private PARAM.PAK archives list gallery, voice, character volume, music adjustment and sound-effect usage tables. Kanon adds sound-effect and movie adjustment tables. No directory entry identifies chapter permissions or save fields. This check covers the directory and does not interpret the payloads.

| Archive | SHA-256 |
| --- | --- |
| Kanon PARAM.PAK | `c3fedf9382ebea618800a72a09e94b3f35b4dfbb930e58e0a17fdaa867b1ce64` |
| AIR PARAM.PAK | `4650f880350eb99e035791a97ee8914bf5d3c60b8ac7dbfe2bed516e485240ec` |

## Registers, returns and persistence

`unwrittenGuards` gives the register and the first shared non-jump instruction after either arm. Following only retained unconditional jumps, both arms reach that instruction before any further model effect. This covers four Kanon tests of 24006 and 24007, nine AIR tests of 24003, and AIR register 98 at seen170+230608. Register 98 has no story assignment and defaults to zero. Its alternate branch changes local content before rejoining at +231746. The guard results themselves can differ, even though these inputs do not alter subsequent modeled decisions.

`zeroAssignments` lists explicit retained zero writes by scene, offset and register. In Kanon the two ending registers are set at seen401+340340 and seen288+385812. Keeping just those registers on restart remains a model assumption. In AIR the 69 DREAM copies are separate from completion writes to 12073–12077. The symbol table names 12070–12072 for title completion, but the story program never writes them. At seen420+355734, +355754 and +355774 the script writes 1, 0 and 1 to 12077. This temporary reset gives no evidence of a title transition. The last write precedes the marker at +355784 and exit at +355798.

`opcode318` and `exitOperands` retain the final words of 0x318 and 0x319. All observed 0x318 operands are 0x8000. Exit operands range from 0x8000 to 0x8002. These values repeat across scenes. The model assumes 0x318 is inert and stops at 0x319. It identifies story exits by location, without inferring title availability from an operand or ending marker.

## Reproduction

From the repository root, run the public regressions with `python3 -B -m unittest discover -s tools -p 'test_steam*.py'`. To repeat the private inventory, point `inputs` at a directory containing one folder per game.

```sh
set -e
scratch=$(mktemp -d)
for game in Kanon AIR; do
  for seed in 1 2; do
    PYTHONHASHSEED=$seed python3 -B tools/steam_audit.py "$inputs/$game/SCRIPT.PAK" > "$scratch/audit.json"
    cmp "$scratch/audit.json" "data/steam/$game/source-audit.json"
  done
done
```

For the static cross-check, place each executable and PARAM.PAK beside its SCRIPT.PAK. File offsets and address adjustments apply only to the listed digests.

```sh
PYTHONPATH=tools python3 -B - "$inputs" <<'PY'
from hashlib import sha256
from pathlib import Path
from struct import unpack_from
import sys
from steam_records import archive_entries, decode, scenes

tables = []
for game, offset, adjust in [('Kanon', 0x45cec0, 0x140001600), ('AIR', 0x45eb40, 0x140001200)]:
    folder = Path(sys.argv[1]) / game
    exe = (folder / (game + '.exe')).read_bytes()
    pak = (folder / 'SCRIPT.PAK').read_bytes()
    params = (folder / 'PARAM.PAK').read_bytes()
    print(game, [sha256(blob).hexdigest() for blob in (exe, pak, params)])
    print([(k, len(v)) for k, v in archive_entries(params)])
    tasks = dict(archive_entries(pak))['_task'].rstrip(b'\0').split(b'\0')
    commands, used = {}, []
    for scene, data in scenes(pak):
        for op, raw, _ in decode(data).values():
            index = op & 255
            pos = unpack_from('<Q', exe, offset + 8 * index)[0] - adjust
            commands[index] = exe[pos:exe.index(0, pos)].decode('ascii')
            if index == 0x7c:
                task = unpack_from('<H', raw, {0x7c:4, 0x17c:6, 0x37c:8}[op])[0]
                assert 1 <= task <= len(tasks) and tasks[task-1] + b'\0' in exe
                used.append(task)
            if index == 0x89:
                assert len(raw) == 4
    print(len(tasks), len(used), sorted(set(used)), commands)
    tables.append(commands)
for index in tables[0].keys() & tables[1].keys():
    assert tables[0][index] == tables[1][index]
PY
```
