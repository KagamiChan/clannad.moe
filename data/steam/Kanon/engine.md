# Kanon engine evidence for clear history

Steam app 2850310, build 25386434. The inspected x86-64 `Kanon.exe` has SHA-256 `2fdee701a1d51080daa8edbaec402c30e0c01f57b9031e338e023d941bb1f22a`. This is a static inspection of the executable and the [published script model](../../../formal/Steam/Kanon.json). No game process or player data was used.

**The executable identifies clear data as system data. The script sets two flags that later gate choices. Which values survive a new game or loading an older slot remains unconfirmed.**

## Executable observations

Addresses are preferred virtual addresses before relocation. The PE image base is `0x140000000`. In `.rdata`, subtract `0x140001600` to get the file offset. The following locations hold ASCII strings.

| Address | Evidence | Interpretation |
| --- | --- | --- |
| `0x14047d708`, `0x14047dce0` | Clear-save confirmation and system-data description | The interface groups clear data with system data and includes game progress among system settings. |
| `0x14047dac0`, `0x14047e028`, `0x14047e130` | Separate loading errors for system, quick-save and ordinary save data | The UI distinguishes these categories. Their register overlap and load order are unknown. |
| `0x14047e5f8`, `0x14047ec68` | Return to title and jump to the beginning | The interface distinguishes these actions. Neither prompt specifies the new-game reset policy. |
| `0x14048c9f0`, `0x14048ca60`, `0x14048caa8`, `0x14048cae0`, `0x14048caf0` | Task labels for BackToTitle, ClearSave, TitleMenu, SaveLoad and SaveDataMan | These names identify relevant subsystems without establishing call order. |
| `0x140489790`, `0x1404897b0`, `0x1404897c0`, `0x1404897d0`, `0x1404897e0` | Numbered info, data and thumbnail templates, plus `data000.dat` and `data255.dat` | The names alone cannot identify the file containing either flag. |

The raw `.text` section starts at file offset `0x400` and spans `0x44b458` bytes. Its byte entropy is 7.99995 bits per byte. Direct disassembly does not yield reliable game control flow for these operations. No handler implementation, serialization range or execution order was recovered.

## Script cross-check

An array of little-endian 64-bit name pointers starts at `0x14045e4c0`. Indexing by `opcode - 0x100` aligns with several known script operations. These are mnemonic associations, not a verified dispatch table.

| Opcode | Pointer slot | String address | Name |
| --- | --- | --- | --- |
| `0x101` | `0x14045e4c8` | `0x14048274c` | `EQUN` |
| `0x10e` | `0x14045e530` | `0x140482798` | `FLAGCLR` |
| `0x113` | `0x14045e558` | `0x1404827bc` | `IFN` |
| `0x128` | `0x14045e600` | `0x1404828e0` | `SELECT` |
| `0x17a` | `0x14045e890` | `0x140482c70` | `TROPHY` |

The script coordinates below use decimal byte offsets. Under the modeled branch polarity, a value of 1 makes the inequality false and takes the jump toward the menu.

| History | Assignment to 1 | Adjacent marker and exit | Subsequent test | Menu if set |
| --- | --- | --- | --- | --- |
| Nayuki, register 12001 | `seen401+340340` | Marker 4 at +340432, exit +340446 | `seen166+86952` | `seen166+86984` |
| Mai, register 12002 | `seen288+385812` | Marker 10 at +385904, exit +385918 | `seen248+105726` | `seen248+107036` |

These are the only assignments to those registers in the retained program. The story opcode inventory contains no `0x10e`. An engine reset could occur outside that inventory. The trophy marker is distinct from the assignment and supplies no evidence of when a write reaches disk.

## Model boundary

[Kanon.restart](../../../formal/Kanon/Semantics.lean) starts at `seen050` with an empty stack, retains 12001 and 12002, and zeroes other registers, including score 6005. [Kanon.clearPersistence](../../../formal/Kanon/Evidence.lean) checks the assignment and exit fragments under this assumption. The four starting histories allow both flags to vary independently. No slot reload operation is modeled.

The remaining observations require an isolated profile. Check each menu after its clear, after starting a new game, after a process restart and after loading a slot made before the clear. Compare an ordinary load and a quick load separately. Check score reset independently of the two flags. Until then, a pre-clear save gives no definitive answer about which clear history will apply after loading.

## Reproduction

Use GNU binutils with the local executable path in `exe`. The commands inspect the file without launching it.

```sh
sha256sum "$exe"
objdump -h "$exe"
objdump -p "$exe" | grep ImageBase
objdump -s -j .rdata --start-address=0x14045e4c0 --stop-address=0x14045e898 "$exe"
strings -a -t x "$exe" | grep -Ei 'clear data|game progress|corrupted|task::|data%03d|data000|data255'
jq '.program[] | select(.[3] | type == "array") | select(.[3][0] == 12001 or .[3][0] == 12002)' formal/Steam/Kanon.json
```
