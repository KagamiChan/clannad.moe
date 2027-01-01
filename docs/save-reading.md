# Reading CLANNAD PC saves

Select the PC `SAVEDATA` or `savedata_zh` folder or its parent `CLANNAD` in My Progress.
The guide requests read-only directory access where supported and otherwise
uses a directory file input. Browsers with directory drag-and-drop also accept a folder. The guide
never uploads or modifies saves.

The global save identifies each collected Light Orb from its first-award flag. The folder report lists collected sources and lets the player inspect the remaining known sources before syncing. You can open a slot's chapter immediately,
even when the folder contains a global save. Review the global changes separately.
A change only takes effect when you press **Sync**. Canceling, looking at a
different slot or following a chapter link leaves the local record untouched.
The import rules below describe changes accepted during that review.

The scan covers the selected directory and its immediate `SAVEDATA/` and `savedata_zh/` children.
The Steam English edition uses `SAVEDATA/save999.sav`. The Steam Simplified Chinese edition uses `savedata_zh/global.sav`. Japanese PC editions use `SAVEDATA/`, with files such as `save999.sav` and `global.sav`.
On Steam Deck, also check the Proton prefix under `steamapps/compatdata/324160`.
If both subfolders contain `.sav` files or the selection includes both `save999.sav`
and `global.sav`, the guide leaves progress unchanged and asks you to select one
edition’s folder.
Only `.sav` files count, regardless of case. The reader identifies containers
by content and prefers a valid `global.sav`, then `save999.sav`, then renamed copies.
It skips unsupported files and reports an error without changing progress if
there is neither a valid global save nor a valid slot.

## Binding ownership

`data/save-bindings.json` links physical registers to clear roles, unlocks, school answers, events and engine-specific marks. Steam achievement registers are resolved through the achievement catalog. Section awards identify the script writes, while persistent guards bind their tests to script points. A shared ending clear cannot identify the individual ending. The browser reads the small register catalog independently of the lazy planner graph.
Guide generation projects the localized save labels and first dated node of
each chapter into `save-index.json`. The installed reader can show those
values offline before the full planner has loaded.

Current Light Orb slots use `orb:1` through `orb:13`. Storage reads normalize legacy `光玉 ` slots and collapse duplicate slots before subsequent writes. The held count remains separate from first-award flags.

## Supported files

### SiglusEngine 2.0 (`global.sav`)

Current Chinese Steam build, SiglusEngine save version 2.0. The import uses the following
progress fields from the game's own `_CL_sys01.inc`:

| Field | Source | Guide result |
| --- | --- | --- |
| Current Light Orbs | `G[0]` (line 302) | Sets the current count exactly, from 0 to 13. A lower verified count replaces a higher count. |
| Fuko Master | `G[22]` (line 321), or achievement `G[117]` (line 371) | Sets the **Fuko Master** event mark to the verified save value. |
| Tomoyo's 64-hit combo | Achievement `G[118]` (line 372) | Sets the **64HIT** event mark to the verified save value. |
| April 14 tape menu | `G[20]` (`seen0414.ss:720`) | Zero skips the menu. Values 1 through 7 unlock it after the April 15 morning scene (`seen0415.ss:313–370`). |
| Planner clears and first awards | Mapped flags in `G[1]` through `G[15]`, `G[30]` through `G[33]`, and `G[43]` | Replaces each mapped state with its verified value when it is 0 or 1. |

`G[0]` is a current count, not a lifetime total. The scripts decrement it when
an orb is spent (`seen6429.ss:414`, `seen6729.ss:322`), test it against 11 for
the P64 branch (`seen6800.ss:10667`), and test it against exactly 13 for the P67
branch (`seen6801.ss:5055`). The guide therefore labels the balance “Current Light Orbs” and imports the saved value rather than keeping the larger
number.

The report shows the orb count and the two event marks. If `G[0]` is absent or outside 0–13,
the orb count is treated as unknown and the reader's current count is left
alone. Verified event marks are still updated.

The planner maps the AFTER STORY unlock flags from the title promotion at
`seen0001.ss:859` and the first-award flags from the sections' `clearAwards`.
It also reads `G[43]` for the repeat True Ending branch at `seen6803.ss:46`.
These are separate from visited cards and the current orb total. The target
panel shows the recorded awards and the remaining unlock requirements.
For Steam build 6751983, the VM uses 76 global registers. The reader covers 68.
Six are write-only in the VM (`G[41]`, `G[1004..1006]`, `G[1600..1601]`).
The remaining reads select narration (`G[21]`) or movie playback (`G[40]`).
Both branches rejoin before the next gameplay operation.

The report exposes all 22 local achievement flags in `steamAchievements`.
Its `steamState` keeps the current combo flag and best score, True End state,
achievement count, title mode and the three archive fields restored to
`F[23]`, `F[610]` and `F[831]` outside the ten school answers.
These observations do not create progress marks or imply Steamworks delivery.

Siglus saves also sync seven dedicated Steam achievement keys independently
of flowchart visits. Achievements outside the mapped clears, events, targets
and seven keys remain untouched. Gallery, music and voice unlock tables and
the saved scene do not change planner progress.

Fuko’s True Ending and both Good Endings share the route clear at
`seen1518.ss:1081`. Marking any of them complete sets `G[2]` in planner
progress. Undoing the last ending mark removes the clear only if those
marks were its sole source.

Accepting `G[2] === 0` removes all three ending marks (`fuuko_1700`,
`fuuko_1860` and `fuuko_1870`), whereas undoing an individual ending mark
removes `clear:2` only when no other Fuko ending marks remain and `clear:2` was
derived from them. Importing `G[2] === 1` preserves existing ending marks
without adding any. The flag alone cannot identify which ending was reached. If
the save omits `G[2]`, both the route clear and the ending marks stay unchanged.

The two wish variants share one spend. Marking the first variant deducts
one held Light Orb when available. Undoing the last variant reverses only
a local spend and its deduction. Importing `G[32] = 1` confirms the spend
without identifying either variant. A verified balance supersedes the local
deduction independently of which marks are retained.

### Additional Siglus ending and event targets

Each of these four targets shares one mark between planner completion and
the chart’s visited tick. A verified 1 sets both. Accepting a verified 0 clears both.
Missing or nonbinary inputs leave the
mark alone. Other cards keep their visited ticks.

| Global flags | Target | Evidence |
| --- | --- | --- |
| `G[35]` | `after_story_1860` (Ushio) | `seen6802.ss:8122` |
| `G[42] OR G[119]` | `gunfight_0760` (Amateur Baseball) | `seen9999.ss:1002,1004` |
| `G[113]` | `fujibayashi_0490` (Ryou) | `seen3505.ss:1457` |
| `G[122]` | `apr23_0560` (Forbidden Route) | `seen0666.ss:561` |

### Siglus-only Steam achievement keys

A verified 1 sets the achievement key and a verified 0 clears it. Missing
or nonbinary values leave the key unchanged. Importing these keys never changes
visited ticks. Visiting `apr20_0360` or `apr20_0780` in the guide does not
unlock `ACH_GAMEBOOK`. In the game, forced Escape triggers the achievement.
Reaching The End does not. Visiting `apr22_0870` alone likewise does not
unlock `ACH_JET_SAITOU`, which requires earlier choices.

The replay gate at `G[43]` opens before the script awards `G[116]`. It does
not unlock the achievement. A manual achievement mark is separate from replay eligibility.
The reader never checks these flags on RealLive saves,
where `G[100..127]` stores CG and Dangopedia bitmasks.

| Global flag | Progress key | Evidence |
| --- | --- | --- |
| `G[101]` | `ach:ACH_PROLOGUE` | `seen6900.ss:64` |
| `G[102]` | `ach:ACH_SCENARIO_CLEAR` | `_CL_forCLANNAD.inc:1214` |
| `G[114]` | `ach:ACH_FIRST_LIGHT` | `seen9079.ss:348` |
| `G[115]` | `ach:ACH_ALL_LIGHTS` | `seen9079.ss:352` |
| `G[116]` | `ach:ACH_TRUE_END` | `seen6803.ss:651` |
| `G[120]` | `ach:ACH_GAMEBOOK` | `seen0555.ss:258` |
| `G[121]` | `ach:ACH_JET_SAITOU` | `seen0422.ss:1010` |

### RealLive v10002 on PC

Steam English and compatible Japanese PC releases, including Memorial Edition,
use little-endian RealLive containers. The first two unsigned 32-bit words
give the header length and version (10002). Bytes 8–23 hold Win32 SYSTEMTIME
as eight unsigned 16-bit fields in year, month, weekday, day, hour, minute,
second and millisecond order. The last three 32-bit header words repeat the
header length and give the original and compressed sizes. The payload begins
with those sizes in reverse order. Its compressed size includes that eight-byte
prefix and must match the remaining file length.

**Global save (`save999.sav`).** The header is 64–4096 bytes (164 in the
English sample), with the 16-byte `AVG_GLOBAL_SAVE\0` signature at offset 24.
The VisualArts LZSS stream has no XOR layer. The unpacked data starts with
2,000 signed 32-bit integers each for `intG` and `intZ` (16,000 bytes total).
The reader uses only `intG[0..1999]`. The current Light Orb count, 20 planner
clears and first awards, the `G[20]` tape counter and ten School Life answers follow the same rules as Siglus, including
the `G[1] === 1` requirement for carryover.

| RealLive source | Effect |
| --- | --- |
| `G[22]` | Set the Fuko Master mark (`seen1430`) to the verified save value. |
| `G[23]` or high score `G[1010] >= 64` | Set the 64HIT mark for Tomoyo’s 64-hit combo (`seen2511`, `seen9071`) to the verified save value. |
| `G[35]` | Replace Ushio’s mark (`after_story_1860`). |
| `G[42]` or `G[17]` | Replace the Amateur Baseball mark (`gunfight_0760`) when both inputs are binary. |
| `G[16] === 1` | Add Ryou’s Good Ending (`fujibayashi_0490`). Steam English sets this at `seen3505:1457`. Memorial Edition never writes it, so zero preserves the manual mark. |

`G[100..127]` contains CG and Dangopedia bitmasks. Even a value of 1 there
has no achievement meaning. RealLive supplies no verified persistent flags
for the Forbidden Route ending (`apr23_0560`), so its mark stays untouched.

**Slots (`save000.sav`–`save998.sav`).** The header is 512–8192 bytes
(2024 in the English sample). Only the header and size prefix are parsed.
The reader validates the timestamp and decodes the null-terminated Shift-JIS
slot title at bytes 156–411, falling back to the game title at bytes 28–155.
There is no scene identifier. English, Japanese and Chinese dates for April
14–26, including fullwidth digits, link to the corresponding Common Route
chapter. AFTER STORY and the shorter “After” link to AFTER STORY.

Folder scans ignore `AVG_SYSTEM` configuration files such as `REALLIVEEN.sav`
and `SIGLUSENGINE_STEAM.sav`. Selecting one alone gives an unsupported-file error.

### AFTER STORY carryover

Nagisa’s Good Ending stores School Life choices in `G[50..63]`
(`seen6514.ss:725–738`). AFTER STORY restores them at `seen6800.ss:8–21`.
Importing a verified global save with `G[1] === 0` (uncleared) clears the
stored School Life answers in `plannerHistoryAtom.school`. When `G[1] === 1`,
the import replaces all ten answers only if every field below is binary.
Missing or invalid values for `G[1]` or, on a cleared save, any required
field leave the stored answers unchanged.

A dash stores `null`—a skipped choice for choice records (`apr20_0210`,
`nagisa_0110`) or an unobserved flag for boolean observation records
(`nagisa_0520`, `nagisa_0930`, `nagisa_1250`, `nagisa_1280`). In Save Review,
`null` renders with the skipped-choice label for choice records and as No
(matching Yes when set) for observation records.
On every accepted archive, `G[57] = 1` holds exactly when one of `G[60]`
and `G[61]` is set. The positive answer must take precedence over the
`G[57]` fallback. This makes it equivalent to the ceremony test
`F[17] = 1` and `F[18] = 0` for Mei.
The first matching answer wins. At least one of its `flags` must be set,
every `require` flag must be 1 and every `absent` flag must be 0.
Both `G[51]` and `G[60]` must be binary even when `G[51]` is 0 and
neither observation applies.

| Question | Set flag and answer | Default |
| --- | --- | --- |
| `nagisa_1780` | 56 → `nagisa_1790` | `nagisa_1800` |
| `apr20_0210` | 55 → `apr20_0220`, 62 → `apr20_0230` | — |
| `apr22_0180` | 52 → `apr22_0190` | `apr22_0200` |
| `nagisa_0520` | 58 → `nagisa_0520` | — |
| `apr22_0310` | 59 → `apr22_0320` | `apr22_0330` |
| `apr23_1100` | 57 → `apr23_1110` | `apr23_1120` |
| `nagisa_0110` | 60 → `nagisa_0120`, 61 or 57 → `nagisa_0130` | — |
| `nagisa_0930` | 63 → `nagisa_0930` | — |
| `nagisa_1250` | 51 set and 60 absent → `nagisa_1250` | — |
| `nagisa_1280` | 51 set and 60 required → `nagisa_1280` | — |

At `seen6800.ss:10748`, helping Yoshino (`F[613]`) or clearing Ushio
(`G[35]`) calls entry 2 of `seen7100`. Without April 20 help, that scene
returns after the opening dialogue. Only choosing Help (`apr20_0220`)
unlocks Yoshino’s four menus and the chance to earn his Light Orb
(`after_story_0970`).

### Chart outcomes

Condition nodes check the current Light Orb count with `orbs` in
`conditionFormula`. Event nodes check event marks with `progressRequirement`.

- `after-story` `after_story_0460` is confirmed at 11 or more current orbs.
- `after-story` `after_story_1620` is confirmed at exactly 13 current orbs.
- `fuuko` `fuuko_0850` (“Fuko Master” achieved) is confirmed by the
  **Master** event mark.
- `tomoyo` `tomoyo_0520` (“Tomoyo’s 64-hit combo”) is confirmed by the
  **64HIT** event mark.

Goal-completion toggles and imported keys use the same marks, so both paths
produce the same chart state. The indicator is separate from the visited tick. A
missing mark never removes an edge or makes an unverified branch unreachable.

### Slot reports

Folder reports list all valid slots, newest first by the embedded timestamp, and
link each slot to its chapter. For Siglus, the
reader first looks up the scene name (case-insensitive, with an optional
`.ss` suffix). The `slotScenes` array in `data/save-bindings.json` lists each
scene once, with its primary chapter first and any other dates in order.
For example, `seen0415` calls `seen3415`, so both
link to April 15 even though the latter has no chapter script point.
The final two digits alone cannot identify the chapter. `seen5423` links
to April 23, while `seen5424` links to Yukine’s route. `seen6800` through
`seen6803` link to AFTER STORY.

Lean checks all 192 entries against the Steam VM. It follows both arms of
tests, call targets and continuations, and jumps from the program entries.
Reachable chapter anchors establish route and day boundaries. Unanchored
scenes inherit their callers’ or predecessors’ chapters. The route flag
`F[410]` links Kotomi’s later scenes to her route even when a common day
script calls them. This checks static chapter attribution without claiming
that every control-flow path is a playable history.

Three common-route encounters can occur a day late (`seen4415`, `seen5418`, and
`seen5421`), and seven shared route scenes also appear during April
common-route encounters (`seen1005`, `seen4420`, `seen6426`, `seen6444`,
`seen7100`, `seen7500`, and `seen7600`). For all ten reused scenes, the reader
exposes the possible chapters in `slotSectionCandidates` and leaves
`slotSectionId` unset unless the slot title disambiguates a unique chapter—a
matching April date, `AFTER STORY`, or `<route> route`. When a slot remains
ambiguous, the UI falls back to guide search instead of guessing a route link.

For an absent, unknown or unmapped transition scene (such as `seen0444` or
`seen9999`), the reader checks the normalized slot title for the same dates and
AFTER STORY titles as RealLive. If neither field resolves, the reader offers guide search alongside the
available metadata.

The report shows the save date, title and, for Siglus slots such as
`0000.sav`, scene name. This is reference information only. The 256 local
Siglus slot flags are not interpreted, and a slot import does not change
guide progress. A scene name identifies neither an
instruction within the scene nor the menu choices that brought the player
there. A slot's displayed metadata is therefore not a route-planning starting
state. A planner must obtain the relevant history separately or show the
ambiguity instead of selecting a branch on the player's behalf. The checked
April 24 regression in [`Checks/AprilHistory.lean`](../formal/Checks/AprilHistory.lean)
goes further: two legal runs reach the same complete VM state at scene 424,
PC 488, but retain different guide-relevant histories. Decoding local
registers alone would not resolve that case.

### `read.sav`

`read.sav` stores which dialogue text has been displayed. That is not route or
event completion, so the guide does not import it. Folder scans note its presence without reading its contents.

## Import behaviour

The review lists changes to verified facts, including additions, removals
and the old and new held counts. Existing marks have no reliable provenance.
A conflicting mark is described as local and kept by default. Uncheck **Keep
local record** to accept the save's value. The button counts the changes
that will be applied. It stays disabled if every difference is retained.

The review recomputes achievement status after each selection. Removing a
separate achievement mark can leave the achievement unlocked through other
progress, such as a retained first award. The blank-save notice describes
the file before merging any local records.

Count a shared Fuko clear with any affected endings as one decision. Keep
the derived clear marker with those endings. Nagisa’s clear and all affected
School Life answers also form one decision. A lower held count and the Fuko
Master event are independent. A newly read file replaces the pending review.
If a concurrent edit changes the proposed actions, review them again before
applying. Unrelated edits survive the sync.

- Both engines replace verified values for 20 clears and first awards and
  track the tape counter separately from the 12 School Life clears.
- Both engines set Fuko Master (`Master`) and `64HIT` to the save’s verified values.
  True adds the mark. Accepting a verified false clears the mark and can re-lock
  dependent outcomes or achievements. Unknown or nonbinary event states leave
  the corresponding marks unchanged.
- Siglus can replace four additional ending and event marks together with
  their visited ticks. It also syncs seven independent Steam achievement keys.
- RealLive can replace the Ushio and Amateur Baseball marks and can add Ryou.
  It leaves every `ach:*` mark untouched.
- Both engines remove all three Fuko ending marks when you accept `G[2] === 0` and
  preserve them when `G[2] === 1` or the flag is missing. Both engines
  preserve other manual marks.
- A valid saved orb count replaces the current count exactly, including a lower
  count after the game spends an orb. An unknown count leaves the count alone.
- Unavailable flag values leave the corresponding marks alone.
- A folder containing no supported saves shows a localized error.
- The collection list shows first awards independently of the current balance. Spending a Light Orb leaves the source marked as collected.

The browser stores marks and the held count in `clannad:progress`. The
`clannad:lastSaveSync` entry contains only the filename, sync time, orb count
and School Life clear count. The planner stores the target, overlay preference,
run history and checked steps in `clannad:plannerTarget`, `clannad:plannerOverlay`,
`clannad:plannerHistory` and `clannad:plannerChecklist`. These entries stay in
local storage. A reading bookmark in `clannad:readingBookmark` stores just
the selected choice menu ID. Reading or syncing a save never moves it. The
guide never persists or uploads raw save bytes.

## Siglus format evidence

The container and compression details were checked with
[Jirehlov/SiglusSceneScriptUtility](https://github.com/Jirehlov/SiglusSceneScriptUtility)
0.5.9 (`siglus-ssu -a` on copies of the installed files). That project is
dual-licensed under the Unlicense or 0BSD. The parser here is a small browser
implementation of the same documented format; it does not run the utility.

The verified current layout is:

- `global.sav`: 12-byte header, XOR-obfuscated LZSS payload, fixed `G`/`Z` int
  arrays, message and name string arrays, then the remaining tables.
- Slot save: 40-byte timestamp header, seven fixed strings, 256 slot ints,
  payload size, then the XOR-obfuscated LZSS payload.
- The XOR table and LZSS framing are Siglus format data, not game content.

The 64-hit and Fuko Master meanings come from the installed
`SceneZH.pck` original sources. The Japanese comments in `_CL_sys01.inc` name
`G[22]` as `@風子マスター` and `G[118]` as the 64-hit achievement; `G[0]` is
`@光`, the orb count.

## Checks

Synthetic checks, with no save content in the repository:

```sh
pnpm exec vitest run scripts/test/save-*.test.ts
```

The browser check imports a RealLive folder and checks the April 16 link,
three ending marks, Tomoyo’s 64-hit combo and Sanae’s Light Orb. It also
imports a synthetic Siglus folder, follows the April 15 link for `seen3415`,
verifies all four slots (`0000.sav` through `0003.sav`) and four ending and event
marks, and plans Sanae’s Light Orb using the imported choices.
Separate imports check that Siglus syncs all seven Steam achievement keys and
RealLive preserves them.
It rejects a wrong extension before `File.arrayBuffer`, rejects an
invalid `.sav`, imports a lower verified count, verifies both orb thresholds and
the manual/imported event outcomes in all three languages, and checks that
unrelated visits and event marks survive import. Two synthetic slots with the same displayed
metadata and different opaque values leave all progress unchanged. When `CLANNAD_SAVE_SAMPLES` is set it also imports
the real `global.sav`:

```sh
pnpm build
CLANNAD_SAVE_SAMPLES=/path/to/copied/saves pnpm test:e2e --project=save
```
