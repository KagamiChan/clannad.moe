# Headless CLANNAD walkthrough runner

Run from the repository root with the Chinese Steam edition (build 6751983).
Each invocation starts with isolated progress. A campaign can return to the
title several times in one session. Keep assets, binaries and snapshots local.

Two headless backends share the same `probe.py` CLI and event format:
- **Native runner** (default, Windows / macOS / Linux): cross-platform AOT port
  of `SiglusEngine_Steam.exe`; supports `--flow`, `--interactive`, in-memory
  checkpoints, and cross-process disk snapshots (`--save-state` / `--load-state`).
- **Original x86 engine** (`--reference`, Windows only): loads and drives the
  unmodified `SiglusEngine_Steam.exe` headlessly without Steam or a window;
  supports `--flow`, `--interactive --checkpoints`, and `--compare` frame-by-frame
  verification against the native runner (disk snapshots are native-only).

## Build

Use Python 3.12+, Zig 0.14.1 (included in the requirements), and the project's
Node version and dependencies for guide inputs. Set `$game` to the installation
directory in your shell.

```sh
python -m pip install -r tools/siglus/requirements.txt
python -B tools/siglus/build.py "$game" --fetch-freetype
```

The default target is the host OS. Repeat `--target` for cross-builds such as
`aarch64-macos` and `x86_64-linux-musl`. For an offline build place the pinned
`freetype-2.13.3.tar.xz` in `out/native-probe/` and omit `--fetch-freetype`.

For the optional Windows x86 original-engine host (`dispatch_probe.exe`),
install MSVC x86 tools and the Windows SDK.

```powershell
python -B tools/siglus/build.py "$game" --reference --fetch-freetype
```

## Minimal native installation

For walkthroughs, point `$game` at a directory containing just
`SiglusEngine_Steam.exe`, `GameexeZH.dat`, `SceneZH.pck` and the complete
`dat/` directory, including the DBS tables and `NotoSansMonoCJKsc-Regular.otf`.
Use the same build and campaign commands as for the full installation.

When all six media directories (`g00/`, `gan/`, `bgm/`, `koe/`, `mov/`, `wav/`)
are absent, the native runner creates temporary images, animation data and
silent audio outside the game directory. It preserves title button hit boxes
and the opening and ending movie timelines. Snapshots can be resumed in a fresh process
with the same installation mode. The runner removes temporary media on exit.

```sh
python -B tools/siglus/probe.py "$game" --interactive --history 5 --lang ja
python -B tools/siglus/probe.py "$game" --save-state first-menu.sigsnap --summary
python -B tools/siglus/probe.py "$game" --load-state first-menu.sigsnap 1 --summary
```

If any media directory is present, the runner uses real resources throughout.
Use the full installation for `--media-check`, `--reference` and `--compare`.

## Check targets and campaigns

List targets with `node tools/siglus/guide.ts --targets`. Use `--expect` to
check an actual achievement request or variable change on return to the title.

```sh
python -B tools/siglus/probe.py "$game" 1 2 1 --flow
python -B tools/siglus/probe.py "$game" --interactive --checkpoints --flow
python -B tools/siglus/probe.py "$game" --guide misae_0140 --expect ach_misae --summary
python -B tools/siglus/probe.py "$game" --guide misae_0140 --expect ach_misae --flow
python -B tools/siglus/probe.py "$game" '@tools/siglus/school.args' --summary
python -B tools/siglus/probe.py "$game" '@tools/siglus/true-end.args' --summary
python -B tools/siglus/probe.py "$game" '@tools/siglus/refusal.args' --summary

# On Windows, audit directly against the original x86 executable:
python -B tools/siglus/probe.py "$game" --reference --guide misae_0140 --expect ach_misae --flow
python -B tools/siglus/probe.py "$game" --reference --interactive --checkpoints --flow
python -B tools/siglus/probe.py "$game" --reference --guide tomoyo_0950 --until tomoyo_0020 --interactive --checkpoints --flow
```

The refusal campaign keeps the April 20 refusal in School Life and replays
Nagisa's route with the invitation accepted to unlock the remaining Light Orb.
The replay ends with `+dialog-left` to confirm replacing the saved School Life
choices. An unexpected confirmation still stops the guide.

Use `--flow` (optionally with `--json`) for a concise walkthrough audit stream
(scene names, live prompts, menus, picks, progression variable changes, and
outcomes). At an interactive menu, enter a number or exact option text.
Use `save` to push a checkpoint, `restore` to revisit it, and `drop` to pop it
(`--interactive` enables in-memory checkpoints automatically on the native
runner; pass `--checkpoints` explicitly with `--reference`). Use
`save-file PATH` for a persistent snapshot. Disk snapshots require a standalone
native run. An empty input stops at the current menu.

### Inspect dialogue and localized choices

```sh
python -B tools/siglus/probe.py "$game" --guide misae_0140 --lang ja --history 10 --flow
python -B tools/siglus/probe.py "$game" --guide tomoyo_0950 --until tomoyo_0020 --history 10 --flow
python -B tools/siglus/probe.py "$game" --lang en --english-dir "$audit" --interactive --flow --json
```

At a menu, dialog, panel or paused title, enter `history` (20 entries) or
`history N` (1–1000). The game retains up to 256 entries in this build.
`--history N` also prints them on each route return and at the final unanswered
menu. It keeps the final interactive title open until blank input or EOF.
The host copies the last nonempty ring before the game clears it at the title.
Use `--compare` for live comparisons. Automatic history is incompatible with
`--summary`, `--record-reference`, `--check-reference` and `--media-check`.

`--lang zh` is the default. Both localized modes use Node and accept displayed
labels or button numbers. Guide clicks still match enabled Chinese buttons.
Panel ranks come from the live label.

- `ja` reads the loaded Steam `dat/text*.dbs` tables. Choices use the menu
  serial and a Chinese label check. Dialogue uses exact Chinese text, adjacent
  messages and the first choice serial to resolve repeated lines.
- `en` maps choices from the guide catalog (`source=guide`). With
  `--english-dir PATH` the runner verifies the corresponding selection sites
  in `PATH/english/SEEN*.org` and displays the script labels (`source=SEEN`).
  Prompts and dialogue stay in Chinese.

Unresolved text stays in Chinese. Check `textLang` on history and localized
options, and `promptLang` on flow menus. Speakers come from the live Chinese
log. Keep dialogue output local and out of version control.

### Resume a campaign

For After Story or late-game audits, save a reusable native snapshot once and
resume from it in subsequent runs:

```sh
python -B tools/siglus/probe.py "$game" '@tools/siglus/school.args' --save-state out/native-probe/snapshots/after-school.sigsnap --summary
python -B tools/siglus/probe.py "$game" --load-state out/native-probe/snapshots/after-school.sigsnap --title 3 --interactive --flow

# Capture a snapshot at any exact planned menu in one command:
python -B tools/siglus/probe.py "$game" --guide tomoyo_0950 --until tomoyo_0020 --save-state out/native-probe/snapshots/tomoyo-first-menu.sigsnap --summary
python -B tools/siglus/probe.py "$game" --guide 'apr18_0870+apr20_0230+tomoyo_0950' --until apr18_0290 --save-state out/native-probe/snapshots/custom.sigsnap --summary
```

## Record and check portable references

On Windows, `--compare` stops at the first disagreement between the reference
and native hosts. Record their agreed event digests to a new file.

```sh
python -B tools/siglus/probe.py "$game" '@tools/siglus/true-end.args' --compare --epoch 1797420000 --record-reference out/native-probe/campaign.sigref --summary
```

Copy the digest to another host with the same game build, guide revision,
time zone and input settings. The checker restores the recorded clock seed
and ordered watch list automatically. Supply the same inputs because the
digest contains no game state or inputs.

```sh
python -B tools/siglus/probe.py "$game" '@tools/siglus/true-end.args' --check-reference out/native-probe/campaign.sigref --summary
```

## Tests

Offline tests skip live engine cases.

```sh
python -B -m unittest discover -s tools/siglus -p "test_*.py"
python -B tools/siglus/native/test_generate.py
```

With local assets, run the native suite on the host. The differential and
paired checkpoint tests require the Windows reference.

```sh
python -B tools/siglus/test_engine.py "$game"
python -B tools/siglus/test_engine.py "$game" --compare
```
