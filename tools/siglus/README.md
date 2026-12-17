# Headless CLANNAD walkthrough runner

Run from the repository root with the Chinese Steam edition (build 6751983).
Each invocation starts with isolated progress. A campaign can return to the
title several times in one session. Keep assets, binaries and journals local.

## Build

Use Python 3.12+, Zig 0.14.1 (included in the requirements), and the project's
Node version and dependencies for guide inputs. Set `$game` to the installation
directory in your shell. Keep the original media, font and configuration intact.

```sh
python -m pip install -r tools/siglus/requirements.txt
python -B tools/siglus/build.py "$game" --fetch-freetype
```

The default target is the host OS. Repeat `--target` for cross-builds such as
`aarch64-macos` and `x86_64-linux-musl`. For an offline build place the pinned
`freetype-2.13.3.tar.xz` in `out/native-probe/` and omit `--fetch-freetype`.

For the optional Windows x86 reference, install MSVC x86 tools and the Windows SDK.

```powershell
python -B tools/siglus/build.py "$game" --reference --fetch-freetype
```

## Check targets and campaigns

```sh
python -B tools/siglus/probe.py "$game" --guide misae_0140 --expect ach_misae --summary
python -B tools/siglus/probe.py "$game" --guide misae_0140 --expect ach_misae --flow
python -B tools/siglus/probe.py "$game" '@tools/siglus/school.args' --summary
python -B tools/siglus/probe.py "$game" '@tools/siglus/true-end.args' --summary
python -B tools/siglus/probe.py "$game" '@tools/siglus/refusal.args' --summary
```

Use `--flow` (optionally with `--json`) for a concise walkthrough audit stream
(scene names, live prompts, menus, picks, progression variable changes, and
outcomes). In `--interactive` mode, type `save`, `restore`, `drop`, or
`save-file PATH` at any menu to branch without restarting from frame zero.

For After Story or late-game audits, save a reusable native snapshot once and
resume from it in subsequent runs:

```sh
python -B tools/siglus/probe.py "$game" '@tools/siglus/school.args' --save-state out/native-probe/after-school.sigsnap --summary
python -B tools/siglus/probe.py "$game" --load-state out/native-probe/after-school.sigsnap --title 3 --guide after_story_1860 --flow
```

On Windows, prepare plans, record both hosts in a journal, then evaluate
the recorded outcomes offline. Inspect per-run goals and input mismatches.
A planner status alone cannot establish that the target was reached.

```sh
cases=out/native-probe/cases.json
db=out/native-probe/paired.db
python -B tools/siglus/cases.py prepare "$cases" --campaign tools/siglus/true-end.args --campaign tools/siglus/refusal.args
python -B tools/siglus/cases.py run "$game" "$db" "$cases"
python -B tools/siglus/outcomes.py "$db" "$cases" out/native-probe/outcomes.json
```

## Record and check portable references

On Windows, `--compare` stops at the first disagreement between the reference
and native hosts. Record their agreed event digests to a new file.

```sh
python -B tools/siglus/probe.py "$game" '@tools/siglus/true-end.args' --compare --epoch 1797420000 --record-reference out/native-probe/campaign.sigref --summary
```

Copy the digest to another host with the same game build, guide revision,
time zone and input settings. The checker uses the recorded clock seed.
Supply the same inputs because the digest contains no game state or inputs.

```sh
python -B tools/siglus/probe.py "$game" '@tools/siglus/true-end.args' --check-reference out/native-probe/campaign.sigref --summary
```

For campaign histories, record with both hosts on Windows, then replay the
journal locally or on another native build. Use a separate journal for each
timed return schedule. The JSON contains a hex `buttons` string and `returns`
pairs of one-based input position and frame delay.

```sh
python -B tools/siglus/walk.py "$game" "$db" tools/siglus/true-end.args --export out/native-probe/help.sigref
python -B tools/siglus/walk.py "$game" "$db" tools/siglus/true-end.args --native-only
python -B tools/siglus/timed.py "$game" out/native-probe/timed.db out/native-probe/return-light.json --rewind
python -B tools/siglus/timed.py "$game" out/native-probe/timed.db out/native-probe/return-light.json --native-only
```

Freeze a paired journal before transferring it. Put one recorded hex history
per line in `paths.txt`. Replay checks shared prefixes and rejects unknown paths.
Keep the progress file separate. It is bound to the snapshot and native binary.

```sh
python -B -c "import sys; sys.path.insert(0, 'tools/siglus'); from journal import Journal; Journal(sys.argv[1], readonly=True).snapshot(sys.argv[2])" "$db" out/native-probe/frozen.db
python -B tools/siglus/explore.py "$game" out/native-probe/frozen.db --replay --paths out/native-probe/paths.txt --native-only --resume out/native-probe/progress.db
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
python -B tools/siglus/test_checkpoint.py "$game"
```
