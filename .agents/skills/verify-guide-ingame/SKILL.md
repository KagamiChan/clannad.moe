---
name: verify-guide-ingame
description: Audit and challenge the clannad.moe walkthrough (text reading view, flowchart view, condition cards, notes, save-point recommendations, and path planner) by playing the real CLANNAD game headlessly via tools/siglus/. Use when asked to verify website walkthrough content against actual game behavior, test what-if branches or save points, or investigate flow discrepancies on Windows, macOS, or Linux.
---

# Verify Walkthrough Against the Real Game

Use `tools/siglus/` to run the Steam Chinese edition of CLANNAD (build 6751983) headlessly on Windows, macOS, or Linux—with no Steam login, save-file management, or GUI/OCR.

The Lean/BDD formal verifier already checks bytecode reachability. Use this runner to audit **the walkthrough's understanding of the game and player flow**: what menus, prompts, disabled options, loops, dialogs, movies, flags, Light Orbs, and endings a real player actually encounters when following the website's text view and flowchart view.

## Guardrails (Required)

1. **Blind player perspective—read the rendered website, NOT local source/JSON**:
   - Audit directly against the rendered website (live `https://clannad.moe` or a local preview server via browser/Playwright—inspecting the **text reading view**, **flowchart view + detail drawers**, and **Companion / Save Points UI**).
   - **Do NOT read `data/`, `packages/web/src/`, `packages/core/src/`, `scripts/`, or `formal/` during the audit.** Whatever a player can actually see on the page is the walkthrough under test. Only inspect local data/code *after* finding a concrete player-facing problem (if needed to locate the exact node ID or file an issue).
   - Focus on real player comprehension and usability: unclear prose, misleading flowchart wires/badges/collapses, buried or missing caveats, broken save-point advice, and mismatches against live gameplay—not bytecode reachability already proven by Lean.
2. **Reuse snapshots and in-session checkpoints**:
   - For multi-branch, condition-card, or save-point checks within a route, save a reusable entry/fork snapshot once (`--save-state out/native-probe/snapshots/<route>-<point>.sigsnap`) or use `save` / `restore` / `drop` in `--interactive --flow`.
   - Note that `--guide` plans a full run from the title screen; when resuming from a mid-route `.sigsnap`, feed the remaining steps via `--interactive --flow` (option numbers or exact labels as read from the webpage).
   - For **any** After Story audit, always reuse (or capture once) `out/native-probe/snapshots/after-school.sigsnap`. Never replay 10 School Life runs per After Story check.
   - Parallel audits are safe: `probe.py` isolates each run. Give each worker distinct snapshot filenames under `out/native-probe/snapshots/<route>-*.sigsnap`, and prefer in-session `save`/`restore` over keeping dozens of large (~280 MB) temporary `.sigsnap` files on disk.
3. **No custom batch frameworks**: Use the existing `tools/siglus/probe.py` CLI (`--flow`, `--interactive`, `--save-state`, `--load-state`, and `--reference` / `--compare` on Windows for final arbitration). Do not build new SQLite crawlers, batch runners, or exhaustive tree walkers.
4. **Read literally**. Predict the outcome from the site's legend and visible instructions before playing. Do not infer what the author meant. Accept a simplification only if the notes, drawer or condition explanation makes it clear and accurate where the player needs it.
5. **Vary the history**. `--guide` satisfies upstream prerequisites automatically. Use it for a baseline. To challenge a prerequisite, start before the choice that sets it.

## Audit Playbook

1. **Open the rendered page**: Open the target chapter on the website (both **Text Reading view** and **Flowchart view**, plus Companion / Save Points if enabled) without peeking at `data/`, `packages/web/src/`, or `packages/core/src/`.
2. **Prepare contrasting runs**. Capture or reuse a checkpoint before the earliest relevant decision, even if it falls in a previous chapter.
   - Record the baseline menus and outcome. Restore, then manually skip, decline or take an alternate branch. Carry that history across days or chapters without replanning.
   - Follow the same later choices where available. Check whether a menu still appears despite a missed prerequisite and whether a favorable answer still leads to an early title return.
   - Replay the negative and skipped paths too. Compare each with the guide through the next decision and the claimed outcome.
3. **Play strictly from what the webpage shows**:
   - Follow the text view and flowchart view in `probe.py --interactive --flow` (or `--guide ... --until MENU_ID --interactive --checkpoints --flow` to jump straight to a complex prerequisite menu on either backend) using only the labels, wires, badges, drawers, and save-point hints visible on the webpage.
   - Audit **every node completely**, not just mainline menus:
     - **Primary content**: titles, menu prompts, option order/labels/enabled states, route/event/orb badges.
     - **All comments & notes**: inline aside notes, drawer summaries, cautions, event notes, rules, and Condition Basis explanations—challenge every factual claim and its counterfactual/negative case in-game.
     - **All inter-node connections & logical relations**: flowchart wires, retry/return edges, both arms of condition cards (including skipped-menu explanations), and cross-chapter links/recovery targets.
     - **Multilingual parity (ZH / EN / JA)**: when auditing EN or JA, read every chapter's prose, notes, condition cards, and drawers with the same rigor as ZH to catch dropped prerequisites, inverted mechanics, or terminology drift.
   - Note every point where a real player would hesitate, misclick, get confused by flowchart layout/wires, or hit a live menu/outcome that contradicts the webpage.
4. **Arbitrate & report**: Confirm surprising engine behavior on Windows with `--reference` or `--compare`. Describe what the player saw and where on the page. Include the reproduction details in section 5.

## 1. Check the Local Runner and Game Path

Ask for or locate the local CLANNAD installation directory (`$game`, containing `SiglusEngine_Steam.exe`, `SceneZH.pck`, `GameexeZH.dat`, and `dat/NotoSansMonoCJKsc-Regular.otf`).

`tools/siglus/probe.py` supports two headless backends with the same CLI and audit output:
- **Native runner** (default, Windows / macOS / Linux): `out/native-probe/<target>/siglus[.exe]`. Best for everyday audits and reusable cross-process `.sigsnap` snapshots.
- **Original x86 engine** (`--reference`, Windows only): `out/native-probe/dispatch_probe.exe`. Loads and drives the unmodified `SiglusEngine_Steam.exe` headlessly; use it directly (`--reference`) or alongside the native runner (`--compare`) to rule out any runner discrepancy on Windows.

If the needed binary is not built yet, build it once from the repository root:

```sh
python -m pip install -r tools/siglus/requirements.txt
python -B tools/siglus/build.py "$game" --fetch-freetype

# Optional on Windows (requires MSVC x86 tools + Windows SDK):
python -B tools/siglus/build.py "$game" --reference --fetch-freetype
```

Keep all game assets, binaries, snapshots, and logs local under the ignored `out/native-probe/`. Never commit them.

## 2. Run Flow Audits (`--flow`)

Use `--flow` (add `--json` for structured JSONL) to get a compact, readable trace of real gameplay: scene transitions (with script scene names), live prompts immediately before each menu, full ordered menu options with `enabled` flags, ranked panels (`panel`), story dialogs (`dialog`), chosen inputs, Light Orb / clear-flag transitions, achievement requests, movie waits (`skip=0/1`), and title returns.

```sh
# Audit a single guide target from a clean start (~1 min per School Life route)
python -B tools/siglus/probe.py "$game" --guide misae_0140 --expect ach_misae --flow

# Structured JSONL for programmatic diffing against website data
python -B tools/siglus/probe.py "$game" --guide tomoyo_0950 --flow --json

# Test a literal manual choice sequence (1-based button indices; stops at the next live menu)
python -B tools/siglus/probe.py "$game" 1 2 1 1 --flow

# On Windows, run the same audit directly on the original x86 executable (or --compare both)
python -B tools/siglus/probe.py "$game" --reference --guide misae_0140 --expect ach_misae --flow
python -B tools/siglus/probe.py "$game" --compare --guide misae_0140 --expect ach_misae --flow
```

Add `--watch BANK:INDEX` (e.g. `--watch F:128`) whenever a condition card or note mentions a specific flag outside the default progression set (`--flow` retains default progression/Light Orb watches automatically).

Use `--history 20 --flow` to inspect speakers and narration at route returns or unanswered menus. Check the preceding lines when the prompt is only punctuation. Keep transcripts local and cite scene and line coordinates in findings.

Use `--lang ja` for live Japanese database text or `--lang en` for guide-mapped choices. For independent English evidence, add `--english-dir PATH` with extracted `PATH/english/SEEN*.org`. English mode keeps Chinese dialogue. Check `source`, `promptLang` and `textLang` before claiming localization discrepancies. Unresolved lines remain Chinese.

## 3. Test Save-Points, What-If Branches, and After Story Quickly

### In-session branching (`save` / `restore` / `drop`)

Use `--interactive --flow` to play to a decision or recommended save point, save an in-memory checkpoint, try branch A, rewind, and try branch B in one process (seconds instead of restarting from frame 0). This works on both backends; pass `--checkpoints` explicitly when using `--reference`:

```sh
python -B tools/siglus/probe.py "$game" --interactive --flow
python -B tools/siglus/probe.py "$game" --reference --interactive --checkpoints --flow
# Reach a target menu with planned prerequisites, then take over interactively:
python -B tools/siglus/probe.py "$game" --reference --guide tomoyo_0950 --until tomoyo_0020 --interactive --checkpoints --flow
```

Supported stdin commands at live menu prompts:
- `<number>` or exact enabled option label: select that option
- `history` or `history N` (default 20, range 1–1000) shows recent messages without advancing. Also works at a paused title. Pass `--history N` to keep the final interactive title open without a checkpoint.
- `<number>@<delay>`: select option and trigger a mid-scene right-click return to title after `<delay>` frames
- `save` / `restore` / `drop`: push, rewind to, or pop an in-memory checkpoint
- `save-file <path>`: write a reusable persistent disk snapshot at the current live menu (standalone native runner only)
- Blank line / EOF: stop cleanly at the current menu

### Persistent snapshots for After Story and late-game routes (native runner only)

Do not replay 10 School Life runs every time you audit After Story. Capture a verified post-School-Life snapshot once, then resume from it in under a second:

```sh
# Record once after 10 real School Life playthroughs
python -B tools/siglus/probe.py "$game" '@tools/siglus/school.args' --save-state out/native-probe/snapshots/after-school.sigsnap --summary

# Resume After Story from that saved title (entry 3 = After Story) and supply choices interactively or via stdin
python -B tools/siglus/probe.py "$game" --load-state out/native-probe/snapshots/after-school.sigsnap --title 3 --interactive --flow
```

You can also capture a snapshot at any exact planned menu node in one command using `--until MENU_ID` (supports multi-run `--guide` and `+` constraints; note that snapshots are saved at that live menu, after any preceding scene dialogue):

```sh
python -B tools/siglus/probe.py "$game" --guide tomoyo_0950 --until tomoyo_0020 --save-state out/native-probe/snapshots/tomoyo-first-menu.sigsnap --summary
python -B tools/siglus/probe.py "$game" --guide misae_0140 --guide 'apr18_0870+tomoyo_0950' --until apr18_0290 --save-state out/native-probe/snapshots/custom.sigsnap --summary
```

Snapshots are SHA-256 integrity-checked and preserve real play history only; never fabricate progress to claim reachability.

## 4. Audit Checklist: Text View & Flowchart View vs. Live Game

When reviewing a route or section on the website (both the chapter reading view and the flowchart view), verify:

### Decisions and consequences

1. **Menu fidelity**. Compare menu sequence, localized labels, button order and enabled states with live play.
   - Read the title and summary before choosing. Compare them with the live prompt and preceding scene. Flag actions or encounters described as already having happened if they depend on the pending choice.
   - Compare numbered prose steps with live button indices. Flag ambiguous numbering when the orders differ.
2. **Omitted or hidden stops**: Does the live game offer extra menus, hidden retries, ranked-panel re-entries (`panel=1`), or story confirmation dialogs (`dialog=6`) that the text or flowchart skips over?
3. **Loops and return edges**: When a choice loops back to a hub menu (e.g. ranked panels or classroom search), does the guide accurately describe the loop and exit condition?
4. **Conditions and skips**. Test both arms with controlled histories. Verify each trigger, skip cause and destination.
   - For every skip badge and every use of a shared explanation, trace the incoming gates separately at that card.
   - Can a player reach this card in each listed case, including “not triggered” or “earlier menu never appeared”? Flag cases excluded by the incoming gates and mutually exclusive requirements presented as simultaneous.
5. **Cross-playthrough state and Light Orbs**: Confirm stated Light Orb awards/consumptions (`G:0`), route clears, After Story unlocks (`afterStory: true`), and carried School Life choices (`F:613`, etc.) actually transition as described.
6. **Save-point & recovery advice**: Follow the exact save/rewind workflow recommended on the site using `save`/`restore` and verify the player can actually recover the claimed endings/events without missing prerequisites.
7. **Route and outcome badges**. Test each symbol (`+`, `−`, etc.) against its legend. For a claimed route exit, check chapter entry and eligibility for a good ending separately.
8. **Variant links**. Follow each shortcut alongside the expanded example. Check whether the shortcut bypasses an intermediate card explaining a route consequence that also applies to that variant.
9. **Dialogue and outcomes**. Use `--history N` or interactive `history [N]` after each branch to verify who speaks, appears or acts. A nomination or an opened menu alone establishes none of these.

### Presentation and navigation

- **Spoiler Shield**. Enable it and check that hidden character and ending names stay hidden.
  - Compare distinct targets and route badges side by side on each card and in its drawer. Flag identical placeholders that make them indistinguishable.
- **Keyboard focus**. Open a drawer by click and press Esc. Check that focus returns to the opener.
  - Repeat on direct navigation and after refreshing deep links (`?node=` and `#`). Without an opener, verify focus lands on a usable target in the chart.
- **Arrow keys**. Navigate dense columns in both directions. Check that focus stays visible and reaches the intended neighbors.
- **Mobile framing**. Load a narrow viewport (e.g. 390 × 844) at the default scale. Before panning or zooming, check that all options at the first fork are visible and unclipped.
- **Markdown and LLM use**. When auditing text for standalone or model use, sample `/{lang}/guide-markdown/{sectionId}`. Find chapter links in `/llms.txt`. Check for a spoiler notice at the top of each file, consistent link formats across files and working destinations. Read individual cards in isolation to find missing prerequisites.

## 5. Reporting Findings

- Classify each discrepancy clearly: **guide text/data**, **flowchart/UI presentation**, **path planner**, or **runner/environment**.
- For every finding, record the expected and observed behavior.
  - **Gameplay or engine**. Include the site's claim, a minimal `probe.py` command with any required snapshot, and the relevant live output.
  - **Presentation or UI**. The page URL, browser viewport dimensions, and interaction steps are sufficient.
- Do not modify guide data or the website planner during a pure audit unless the user explicitly asks to fix them.
- Never commit bulk game dialogue transcripts or game-script dumps (follow `AGENTS.md`).
