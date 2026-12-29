# Repository Architecture

Overview of the active components in `clannad-dot-moe`. For coding conventions and editorial/proof policies, see [../AGENTS.md](../AGENTS.md).

## Top-Level Layout

| Path | Role |
| --- | --- |
| `packages/core/` | Shared guide schemas, game rules, save parsing and planner logic. Node and Vite resolve `@clannad/core/*` directly to TypeScript sources. |
| `packages/web/` | Interactive React/Vite/Cloudflare Workers web application (ZH / EN / JA) and browser save importer. |
| `data/` | Canonical guidebook graph data (`sections/`, `menus.json`, locale strings, `manifest.json`) and read-only provenance records (`data/provenance/`). |
| `formal/` | Lean 4.16.0 compiler, game VM semantics, kernel proofs, and guidebook verifier. |
| `scripts/planner/` | Checked guide loader, planner compiler, Lean graph export and negative controls. |
| `scripts/web/` | Guide and search generation, validation, geometry checks and Steam wording audits. |
| `scripts/test/` | Vitest suites running in Node (`pnpm test`) and fixtures shared with Playwright. |
| `e2e/` | Playwright Test specs, fixtures, and page objects for HTTP responses, reader interactions, offline access, save imports, and rendered chart layouts. |
| `playwright.config.ts` | Configures the HTTP, browser, save, and chart projects and their shared local Workers preview. |
| `tools/` | Offline Python exploration scripts (`quotient_explorer.py`, `symbolic_reachability.py`) and the headless CLANNAD walkthrough runner under `tools/siglus/` (cross-platform native runner + Windows x86 original-engine harness). |
| `guidebook/` | Read-only archive of the original 2008 static HTML guidebook. |
| `docs/` | Durable reference documentation (`architecture.md`, `save-reading.md`, `steam-script-audit.md`) and read-only historical archive (`docs/archive/`). |

## Web & Data Layer

- `data/` is the single runtime source of truth consumed by `packages/core/` and `packages/web/` (provenance files under `data/provenance/` are documentation-only and never imported at runtime).
- `packages/web/` uses `@clannad/core/save` to parse SiglusEngine 2.0 and RealLive v10002 `.sav` files in the browser (see [Save reading](save-reading.md)) and updates verified Light Orb counts and event marks without uploading files.
- The common route has 13 daily sections under `public/apr-14` through `public/apr-26`. Each of the 11 personal routes occupies one section named for the route. The section ID determines the JSON path, locale path, and guide URL.
- Node IDs use a section prefix and a four-digit number in increments of ten. Each edge ID joins its source and target IDs with `--`. A hidden node remains part of the verified graph. The chart connects its visible predecessors to its visible successors.
- A condition card declares `conditionRef`, `conditionFormula`, or an explicit `conditionBasis` when there is no separate historical proof or formula (such as formula-less `routeState` jump markers or `retired` removals). For formula-backed condition cards, the basis (`counter`, `aggregate`, `routeState`, or `sourceGuard`) is derived deterministically from `conditionFormula` and `data/save-bindings.json`, and declaring `conditionBasis` alongside `conditionRef` or `conditionFormula` is rejected. A basis does not add evidence or waive the graph checks for the card's branches.
- Legacy 2008 page numbers are retained only as historical display/provenance metadata—not as a design constraint to extend.

### Guide generation

`node scripts/web/generate-guide.ts` loads the checked guide once and writes derived JSON under the ignored `packages/web/src/generated/` directory. Tests, production builds and Storybook builds run generation automatically. Run `pnpm build` before `pnpm typecheck` to generate the guide data, translations and route tree.

Neutral sections, localized menu strings, the manifest and the manual stay in `data/` as ordinary JSON modules. Generated localized section references and `skip-paths.json` also use ordinary module imports.

The generator compacts each locale's `node-index-<lang>.json` and `guide-search-<lang>.json`. The loaders restore their in-memory representations with `hydrateNodeIndex` and `hydrateSearchIndex`, respectively. The home page uses a separate `resume-index-<lang>.json` under 5 KiB for node progress and planner targets. A synced save or Steam achievement alone requires no index.

For these three indexes, the enriched `menus.json` and the planner graph in `planner-data.json`, Vite's `?url&no-inline` emits static JSON files under `/assets/`. The client fetches them on demand and parses them with `response.json()`. During SSR the loaders import the JSON modules directly.

The dev and Storybook commands start the generator with `--watch` in a Node worker and wait for its initial snapshot before starting the server. Every burst of changes under `data/` triggers a complete, serialized recomputation. Validation errors leave the previous snapshot available. Only byte changes and stale file removals reach Vite's native watcher. Run `node scripts/web/generate-guide.ts --watch` to watch independently.

### Player path planner

The checked loader resolves condition outcomes, formula clauses, save bindings and menu references before compilation. A physical menu occurrence includes its scope, additional guards, date writes and round. A binding can override the physical prompt with a localized `promptId` without changing history. Choice predicates use the question domain including absence. Only observed events introduce observation keys. The checked declaration in `data/planner-preferences.json` owns preferred choices, exploration targets and School Life clear order.

The Guide loads the companion and planner chunk on demand when the player
opens the Companion drawer, enables Save points, or has a persisted active
target. The generator derives the graph from the canonical sections and
menu bindings. Localized labels come from the
same node index as the Guide. The planner follows section transitions and
stops at endings. Ranked pranks return to the panel when the skill is
already at level two. Failed basketball searches return to the building
menu until all four rooms have been searched. A constrained visit can
therefore precede the final answer at the same menu. Menu references and
wires that reconnect terminated April 20 side stories do not advance the run.

### Save points

Save points default off (`clannad:saveHints`). The lazy planner payload
contains a reference catalog, verified fork associations and a continuation
decision DAG for each save point. The catalog groups positive outcomes by
menu and option. Discovery may explore unlocked starts and replay progress.
These runs supply walkthrough examples only.
Identical partitions retain the earliest mandatory split in the chapter.

At build time, `historySets` computes each option’s visible, winning states
by backward substitution over shared transitions. The compiler encodes
these sets as shared `SaveTest` rows in `point.tests`. Each option and
destination pair has a root in this DAG.

For a selected goal A, `verifyForks` considers the reachable states at the
menu where the selected option can lead to A and the other option is visible.
For an unconditional association, this scope must be nonempty and every
state in it must admit a continuation from the other option to goal B.
For cross-route destinations grouped by route, `verifyForks` can also
prove this implication over the nonempty subset matching B’s displayed
save prefix. The canonical plan for A must
visit every choice in `prior` before the menu and, if `alternatives` is
nonempty, every choice in at least one alternative group.

Both proofs quantify over persistent progress, including
first-award writes and orb changes. AFTER STORY uses a single compatible
Nagisa clear for inherited answers. Cyclic menus lack a catalog round binding
and remain references. Unresolved edges cannot witness a continuation.
The general implication is over the guide graph. The VM checks below combine
concrete replays with universal certificates for specific menus.

At a critical visit with a fork entry for the selected choice and target,
the browser’s `recovery` function reconstructs the current run from resumed
answers and history writes before the visit’s path offset, including forced
choices. It evaluates `point.tests` once against that history, inherited
School Life answers and the checkpoint’s clear flags and orb count, before
either option writes. An unknown history test requires both branches to
succeed. A simulated first award or unresolved transition cannot authorize advice.

The selected root must succeed. For each visible, resolved alternative,
`recovery` retains every destination whose root succeeds at that same
checkpoint, including destinations absent from the published fork witness.
For destinations marked conditional by `verifyForks`, `activeSavePoints`
also checks the actual prefix with `matchesSavePrefix` before display.

Without a target the drawer lists conditional references with planner-supplied
prerequisites. With a target, even an empty plan limits the display to its
own visits. Completion filtering precedes grouping. A new reminder needs
two options, while a return link needs only the selected one on a full
walkthrough. Return entries run in reverse path order and do not count as
markers. Neither navigation nor a checkmark records a save or validates a
slot. The existing read-only [save contract](save-reading.md) applies.

Explanations retain alternatives of conjunctions of scoped question and
answer IDs. Break ties between equally short examples by canonical IDs.
Add dates and localize labels after selection. Examples never grant eligibility.

A plan replays the guide's earlier choices, including skipped menus and
explicit exclusions. The analyzer distinguishes the current run from the
School Life history used by After Story. To test whether a menu could have been
skipped, the planner searches for a path avoiding it up to the resume card
or the Nagisa clear. An incompatible answer can therefore be recorded even
when it rules out the target. For recovery, the planner retains the longest
viable prefix of the recorded answers and links to the failed choice.
The planner applies the relevant persistent entry and branch checks, then reports any counter, aggregate, route state, or
script guard that the guide leaves for the player to confirm. Choice
classification applies to the selected target and recorded history over this
guide graph. The offline reachability model stays with the formal tooling.

## Verification Boundaries

CI checks the guide against independent evidence such as Steam menus and save
files. The web checks in `pnpm check` run Vitest suites including
`guide-canonical-validation.test.ts`, `geometry.test.ts`,
`boundaries.test.ts`, `lean-boundaries.test.ts`, the split guide validation
suites (`guide-loader-rejections.test.ts`, `guide-section-rejections.test.ts`,
`guide-skip-causes.test.ts`, `guide-core-invariants.test.ts`,
`steam-achievements.test.ts`, and `ui-messages-validation.test.ts`), and the
split presentation and layout suites (`presentation-corpus-parity.test.ts`,
`presentation-corpus-sources-and-notes.test.ts`,
`presentation-semantic-projection.test.ts`,
`presentation-projection-outcomes.test.ts`, `presentation-drawer-slicing.test.ts`,
`presentation-script-notes-and-rules.test.ts`,
`card-slots-badges-ssr.test.ts`, `locale-punctuation-and-labels.test.ts`,
`menu-localization-and-dedup.test.ts`, `guide-guidance-and-hints.test.ts`,
`guide-loader-cache.test.ts`, and `layout-geometry.test.ts`) (reusing the planner snapshot generated once by
`generate-guide.ts`), while `scripts/web/validate.ts` exposes the same
validation domains as a standalone CLI for mutation testing. Strict Zod schemas enforce stored data contracts.
Graph and locale validators check relationships across files. Separate CI
jobs run Playwright E2E checks and Lean verification.

The [offline node audit](../baseline/node-schema-and-ui.md) compares search
and chart identity across the full corpus, measures Storybook coverage and
runs additional negative probes against validators. Keep focused regression
tests for soundness fixes in CI.

Run `pnpm test` to generate a fresh guide snapshot and run Vitest. The planner
corpus suite partitions menus and targets across workers. Each entry is checked
once per input state. Tests that mutate compiler inputs regenerate their own
outputs.

The chart project visits every chapter in Chinese on desktop and mobile and
uses stress chapters for tablet and other languages. Run
`FULL_CHART=1 pnpm test:e2e --project=chart` for every chapter, language and
viewport combination. Set `SAVE_HINTS=1` to start each visit with hints enabled.

Avoid copying a node's static prose into a test or repeating a rule already
enforced universally. For example, compare a localized link with its canonical
target and follow it to verify navigation. A literal transcription of the
label alone cannot verify either relationship.

Leave natural-language meaning and prose quality to editorial review. CI must
not infer them from character or word patterns or test a local regex against
hardcoded examples of prose.

## Formal Verification Layers (`formal/`)

The Lean 4 codebase is organized into four layers:

### 1. Script Compiler (`formal/Compiler/`, `formal/Compile.lean`)
The compiler reads extracted Siglus scripts (`SceneZH.pck` from Steam build `6751983`) and writes the 212 compiled scene definitions to `formal/Clannad/Generated/Scenes/Shard00.lean` through `Shard15.lean`. It also generates `formal/Clannad/Generated/Program.lean` as a thin aggregator. Running `lake exe compile-source <extracted-dir> --check` compares the aggregator and shards with freshly generated output after normalizing CRLF to LF. It rejects a missing or stale aggregator, a missing `Scenes/` directory, and missing, stale, or extraneous shard entries.

### 2. Core Game VM & Kernel Theorems (`formal/Clannad/`)
Independent of guidebook presentation layout:
- `Syntax.lean`, `Semantics.lean`: VM registers (`F`/`G`/`A`/`address`), instructions, `transition`, `titleUpdate`, and `Reachable`.
- `ReadFlow.lean`, `ArmExclusion.lean`, `ChoiceEffect.lean`: Interprocedural register-exposure analysis, arm exclusion, and counterfactual fork soundness.
- `EndingFlow.lean`, `EndingInvariant.lean`, `EndingCard.lean`, `Presentation.lean`, `Endings.lean`, `AfterStory.lean`: Ending classification, presentation coverage, and After Story safety/unlock theorems.
- `Generated/Program.lean` is a thin aggregator that imports `Generated/Scenes/Shard00.lean` through `Shard15.lean` and assembles their 212 compiled scene definitions into `program`. `Segment.lean` checks scene-local execution. `Unlock.lean` composes the unlock segments from the fresh title, and `Generated/EndingSegments.lean` supplies checked ending paths.

### 3. Guidebook Verification Engine (`formal/Clannad/Verify/`, `Report.lean`)
Checks guidebook declarations in `data/` against the Lean VM:
- `Guide.lean`, `GuideLoader.lean`, `CardReplay.lean`, `SavedChoice.lean`, `GuideHistory.lean`, `Persistent.lean`, `Hidden.lean`: Guide catalog, card/history/persistent/hidden-menu checkers.
- `Verify/{Corpus,Explore,Worklist,Graph,History,Menus,Persistent,EntrySearch,Diagnose,Task}.lean`: Corpus indexing, witness search, domain finding generation, and `clannad-verify diagnose`.
- `initialCorpus` in `Verify/Explore.lean` replays certified segments. `EntrySearch` searches reachable entries for outstanding declarations. `GuardHistory` in `TrackedHistory.lean` retains the choice observed at a guard across a shared continuation.
- `Axioms.lean` and `SteamAxioms.lean` (via `Checks/AxiomAudit.lean`): Sweep every non-unsafe declaration across audited production modules against the strict three-axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`) and reject any unimported production `.lean` file.
- `TestEngine.lean`, `VerifyMain.lean`, `VerifyTestsMain.lean`, `Checks/`: Verifier entry points and unit/negative-regression test suites.

#### Compiled planner comparison

Run `node scripts/planner/export-planner-graph.ts formal/planner-graph.json` from the repository root after installing dependencies and after changing the guide or compiler. The ignored file carries the compiled graph, published Save Point associations, scoped menu bindings, replay hints, register bindings and partial-history queries. The web build and checks never invoke Lean. From `formal/`, run the following commands to reuse one set of VM executions.

```sh
lake exe clannad-verify --strict-gaps --save-corpus .lake/corpus.json --json verification.json
lake exe clannad-verify-tests --corpus .lake/corpus.json
```

Full reports compare the graph against the final replay corpus. Scoped guide diagnostics stay independent of the export. `Verify/Corpus.lean` records ordered card groups, title entries, global writes and school transfers during legal execution. `Verify/Planner.lean` reconstructs scoped answers from the menu bindings and checks enabled destinations before recording the next answer. Parallel clauses reaching one destination count as one arm. Every binary condition fork except those marked `retired` must declare `conditionRef`, `conditionFormula` or `persistentGuard`. The planner must enable exactly the destination observed in the VM trace. Neither `priorRun` nor a boundary exception can relax this check. First-clear checks replay the write block and use a reached checkpoint or re-enter from a reached title to check the bypass. The School Life archive and the original answers must agree at consuming gates, including when a zero bit encodes a skipped menu.

Each directed Save Point association needs a reachable VM checkpoint where both options are visible at the same scoped instruction. The verifier executes both choices from that checkpoint and checks each continuation against its own script outcome. Suggested choices and inputs from other traces can guide the search. Only the VM supplies the state, including inherited history and first-award flags. A replay pass witnesses one instance. A deterministic return to title that excludes the advertised alternative after the selected arm succeeds is a counterexample.

At the Fujibayashi fork, `SaveFork.lean` also proves that every reachable checkpoint admits both endings and admits the Light Orb exactly when G[4] is zero. For Ryou’s ending and the orb, the verifier compares each answer’s full graph preimage with the VM policy. After any sequence of permitted answers, each free choice and each accepted replacement at an earlier menu leaves an executable same-run continuation. For the April 23 skill panel with F[410] zero, `SkillPanels.lean` proves both direct exits reach the scoped join after any finite number of MAX retries. Consumer differential tests check the displayed answers against these policies.

Resume probes cover ordinary and shared menus, multi-day histories, joins inside routes, persistent progress and After Story with both history frames. A negative witness requires a replayed arm forcing the menu or its bypass. Missing evidence produces `EVIDENCE_GAP`, and a contradicted claim produces `ERROR`. The regression suite retains model mutations and exports a mutated planner artifact for each negative case (faulty association, reversed branch, repeat award, missing scope, event rule/register faults and incompatible resume). Faults that can affect compiled graph generation (`recompilesGraph: true`, including `resume` because `generatePlanner` invokes `path-planner.ts`) run full `generatePlanner` recompilation, while faults strictly confined to post-compilation export (`recompilesGraph: false`, such as `event-key` and `event-register`) reuse the baseline compiled graph and re-run only the mutated export step. Each case requires an error at its expected finding ID.

### 4. Offline Symbolic Reachability (`formal/ExportModel.lean`, `tools/`, `formal/results/steam-6751983/`)
Exports the default-name Lean program for external BDD fixpoint analysis (`tools/symbolic_reachability.py`) and explicit SQLite exploration (`tools/quotient_explorer.py`). Results and standalone query tooling live in [../formal/results/steam-6751983/README.md](../formal/results/steam-6751983/README.md). External reachability artifacts are advisory/analytical and do not enter Lean's trusted computing base.
