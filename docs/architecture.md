# Repository Architecture

Overview of the active components in `clannad-visual-guidebook`. For coding conventions and editorial/proof policies, see [../AGENTS.md](../AGENTS.md).

## Top-Level Layout

| Path | Role |
| --- | --- |
| `web/` | Interactive React/Vite/Cloudflare Workers web application (ZH / EN / JA) and browser save importer. |
| `data/` | Canonical guidebook graph data (`sections/`, `menus.json`, locale strings, `manifest.json`) and read-only provenance records (`data/provenance/`). |
| `formal/` | Lean 4.16.0 compiler, game VM semantics, kernel proofs, and guidebook verifier. |
| `scripts/` | Data validation, Steam wording alignment, chart geometry checks, and Node tests including save parsing in `scripts/save.test.ts`. |
| `e2e/` | Playwright Test specs, fixtures, and page objects for HTTP responses, reader interactions, offline access, save imports, and rendered chart layouts. |
| `playwright.config.ts` | Configures the HTTP, browser, save, and chart projects and their shared local Workers preview. |
| `tools/` | Offline Python exploration scripts (`quotient_explorer.py`, `symbolic_reachability.py`) and the headless CLANNAD walkthrough runner under `tools/siglus/` (cross-platform native runner + Windows x86 original-engine harness). |
| `guidebook/` | Read-only archive of the original 2008 static HTML guidebook. |
| `docs/` | Durable reference documentation (`architecture.md`, `save-reading.md`, `steam-script-audit.md`) and read-only historical archive (`docs/archive/`). |

## Web & Data Layer

- `data/` is the single runtime source of truth consumed by `web/` (provenance files under `data/provenance/` are documentation-only and never imported at runtime).
- `web/` parses SiglusEngine 2.0 and RealLive v10002 `.sav` files in the browser (see [Save reading](save-reading.md)) and updates verified Light Orb counts and event marks without uploading files.
- The common route has 13 daily sections under `public/apr-14` through `public/apr-26`. Each of the 11 personal routes occupies one section named for the route. The section ID determines the JSON path, locale path, and guide URL.
- Node IDs use a section prefix and a four-digit number in increments of ten. Each edge ID joins its source and target IDs with `--`. A hidden node remains part of the verified graph. The chart connects its visible predecessors to its visible successors.
- A condition card declares either a historical dependency with `conditionRef` or an explicit `conditionBasis` when there is no separate historical proof. The basis describes the current scope: `counter`, `aggregate`, `routeState`, or `sourceGuard` (only the current guard is checked). Use `retired` for an intentional removal of a previously declared dependency. A basis does not add evidence or waive the graph checks for the card's branches.
- Legacy 2008 page numbers are retained only as historical display/provenance metadata—not as a design constraint to extend.

### Player path planner

The checked loader resolves condition outcomes, formula clauses, save bindings and menu references before compilation. A physical menu occurrence includes its scope, additional guards, date writes and round. A binding can override the physical prompt with a localized `promptId` without changing history. Choice predicates use the question domain including absence. Only observed events introduce observation keys. Route preferences belong to `planner-ranking.ts`.

Save Point reasons retain alternatives of conjunctions of question and answer IDs. When one example is needed, choose the shortest compatible conjunction, breaking ties by canonical IDs. Determine outcome membership and deduplicate before rendering localized labels. Two identical labels can refer to distinct histories.


The Guide loads the companion and planner chunk on demand when the player
opens the Companion drawer, enables Save points, or has a persisted active
target. The Vite plugin derives the graph from the canonical sections and
menu bindings. Localized labels come from the
same node index as the Guide. The planner follows section transitions and
stops at endings. Ranked pranks return to the panel when the skill is
already at level two. Failed basketball searches return to the building
menu until all four rooms have been searched. A constrained visit can
therefore precede the final answer at the same menu. Menu references and
wires that reconnect terminated April 20 side stories do not advance the run.

Golden save points travel in this lazy graph. The generator groups critical
choices by menu and option for positive endings, Light Orb awards, tracked
events and AFTER STORY events. It supplies missing prior clears and school
history, and evaluates AFTER STORY both initially and after a 13-orb True
Ending clear. Bad endings, common-day outcomes and minor scene variants
cannot create a split. For identical target partitions in one chapter,
only the first mandatory menu in traversal order survives.

Save points default off (`clannad:saveHints`). For each School Life save
option and target, `historySets` in `scripts/generate-planner.ts` uses a
reduced decision diagram to identify which histories reachable at the menu
allow the player to take that option and still reach the target.

Choices that dominate the menu occur in every history reaching it. The
generator stores them in `implied` only to reject contradictory records.
`prior` lists choices required for success that some histories reaching the
menu omit. If `prior` alone is insufficient, `alternatives` covers all
successful histories. Each group, taken together with `prior`, keeps the
target reachable regardless of other earlier choices. The drawer shows
dated examples and flags later critical choices. The chart keeps a compact marker.

The Guide checks menu visibility and destination reachability against the
current run, the active plan prefix up to the split and transferred School
Life answers. Recorded answers remove satisfied hints or rule out goals.
AFTER STORY unlock requirements are evaluated separately from later orb
thresholds. Completed goals are removed before route grouping. Events keep
their own masked titles and requirements even across routes. Sidebar counts
and checklist alternatives use the same surviving splits of at least two
options. The checklist also requires a live alternative and met unlocks.

The generator probes menu requirements independently of target paths.
At forks requiring a prior clear and the full orb count, generation and
runtime both evaluate the arms with those clears and orb awards present.
The drawer lists replay outcomes even for completed endings, masks their
titles and shows missing menu requirements once.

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
files. Strict Zod schemas enforce stored data contracts. Graph and locale
validators check relationships across files. Apply shared invariants to the
whole corpus, Storybook catalog, and rendered UI wherever possible. Keep
negative controls that mutate valid inputs and prove rejection, and exercise
real interactions such as drawer history and offline recovery in the browser.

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
Compiles extracted Siglus script sources (`SceneZH.pck` from Steam build `6751983`) into `formal/Clannad/Generated/Program.lean`. Running `lake exe compile-source <extracted-dir> --check` verifies byte-for-byte reproducibility across all 212 scenes.

### 2. Core Game VM & Kernel Theorems (`formal/Clannad/`)
Independent of guidebook presentation layout:
- `Syntax.lean`, `Semantics.lean`: VM registers (`F`/`G`/`A`/`address`), instructions, `transition`, `titleUpdate`, and `Reachable`.
- `ReadFlow.lean`, `ArmExclusion.lean`, `ChoiceEffect.lean`: Interprocedural register-exposure analysis, arm exclusion, and counterfactual fork soundness.
- `EndingFlow.lean`, `EndingInvariant.lean`, `EndingCard.lean`, `Presentation.lean`, `Endings.lean`, `AfterStory.lean`: Ending classification, presentation coverage, and After Story safety/unlock theorems.
- `Generated/Program.lean` contains the compiled 212-scene program. `Segment.lean` checks scene-local execution. `Unlock.lean` composes the unlock segments from the fresh title, and `Generated/EndingSegments.lean` supplies checked ending paths.

### 3. Guidebook Verification Engine (`formal/Clannad/Verify/`, `Report.lean`)
Checks guidebook declarations in `data/` against the Lean VM:
- `Guide.lean`, `GuideLoader.lean`, `CardReplay.lean`, `SavedChoice.lean`, `GuideHistory.lean`, `Persistent.lean`, `Hidden.lean`: Guide catalog, card/history/persistent/hidden-menu checkers.
- `Verify/{Corpus,Explore,Worklist,Graph,History,Menus,Persistent,EntrySearch,Diagnose,Task}.lean`: Corpus indexing, witness search, domain finding generation, and `clannad-verify diagnose`.
- `initialCorpus` in `Verify/Explore.lean` replays certified segments. `EntrySearch` searches reachable entries for outstanding declarations. `GuardHistory` in `TrackedHistory.lean` retains the choice observed at a guard across a shared continuation.
- `Axioms.lean`: Audits all exported theorems against the strict three-axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`).
- `TestEngine.lean`, `VerifyMain.lean`, `Checks/`: Unit and negative-regression test suites.

#### Compiled planner comparison

Run `node scripts/export-planner-graph.ts formal/planner-graph.json` from the repository root after installing dependencies and after changing the guide or compiler. The ignored file carries the compiled graph, register bindings and partial-history queries. The web build and checks never invoke Lean. From `formal/`, run the following commands to reuse one set of VM executions.

```sh
lake exe clannad-verify --strict-gaps --save-corpus .lake/corpus.json --json verification.json
lake exe clannad-verify --test --corpus .lake/corpus.json
```

Full reports compare the graph against the final replay corpus. Scoped guide diagnostics stay independent of the export. `Verify/Corpus.lean` records ordered card groups, title entries, global writes and school transfers during legal execution. `Verify/Planner.lean` reconstructs scoped answers from the menu bindings and checks enabled destinations before recording the next answer. Parallel clauses reaching one destination count as one arm. Aggregate and prior-run abstractions without a modeled predicate are checked at their declared outcomes. First-clear checks replay the write block and use a reached checkpoint or re-enter from a reached title to check the bypass. The School Life archive and the original answers must agree at consuming gates, including when a zero bit encodes a skipped menu.

The resume probes exercise an ordinary and a shared menu join. A negative witness requires a replayed arm forcing the menu or its bypass. Missing evidence produces `EVIDENCE_GAP`, and a contradicted transition produces `ERROR`. These are finite execution checks. The regression suite mutates the regenerated output for polarity, repeat awards, scoped continuation and impossible resume acceptance.

### 4. Offline Symbolic Reachability (`formal/ExportModel.lean`, `tools/`, `formal/results/steam-6751983/`)
Exports the default-name Lean program for external BDD fixpoint analysis (`tools/symbolic_reachability.py`) and explicit SQLite exploration (`tools/quotient_explorer.py`). Results and standalone query tooling live in [../formal/results/steam-6751983/README.md](../formal/results/steam-6751983/README.md). External reachability artifacts are advisory/analytical and do not enter Lean's trusted computing base.
