# Contributor & Agent Guidelines

This document defines the active conventions and architectural priorities for this repository. Follow it over any older discussions or historical artifacts.

## Language & Documentation Hygiene

- Write all repository documentation, code comments, commit messages, PR descriptions, and issues in **English** (retain original Japanese/Chinese only for game-script identifiers, macro names, or quoted source tokens).
- Do **not** commit one-off PR worklogs, temporary plans, investigation diaries, or milestone notes to `docs/`. Record per-PR verification details in the PR description or linked issue.
- Keep `docs/` strictly for durable reference documents (`architecture.md`, `content-conventions.md`, `glossary.md`, `node-schema.md`, `save-reading.md`, `steam-script-audit.md`) and read-only archives under `docs/archive/`.
- Follow [the content conventions](docs/content-conventions.md) when writing scene titles and aligning condition titles with their sources.
- Follow `docs/glossary.md` for all user-facing terminology across Chinese, English, and Japanese (routes vs. choice/condition branches, character spellings, Light Orbs, endings, special events, and condition card phrasing). Review banned variants in context during the [offline agent audit](baseline/editorial-and-glossary.md).
- **Never rewrite, modernize, wrap, or reformat the 2008 original guidebook credits** below the `{/* BEGIN verbatim 2008 original guidebook credits ... */}` MDX comment in `packages/web/src/content/about.{zh-CN,en,ja}.mdx`. Keep the pure-Markdown content and inline original logos extracted from `7ec5c11:guidebook/Data/page0.js` as-is, without adding archival commentary, JSX wrappers, captions, or altering original spellings and group names.
- Never commit bulk game scripts, multi-line dialogue transcripts, or dumps of `SceneZH.pck`, `Seen.txt`, or decoded `.dbs` files. The only permitted game-text excerpts are functional walkthrough anchors for matching a menu in game — exact choice labels and one short, substantive prompt line immediately before the menu. Use digests, scene/line coordinates, and message serials for other evidence.

### Localization & Editorial Copy

- **Verbatim game text vs. summaries**: When quoting in-game dialogue, menu prompts, choices, achievements, or official in-game titles, match Steam build `6751983` verbatim; never wrap paraphrased dialogue in quotation marks—write an unquoted summary instead. Preserve official title casing for external works (e.g. TV anime *CLANNAD ~After Story~* vs. uppercase game arc `AFTER STORY`).
- **Structured card references over prose**: Link earlier cards, menus, choices and endings with `comment.selectRefs` and numbered placeholders, or use structured fields such as `conditionRef`, `choiceRef` and `data/skip-causes.json`. Store only `safeTagId` in `endingMeta`. Derive ending guidance and its links from the verified planner projection. Keep detailed prerequisites and skipped-branch explanations on the relevant cards or in condition skip causes.
- **Trilingual factual parity**: Keep `zh`, `en`, and `ja` aligned on gameplay mechanics, prerequisites, outcomes, and factual editorial details. Update all three locales in the same change and keep badge/legend explanations consistent across surfaces.
- **No leaked keys or ASCII-only formatting**: Never expose raw internal keys (`sectionId`, event keys) or hardcoded English strings in UI, Markdown exports, or `sourceLabel` metadata, and delete unused message keys in the same change. Use MF2 plural rules for English count messages, handle both ASCII `' / '` and full-width `'／'` delimiters (e.g. `shortEventLabel`), and use `localeSeparator(lang)` (`'・'` for `ja`, `' · '` for `zh`/`en`) for user-facing composite labels—while keeping ASCII `' · '` inside `<code>` file paths and machine-facing Markdown metadata lines.
- **Reader-first localization (avoid raw kana, romaji, and untranslated English in `zh`/`en`)**: Write Chinese and English copy so readers who know only that target language can understand it without reading Japanese or another foreign language. Localize work titles, subtitles, song titles, media types (e.g. `ドラマCD` → `广播剧 CD`), and Japanese service/magazine names into natural Chinese or English rather than leaving raw kana, unexplained romaji, or untranslated English in prose—and when aligning repeated references across `staff.*` and `timeline.*`, unify toward the localized form rather than replacing an existing localized title with English or romaji (e.g. keep `《CLANNAD 官方漫画》`, not `《CLANNAD Official Comic》`, in Chinese). Keep original Japanese only as an optional parenthetical reference or for untranslatable creator pen names/handles, and keep Japanese register consistent within each surface (plain form in personal-route/AFTER STORY notes, comments, and asides; polite です/ます form in editorial pages such as `timeline.ja.mdx`).
- **Search alias parity**: When normalizing a legacy title or adding localized terms, keep `data/search-aliases.json` balanced across all three locales (including legacy/common alternate spellings) so players can still find renamed cards. Evaluate search ranking and latency offline with `baseline/search-ir.md`. Do not add new per-query rank expectations to Vitest or CI.
- **CI boundaries for localization tests**: Keep key and placeholder parity and structural validation in `scripts/web/validate.ts`. Follow `baseline/editorial-and-glossary.md` for offline glossary and prose reviews. Never add script/kana allowlists, polite-vs-plain register regexes, static per-title prose inventories, or hardcoded-prose assertions that test a local regex. Exclude only the verbatim 2008 credits below the `{/* BEGIN verbatim 2008 original guidebook credits ... */}` MDX comment in `about.*.mdx` (check all site-authored prose above the marker), never by hardcoding an individual contributor handle.

## Architecture & Pagination Policy

- **Do not preserve or extend the 2008 printed-book pagination model.** Page-split sections, cross-page `toPage`/return badges, duplicated `referencedMenus` across page files, and layout-split box cards are legacy artifacts—treat original page numbers as passive display/provenance metadata only, not as verification boundaries or reasons to add new special-case checkers.
- **Keep game semantics decoupled from guidebook bindings.** Core VM semantics, reachability, and ending/read-flow theorems (`formal/Clannad/Syntax.lean`, `Semantics.lean`, `Endings.lean`, `ReadFlow.lean`, `Generated/Program.lean`) should stay independent of guidebook presentation layout.

## Single Owner, Single Compiler, Independent Evidence

### Assign ownership before expanding a schema

Apply these steps in order.

1. **Derive** every fact computable from existing inputs. Delete writable copies and forbid manual schema overrides for derived facts.
2. **Bind** distinct identities once in `data/menus.json` or `data/sections/**/*.json`. Use source coordinates, scope and stable IDs to distinguish a physical menu, a scoped occurrence, a logical question and its displayed references. Derive reverse lookups.
3. **Declare** only irreducible intent with strict discriminated types. Keep ranking and display policy separate from reachability.
4. **Verify** external claims against independent VM or script evidence capable of contradicting a shared input. Record evidence gaps explicitly. A missing witness does not prove impossibility.
5. **Delete** the old decision in the same change so each fact has one owner.

### Module inputs

Use the checked loader for raw `data/` reads in build steps, scripts and tools. Feed neutral declarations and scoped bindings to a single compiler. Give solvers the compiled `PlannerGraph` and run state, and give renderers structured presentation facts and visibility policy. Do not add direct raw data reads outside the loader or branch on literal guide node IDs or localized display text in generic algorithms. Remove existing exceptions as you migrate each consumer.

### Verification that can detect a shared mistake

Check deterministic branches for completeness and mutual exclusivity over reachable parent histories before applying child restrictions. Verify forward and backward solver agreement. Mutate locale labels and force collisions to check that consumer decisions remain invariant. Run negative controls through full `generatePlanner` recompilation whenever a fault can affect compiled graph generation (`recompilesGraph: true`), and compare with independent expectations; faults strictly confined to post-compilation export (`recompilesGraph: false`, mutating only `export-planner-graph.ts`) may reuse the precomputed baseline compiled graph while re-running the mutated export step. Never use the production compiler or formatter to compute its own expected result.

## Node UI Discipline

- Follow [the node schema](docs/node-schema.md) for chart cards, detail drawers and search. Use the strict Zod contracts, six semantic types, classifier in `packages/core/src/node-schema.ts` and visual mapping in `packages/web/src/node-schema.ts`. Keep the exhaustive per-type drawer components and shared visual primitives. Never patch individual node IDs or rebuild classification with scattered JSX conditions.
- Keep prose off flowchart cards. Aside notes and comment text belong in the drawer, chapter reading and search. Keep card measurements in sync with rendered slots. Maintain both card and drawer Storybook matrices and the SideSheet history states. Run the schema, browser, geometry and full chart regressions for surface changes.
- Never number comments in data, presentation or accessible labels. Keep the drawer eyebrow to type and chapter. Put distinct note titles on their Note section and follow the unified `projectNodeSemantics` reading order (summary, paths/events, rules in derived/authored order without hoisting outcomes, choice hint, and caution). In Condition basis, show checks before the automatic result and resolve both localized branch names from script evidence.
- Use real localized nodes in the card, drawer and SideSheet stories. Audit coverage of all six types, drawer capabilities, visual kinds and card slots against the full corpus using `baseline/node-schema-and-ui.md`. Add real examples whenever a new variant appears.

## Proof & Code Discipline

### Formalization Goal & Proof Selection

- **Goal — exhaustively formalize game rules and eliminate walkthrough drift.** CLANNAD's script rules (routes, conditions, flags, mini-games, events, achievements, endings, and cross-run progression) are finite and enumerable. Formalize them as completely as possible and derive static walkthrough copy, progress state, and dynamic planner guidance from verified rules so neither prose nor runtime heuristics drift from actual game behavior.
- **Scope new work against unformalized rules and unbound consumers.** Launch new formalization work whenever a genuine game rule is still unformalized or only sample-checked (instead of certified over its full reachable domain), or whenever a walkthrough text, progress/import transition, or planner recommendation still relies on unverified ad-hoc logic. Keep the finite rule inventory separate from consumer-layer contract fixes so progress converges rather than repeating local patches.
- **Preserve implication direction and quantifiers across layers.** Never reverse a one-way implication (such as turning `ending ⇒ flag` into `flag ⇒ ending`), overload one key with distinct observation/write/undo semantics, or promote an existential witness or single-step check into a universal or composable policy guarantee. When two reachable states share the same observation but disagree on a conclusion, split the fact, ask the player, or surface `unknown`/conditions instead of asserting certainty.
- **Quality gate for every new proof or checker.** Every new proof or checker must (1) state the exact game rule or player-facing contract it formalizes (including start domain, permitted interruptions, and end observation), (2) include an independent falsifying control that fails when the rule or bound output is mutated, and (3) replace or constrain the corresponding manual claim, heuristic, or duplicate check rather than adding isolated wrappers or duplicating already-verified boundary checks solely to mirror them in Lean.
- **Respect verification boundaries.** Out-of-VM engine/platform facts (Steamworks delivery, physical disk flush/load timing, RealLive container quirks, cross-slot rollback) belong to real-game checks (`verify-guide-ingame`) and sample tests rather than assumed VM axioms. Purely editorial judgments (spoiler-safe phrasing, non-mechanical dialogue flavor, trilingual naturalness) stay in offline editorial review (`baseline/editorial-and-glossary.md`). Pilot high-cost global strategies (e.g., finite-state or BDD-backed full-campaign policies) narrowly first so we verify tractable certificates before replacing existing guidance.

### Checker & Test Hygiene

- **Ban low-value and redundant tests.** Keep units fast and isolated. Never loop over full `generatePlanner` or `generateGuide` builds to check cache keys, statelessness or option wiring. Test deterministic geometry, schemas and HTTP behavior once at their own boundaries. Reserve Playwright for browser layout, focus and interactions on representative views and viewports. Never repeat those deterministic checks across chapter × locale × viewport loops.
- **Cap end-to-end guide JSON mutations (`scripts/verify/guide-mutations.json`).** Keep `scripts/verify/guide-mutations.json` strictly limited to one representative end-to-end smoke mutation per declaration family (and one per distinct Lean verifier module when multiple verifiers share a family, such as `EndingGuidance`, `EventCast`, and `RouteGuidance` under `routeGuidance`) to guard against silent pipeline drops. Do **not** add new per-node or per-edge-case entries to `guide-mutations.json`; put fine-grained semantic negative controls in fast fixture tests under `formal/Checks/` or `scripts/test/` instead.
- Follow [Verification Boundaries](docs/architecture.md#verification-boundaries). Keep external evidence, Zod contracts, universal invariants, focused negative regression tests and interactive flows in CI. Run the full-corpus search and chart comparison, Storybook coverage audit and additional validator probes offline with `baseline/node-schema-and-ui.md`. Avoid per-node prose echoes and duplicate checks.
- **Prefer simplification, unification, and deletion** over adding per-page special cases or new wrapper layers. When fixing a family of bugs, generalize the checker rather than hardcoding a single page or node.
- **No dead wrapper modules.** Do not land new files in `formal/Clannad/` with zero production callers; new proof abstractions must either replace existing code or directly discharge an active verification obligation.
- **Keep the axiom boundary intact.** `formal/Axioms.lean` enforces the three-axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`). Never add `axiom`, `sorry`, or bypass checks.
- **Never weaken a checker or drop an obligation silently** to make CI pass. Every soundness fix must include a negative regression test proving the invalid case is rejected.
- **Check all PR reviews and CI jobs** before declaring a change ready.

## Verification Gates

Run the relevant checks from `.github/workflows/check.yml` and `.github/workflows/verify-lean.yml` before opening or merging a PR:

- **Web & data** (repo root):
  `pnpm check`, `CI=1 pnpm test:e2e`, `SAVE_HINTS=1 pnpm test:e2e --project=chart`
- **Lean formal verification** (`formal/`):
  Run `node scripts/planner/export-planner-graph.ts formal/planner-graph.json` from the repository root, then run the following commands from `formal/` in order. `lake build`, `lake env lean Axioms.lean`, `lake exe test-engine`, `lake exe clannad-verify-tests`, `lake exe clannad-verify --strict-gaps --json verification.json`
