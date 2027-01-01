# Guide node schema and surfaces

## Classification

[The schema module](../packages/core/src/node-schema.ts) defines the stored section and node contracts, the Zod discriminated union on `semanticKind`, and the pure classifier `classifyDetailNode`. [The web module](../packages/web/src/node-schema.ts) maps semantic types to cards with `visualKind`. The validator instantiates the strict schemas with Zod. The browser imports the classifier, visual mapping and inferred types. Never dispatch on a node ID or translated text to decide a node's semantic type.

Use all incoming edges in the stored section, before any visual contraction. A sole parent means exactly one incoming edge. A live menu owns a visible `live-choice` binding in `data/menus.json`. Historical bindings, menu references and the presence of a comment do not establish a live menu. The chapter loader supplies live parent IDs before the optional menu text loads.

| Semantic kind | Count | Classification |
| --- | ---: | --- |
| `choice-menu` | 297 | A `selection` with at least one live menu. Multiple bindings still represent one card. |
| `choice-option` | 652 | An `option` whose sole parent is a live choice menu. |
| `condition` | 246 | A stored `condition`. |
| `condition-branch` | 473 | A direct child of a sole condition parent. This includes 471 selections and two options. 334 carry a choice reference and 139 have their own outcome label. |
| `ending` | 49 | A stored `quit` with no outgoing edge. |
| `event` | 216 | Remaining 95 dates, 120 options and one narrative selection. Includes state records, commitments, Light Orbs and transitions. |

These counts cover 1,933 nodes in 24 chapters. The 120 event options include 46 children of condition branches stored as selections. They may link back to that branch but have no playable menu context. Counting all selection parents as menus would misclassify these 46 cards.

## Field contract

Every node requires `id`, `kind`, `textId`, `clicks` (box and line), `jumps`, `routeBadges` and `asideNoteIds`. Empty arrays are valid. Common optional fields are `asideRefs`, `endingMeta`, `boardId`, `visibility`, `comment`, `routeDeadlines`, `endingExclusions`, `scriptPoints`, `scriptScopes`, and planner target metadata (`eventMark`, `eventTarget`, `sideTarget`, `targetRule`). The table lists **all additional fields**. Every unlisted field is forbidden, including raw localized strings. The classifier supplies `semanticKind` and the validator supplies the live binding flag. Neither belongs in JSON.

The stored `endingMeta` contains only `safeTagId`. It names the short, localized subtitle that distinguishes similar endings in the Companion. The node's semantic kind is independent of this subtitle.

A location caption identifies a scoped script site or a complete ending presentation. A caption that asserts a game condition uses a single localization slot such as `{withMei}` or `{exact}` in each section locale. Translate the corresponding `safeTag.*` phrase in each core catalog. Orb phrases receive `{count}` from the bound condition. The loader checks slot parity and distinct labels within each section. The planner export records the resolved slots and counts without localized prose.

`SafeTagSemantics` checks that one executed VM step selects at most one subtitle in its section, including shared returns and nonterminal wishes. The discriminator is conditional on reaching that family. For example, accompanying Mei distinguishes two debits but does not by itself guarantee a wish. The non-true AFTER STORY ending can follow a replay choice at full balance as well as a failed orb check.

The planner projects `endingSummaries` for terminal endings and nonterminal Light Orb wishes. Unconditional steps must hold on every path from a section entry to the target. A bypassable menu may constrain the answer when offered. Alternatives cover all paths and each conjunction needs a witness on a single path. A required gate must appear in the unconditional gates or in every alternative. The summary highlights key steps within a section. The planner supplies the remaining steps.

Each entry in `conditionCards` links an automatic condition to its decisive branch. Without `EndingSummaryConditionCard.alternative`, the condition is unavoidable on every path to the target and only one branch can reach it. The optional `alternative` field is a zero-based index into `alternatives` before display sorting. When present, the condition must be unavoidable and only one branch may reach the target on paths satisfying that alternative. Other alternatives may bypass the condition or take a different branch.

Keep first-clear rewards, optional rewards and their own prerequisites, spending, and replay branches separate. A prior ending can unlock an optional reward in another section. The projection records that dependency once and the renderer derives the link back from the earlier ending. The Lean planner checker verifies the projected claims against the graph and the VM evidence for its gates and awards.

The build formats the projection with `core` templates and the checked node labels in each language. The drawer, chapter, Companion and search use these same generated notes. Keep detailed advice on the relevant choice or condition card and never store per-ending guidance or reference overrides.

| Kind | Required in addition to common fields | Optional | Forbidden |
| --- | --- | --- | --- |
| Choice menu | Live binding | `searchRooms`, `shrinkingQuiz`, `routeGuidance` | All other type-specific fields. Quiz menus also forbid `routeGuidance`, `comment.cautionId` and `asideNoteIds` |
| Choice option | Sole live menu parent | `returnsToReducedMenu`, `retryAfter`, `requiresClause` | All other type-specific fields, live ownership, and manual `comment.cautionId` or `asideNoteIds` on `shrinkingQuiz` wrong options |
| Condition | At least one of `conditionRef`, `conditionFormula`, `conditionBasis` (`conditionBasis` forbidden alongside `conditionRef` or `conditionFormula`) | `unlessChoice`, `persistentGuard`, `conditionMatch`, `requiresVisit`, `repeatObservation`, `formulaRef` (forbidden alongside `conditionFormula`) | Branch, retry, date, persistence and ending fields, `progressRequirement`, live ownership |
| Condition branch | Sole condition parent | `choiceRef`, `includesSkipped` (true with a choice reference), `skippedOnly`, `unlessChoice` | Condition reference, basis, formula, progress, retry, date, persistence and ending fields, live ownership |
| Ending | No outgoing edges and `endingKind` (good, true, bad or ending) | `terminal`, `presentation`, `persistentPoints` | All other type-specific fields and live ownership |
| Event | `dateRole` for dates only (entry, milestone or exit) | `persistentPoints`, event `progressRequirement`, `formulaRef` | Condition, branch, retry and ending fields, orb requirement, live ownership |

Comments are unnumbered node attributes. Every comment requires `optionGroups`. A section comment must supply `summaryId` unless the guidance compiler generates the summary. When it does, omit `summaryId` so the summary has a single owner. Comments in `data/manual.json` always require `summaryId`. The `cautionId` field is optional. When `optionGroups` is empty, `eventNoteId` and the eight-slot `events` vector are optional. When it is nonempty, both fields are forbidden on the comment. The manual legend alone may use a sample option note. In section data, each group declares an ordered path of linked choices and its own event vector. The renderer uses the marked events, participants, appearances and scene variants to build the localized note. A top-level affection threshold keeps its own point rule. Section groups reject handwritten `eventNoteId` fields, and section locales reject obsolete `comment.optionNote` keys.

A marked event defaults to a contribution. This requires an observed change to the event prerequisite compared with a sibling answer, followed by a relevant milestone. It does not claim the choice alone unlocks the event. `eventRoles` can strengthen that claim once per event.

- `required` applies to every run reaching the milestone. `requiredIfVisited` applies when that run encounters the scoped menu. Both require a positive VM replay and a separate check excluding paths that omit the ordered choices. For Graduation this requirement concerns Tomoyo's recruitment in School Life.
- `alternative` requires a contribution and a completed replay without the sequence through the declared `bypass`. A school invitation condition must cover both branches. The earlier choice for the combo or for Mei's invitation must itself change the relevant flag.
- A Graduation group also declares its `graduationGuest` effect. The school transfer opens a route. For an invitation, the verifier checks both the flags and each affected guest's actual appearance in paired, completed ceremonies. The twins share one appearance card. Mei and Misae have separate cards.

Use `participants` for non-Graduation event subjects, `appearances` to distinguish direct involvement from eligibility, `spellScene` to select the spell, gym storage room or both, and `sistersScene` to distinguish the two mutually exclusive versions. The verifier checks these against the terminal answer's script effects. `manifest.assets.optionLinks` binds event topics to their display cards. Keep complex priority rules, earlier prerequisites and advice in linked summaries or cautions.

Title and selection keys and selection references are optional. The strict schema rejects handwritten rules and `comment.number`. Never synthesize footnote numbers in presentation, chapter text or search.

A live School Life menu can own cross-day guidance through `routeGuidance`. The checked loader compiles linked rows once from scoped options, badges and branch edges. Search and the section locale use the same generated rows.

- `sequence` binds one `ending`. The menu's option group supplies the shared choices and an extra step. Lean checks required prefixes against the VM and replays both answers to the extra step for each target that remains open.
- `encounter` binds two ordered prerequisites in `requires` and an `alternativeMenu`. The same declaration supplies the earlier encounter-only note. The two visits can share a physical answer while differing in scope. The verifier checks the route prerequisites, the alternative when the earlier menu was declined or skipped, and which answers preserve each route.
- `conditionalEntry` binds the manual answer in `via`. The preceding condition owns the route alternatives. The loader checks their names against the picked options. Lean replays the condition, the automatic transfer and both answers at each witnessed manual branch. Both transfers must reach the same route entry.
- `routeFork` binds two ending references (`first` and `second`) on a live fork menu. Lean checks the synchronized fork and both ending outcomes against the VM so the derived guidance stays tied to the verified targets.

The compiler also follows historical choice references to derive ending advice. An ending can have several incoming branches. The baseball results use the recruitment menus’ `skipCauses`, and each prerequisite points to its own dated question. Keep the source choices in the chart and link them from the generated note. A localized template supplies only the phrasing.

Positive evidence must follow the ordered choices in one run. Necessity checks explore both branches of unknown VM tests. A missing witness, a possible bypass or an exhausted exploration budget leaves an evidence gap.

The strict section schema covers version 2 metadata, nodes, edges, subgraphs, external jumps, optional script scope, clear awards and Light Orb outcomes. References contain a section ID and node ID. A recursive `conditionFormula` tests a choice (`picked`), an observation (`observed`), a persistent flag (`flag`) or the current Light Orb count (`orbs` with exactly one of `minimum`, `maximum` or `exact`). Combine tests with `not` or a nonempty group of `items`. An `all` group requires every item, `any` requires one or more, and `atLeast` requires at least `minimum` items to match. Its integer threshold must satisfy `1 <= minimum <= items.length`. An `any` group may name one direct picked alternative as `contextChoice` for a checklist whose approach rules out the other arms. Replay and resumed planning retain the complete predicate.

Displayable formulas generate their own rules. A `formulaRef` on a `condition` or `event` node borrows display rules from a same-section `condition` with a displayable `conditionFormula` and cannot coexist with a local `conditionFormula`. For a `condition` node, the loader and formatter require a condition cascade that shares downstream outcomes and derive those shared outcomes instead of the target's local branches. The formula still governs planning.

A `routeDeadlines` array declares Lean-verified `lastChance` or `hasLaterChance` route-entry deadlines (with optional `followUpId`, `when` formula, and `laterMenu` for `hasLaterChance`, plus an optional `lockoutBranch` binding a later branch with its original choice and date), deriving localized choice hints and rejecting manual `comment.selectId`.

An `endingExclusions` array declares Lean-verified ending-only exclusions (`excludedTargets`, `reachableTargets`, and optional `choiceId`, `when`), deriving localized aside notes or cautions and deriving cross-route labels directly from `reachableTargets`. Render each unconditional exclusion alongside the selection hint, including every reachable target. Nodes with `endingExclusions`, a displayable `conditionFormula` or `routeGuidance` must leave `asideNoteIds` empty and omit `comment.selectId` and `comment.cautionId`.

A `shrinkingQuiz` declaration on a live choice menu binds the three shrinking menus, winning choices, persistent wrong choices, and good/bad endings to verified outcomes. The quiz generates its rules, caution and asides. Quiz menus and non-final wrong-option nodes reject manual `comment.cautionId` and `asideNoteIds`. Event flag vectors follow the eight manifest marks. The validator checks graph targets, script bindings, menu order, locale keys and formula references after parsing. Keep guide presentation independent of VM semantics.

The loader derives binary outcomes from the distinct boolean branches on child script points. An inverted `conditionMatch` is allowed for a `conditionRef` or a top-level `orbs` or `atLeast` formula when the guide predicate is opposite to the VM test. A stage mapping names the matching child only when the script has no single binary split. In `conditionFormula`, use `flag` for a set flag and `not` around `flag` for an unset flag. Both use the script branches directly. A separate source-bound `persistentGuard` cannot coexist with a formula or `conditionMatch`. Both spend awards require the prerequisite clear, an unset spend flag and at least one Light Orb. An option may require a named formula group via `requiresClause`. Group identity comes from `clauseId`, independently of order and route badges.

A bound ending presentation requires the bad kind. Planner targets, search, cards and drawer icons use the stored kind.

## Shared presentation facts

Use `nodeFacts` in `presentation.ts` for sources, skip explanations, rules, menus, references, return labels, continuations, retries, event groups and notes. Pass the chapter's option attribution, the skip resolver and the available menu table and node index. The drawer can render while the latter two load. Reading and Markdown use the complete inputs. A choice reference takes priority over the condition reference inherited from the parent. Fall back to the checked skip menu when neither exists. Classify the target by its stored kind and visible live binding. Only a `quit` is an ending source. An uncarded exit links to the menu's unique unbound successor.

Formula clauses express their own polarity. Group them as requirements or alternatives. Reserve exclusion for positive paths that must be absent. A single-option drawer may show its parent menu's note. Sequential reading and Markdown emit each note only at its owner.

Keep chapter links as section and optional node IDs until rendering. Drawers, chapter reading and Markdown exports share the same ending notes.

## Flowchart cards and search

Use the shared `CardKind` registry for the chart, drawer pill, chapter reading, legend and search filter. For nodes with menu returns, the drawer header and chapter reading pair the node's semantic card-kind pill with a separate `Return to menu` badge (`ReplayMark`) while Markdown preserves the semantic kind. The semantic type and chart layout stay unchanged. Jumps are documented as `JumpPill` under Badges and marks rather than as a card type. Use the same type icon, route effects and event badges across surfaces. A card shows its icon and title, compact state marks, badges and actions. **Never render or measure prose on the card face.** Aside notes, summaries, cautions, prompts, event explanations and script notes belong in details. Preserve them in chapter reading and search.

| Kind | Surface and leading mark | Additional slots |
| --- | --- | --- |
| Choice menu | Pale blue, blue border and strip, fork | Optional fork pill, note, route and event badges |
| Choice option | White, fine border, green strip and chevron (`ChevronRight`) | Route effects, attributed events, `KeyChoiceBadge` with `KeyRound`, retry or continuation |
| Condition | Cream, dashed amber border, diamond | Source pill for a direct reference, note and progress mark |
| Condition branch | Warm ivory, fine gold border, bent arrow | Route effects, one skipped badge when applicable |
| Ending | Burgundy and flag, or green and award for positive endings | Title and compact actions |
| Event | Slate and sparkles, gold and Light Orb, or navy and calendar for dates | Progress, route and event effects, jumps or a date exit arrow |

`returnsToReducedMenu` binds an option to the physical ID of its hidden two-choice menu. The planner derives its detour flag from this binding. The replay icon and first-detour return action still link to the original parent. The continuation wire applies after the detours are exhausted. The option cannot also declare a `menuReturn` jump.

Selection hints for reduced menus, Master retries, room searches and direct returns come from the options, jumps and their continuation edges. Do not supply a manual `comment.selectId` on those cards. Lean replays the first subsequent decision after each detour and the automatic continuation after a second detour. It compares `searchRooms` and `retryAfter` with the first-visit flags tested by the script and checks the actual return address of the skill panel. The Steam text audit compares the remaining answers of each reduced menu with the original order after removing the chosen answer.

Render only populated slots. A replay mark may replace the leading icon. Visited and met marks sit beside the title. Reserve `Check` for the visited state. Focus and planner path, recommended, free or trap states are overlays. Only show equal alternatives for a menu when the planner has verified them for the active goal. A shared destination alone is insufficient. Keep advice in live menu rows, leaving historical references and automatic conditions unchanged. Use the existing detail history to return to the chart position after inspecting a linked prerequisite. Show up to two event badges and a count for the rest. Use compact Note, Source and Jump actions. Card slots and drawer facts share `hasOwnedDetailNote`. Show Note for an owned aside, ending guide note, caution, remaining comment body or visible script note. Exclude borrowed notes, attributed event marks alone and automatic condition rules and hints alone. Localized chapter chunks carry the derived `visibleScriptNoteIds` for first paint and layout. Use the menu detail when it contains the current node, including an explicit absence of a note. With save hints enabled, show a Save point pill for a multi-arm fork or an Earlier save pill for a return-only checkpoint. The drawer and live chapter use the corresponding heading and introduction after all menu variants. Group destinations with identical earlier choices and outcome checks within each arm, keeping the two lists distinct. Static chapters and Markdown omit live checkpoints. The Note pill reads “注”, “Note” or “注” without a numeric suffix, including its accessible action label. A date exit uses its arrow instead of repeating its jump.

Chart rendering, geometry checks, Storybook and chapter ordering use `cardSlots`. Supply the section title resolver and localized labels for visible cards. Chapter ordering uses the same slot structure without UI translations. `layout.ts` estimates heights for initial rendering. Supply plain badge labels and the badge kind so padding, borders, gap and icon are counted once. The browser lays out cards at their intrinsic height. The chart observes unscaled border boxes and routes edges using the measured heights after fonts, locale or state change. Keep `scripts/test/geometry.test.ts` aligned with these slots. `pnpm test:e2e --project=chart` checks overflow, excess height, ordering and routing across the [representative matrix](architecture.md#verification-boundaries) by default. Set `FULL_CHART=1` to check every chapter, locale and viewport combination.

## Detail drawer

With Save points enabled, the measured action row can show one neutral
bookmark pill. The drawer explains conditional walkthrough references before
listing their options, after the game menu and before notes. Group by route and
retain individual event requirements.
Show shared chapter and replay requirements once.

With a target, chapter counts include only verified multi-arm reminders on
the plan. Chart cards show a Save point pill for those reminders and an
Earlier save pill for return-only checkpoints. Place the reminder before
the current answer, with the other option and further choices in collapsed
details. Checking the step hides the instruction. A return entry links to
the existing checklist row or opens its dated checks in the drawer. It
never changes progress, start, answers or target. These transient facts
require no stored node fields.

The SideSheet header holds the title, localized Back and Forward buttons, and Close. Node details also provide an optional `locateAction` beside Close to center the current card in the visible chart without changing history. Disable unavailable directions. Guide records resolved section and node pairs, skips adjacent duplicates and truncates future entries on a new visit. Replaying an entry moves the cursor without appending it. Browser navigation remains available.

The eyebrow contains only the type pill and chapter. Follow it with the title and applicable skipped, route, event and ending badges. Show full event names in drawers and compact labels on cards. Keep path-specific event marks with the path they describe. Place aside notes directly below the header, or after the parent link and any direct outcome for a choice option. Never emit an empty card, section, orphan heading or placeholder. Render footer actions only when available.

| Component | Body in reading order | Exclusions |
| --- | --- | --- |
| `ChoiceMenuDetail` | Prompt quote, numbered choices with extra, exit, retry or conditional retry tags and outcomes, variants, comment and event notes, then a standalone Caution card if present | No duplicate type heading or same-section live destination buttons. Cross-chapter destinations and distinct variant links remain available. |
| `ChoiceOptionDetail` | Parent menu link, direct retry and return outcomes, aside notes, option and script notes with any standalone Caution card after the info card, downstream impact, referenced menus, numbered sibling choices with the current choice highlighted, collapsed parent menu notes | Omit the disclosure when no parent notes or other paths remain. Do not repeat the prompt. |
| `ConditionDetail` | One Condition basis card for a source, formula, progress threshold, structured rules, selection guidance or basis category. Follow with any Caution card, recalled menus, branches and supplementary notes. | No repeated source or separate competing basis headings. Formulas work without manual comments. |
| `ConditionBranchDetail` | Parent condition link, one source if available, skip cause if applicable, then notes and effects with any standalone Caution card after the info card | Prefer the specific choice over the parent menu. Use the formula source when neither reference is present. |
| `EndingDetail` | Short tag in the header, guide note, optional comment and effects, then a standalone Caution card if present | Show the guide note once. |
| `EventDetail` | Relevant branch context, comment, events and script notes with any standalone Caution card after the info card, then continuation or chapter jump | No fabricated live choice list. |

### Skipped scenes

A branch with `includesSkipped` accepts both the named answer and an
absent menu. Its badge takes precedence over a legacy `untrigger` mark.
Use the plain absent-menu badge for `skippedOnly` and remaining `untrigger`
marks. A formula can allow a skipped menu on just one of several paths
to a result. The explanation distinguishes this from an absent-only arm.

The drawer, chapter reading and Markdown share the explanation and linked
paths. The chart shows only the badge. Resolve both links in each row from
the active node index.

`nodeSchemas().skipCauses` validates `data/skip-causes.json` as a strict
object. Resolve the source menu from the condition reference or the
scoped question of the formula's `contextChoice`. `causes` maps the source menu
ID to the `not(any(...))` subset of `ConditionFormula`. Each nonempty list
contains `picked` or `observed` leaves with a `ref` (section and node IDs)
and a `parentId` for the corresponding menu or condition link. All listed
paths must be absent. A missing earlier scene also makes its branch absent.

Every cause must set `bypasses`. Use `null` for an entrance-only explanation
or a nonempty array for explicit bypasses. Each pair of
`parentId` and `nodeId` must leave the graph of paths leading to the menu.
Include every such exit that can rejoin a continuation of the menu. An
exit into a separate ending with no return does not qualify. These paths
explain why the source menu was absent. They can differ in later outcomes.
When a bypass accepts a skipped earlier menu,
`skipped` names that menu so its own bypasses can be shown alongside it.
In particular, negating a branch that accepts a choice or a skipped menu
must exclude both possibilities.

For each deterministic condition, the build checks that every reachable
parent history matches exactly one outcome. Parallel edges to the same
outcome count once. A mixed badge requires both absent and answered
histories, and a plain badge requires only absent histories.

Each displayed bypass must occur on a history with the source menu absent
and all enclosing bypasses satisfied. The displayed tuples of parent,
branch and skipped menu must match the witnessed set without duplicates.
For a negated entrance, the entrance must be absent on such a path.
Expand an earlier skipped menu only when its absence is also compatible.
AFTER STORY checks transferred choices against a Nagisa clear. These are
planner graph checks within the boundaries in [architecture.md](architecture.md).

### Notes and automatic checks

Give each populated note its own section after the menu or parent context. Omit the section if only child events remain. For a node’s own note, append the distinct comment title to “注释”, “Note” or “注釈” with a middle dot. Never detach it under the drawer title. In a choice option drawer, label the parent menu disclosure “Other paths & menu notes” when it includes other paths and “Parent menu notes” otherwise. Follow the label with the distinct comment title or, if absent, the parent menu text.

Sibling lists reuse the game menu rows, including extra choices, outcomes, retry tags and partner wording variants, except when Direct outcome owns the retry trigger: in that case, the active row omits its outcome prose from both the row body and `aria-label` and keeps only the retry tag, while inactive rows and non-retry options retain their outcome text. The current option is a non-interactive reference. Keep scope headings and disclosures outside the list and omit the parent prompt and script note.

A menu exclusion with a choice ID and no condition supplies both the menu warning and the targeted option’s own aside in all reading surfaces. Declare it once on the menu. Conditional exclusions stay on their condition as cautions. The parent disclosure includes menu-wide asides even without a comment and omits all choice-specific warnings.

In a choice option drawer, use the first step’s `choiceRef` to determine who owns a parent menu path. Show paths that start at the current option (`starts-here`) alongside its attributed event notes under downstream impact. Keep paths that start at a sibling in the collapsed parent menu notes, whether they reach the current option later (`passes-through`) or never reach it (`sibling-only`). Localized labels play no role in ownership.

Inside a comment body, follow the unified reading order from `projectNodeSemantics` across the detail drawer, chapter reading, and Markdown: render the summary prose first, then choice paths and affected events, then structured rules in derived/authored order (keeping dated guidance chronological and premise rows before emerald `outcome` rows, without hoisting outcomes), then the blue choice hint, and finally any inline amber caution (only where cautions render inline, such as collapsed parent menu notes). In detail drawers, lift a node's own caution out of the info card into a separate top-level amber `CautionCard` immediately after the info card (notes, comment body, event notes, and script notes), except on `ConditionDetail`, where `CautionCard` sits between the Condition basis and outcomes cards. Use normal contrast for a standalone summary. Separate choice paths, affected events and script notes visually. Keep attributed effects with their option.

Inside Condition basis, show formula terms or checklist items before the outcome summary. A formula requires one distinct outgoing child for each boolean value of `scriptPoints[].branch`. Multiple points on one child count once. Resolve the localized child titles by that flag regardless of edge order. Describe the path followed automatically for all or any matching conditions and the alternative path. Never instruct the reader to choose Yes or assume binary labels. Keep supplementary caution, summary, event and script notes separate from the basis.

Number choices within one Steam menu. Join steps spanning separate menus with arrows. A variant can supply its own single-line prompt immediately above its choices. Qualify identical links from different days with their chapter dates in both details and reading.

Use the condition's own historical menus when present. Otherwise present the live menus of its referenced choice as history. Deduplicate localized alternatives after resolving prompts, choices and destinations. Historical and referenced menus retain destination links. For a condition with one recalled menu, when two or more branches match choices there by local ID or `choiceRef`, sort those matched branches by choice index in place while unmatched branches keep edge order. Otherwise keep edge order. If one menu without variants links directly to every branch exactly once and has no other choices, open it by default and use it as the branch list. Show skip badges with their destinations in either list. Keep navigation and event attribution consistent with chapter content.

## Storybook and regression matrix

Keep the six exported type galleries in `node-detail-panel.stories.tsx` and all visual kinds in `flowchart-node-card.stories.tsx`. Use real localized examples for menu variants, retry and exit, attributed events, skipped or named outcomes, single-source and formula checks, structured rules, progress, ending notes, records and transitions. The paired Misae examples show the same nodes as compact cards and as drawers with guidance. Cover focus, visited, met, planner states, badge combinations, source and jump actions, and both history boundaries in the SideSheet demo.

Use the real chapter loader and locale toolbar for all examples, including SideSheet history. The catalog in `packages/web/src/stories/node-examples.ts` feeds the stories and the [offline coverage audit](../baseline/node-schema-and-ui.md). Compare each semantic type’s capabilities and all card kinds and slots against the full corpus. Require 100% coverage, unique drawer examples and correct semantic grouping. Placeholder labels, empty badges and invented choices are forbidden.

Update the strict schemas, mapping, both catalogs and relevant regression tests together. Run `pnpm check`, `pnpm --filter web storybook:build` and `pnpm test:e2e`. See [Verification Boundaries](architecture.md#verification-boundaries) for CI coverage.

Run the [offline node audit](../baseline/node-schema-and-ui.md) separately to compare search and chart identity across the full corpus, check Storybook coverage, probe validators with malformed inputs and inspect generic rendering code for hardcoded node IDs.
