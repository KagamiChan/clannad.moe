# Node schema and UI audit

Follow the [suite protocol](README.md). Run the repository validator and record diagnostics. Run the following probes read-only from the repository root through the checked guide fixtures in `scripts/test/guide-fixture.ts`, copying data in memory before mutating it. Start with an accepted example, change one property, and require rejection for the intended reason. Never save mutations.

## 1. Validate stored and semantic contracts

Read [the field matrix](../docs/node-schema.md) and `packages/core/src/node-schema.ts`. Validate candidate objects against the section, node and semantic schemas from `scripts/planner/validate-fields.ts`.

- Try an unknown section field, raw node text, missing clicks, numbered comment, unknown nested reference field, malformed formula, invalid badge side and incomplete retry target.
- On a condition, try both or neither of `conditionRef` and `conditionBasis`, then branch-only or date fields. On a branch, try a formula, reduced return, terminal flag and incompatible skip flags. Add a branch to the live menu set and require `checkNodeSchema` to identify it.
- Group direct options by menu using the original edges. With `checkSectionRouteBadges`, require unique route keys per node and a sibling `enter` for every `exit`. An entry alone is valid. Reject the same effect on every option. Remove the sole matching entry in a three-option copy and check that the orphan exit is reported.

## 2. Trace menus and formulas in all three locales

- For menu conditions, compare the localized title with the source using `matchesMenuTitle` in `scripts/web/validate-ui.ts`. Allow the supported date prefix and English case variation. Try a stale title and an appended ellipsis. Require `checkMenuBranch` to reject a missing `choiceRef` even with `includesSkipped`. Distinguish a skipped-only branch.
- Use `checkConditionFormula` on every formula. Under `not`, try empty `any` or `all`, empty or unknown routes, missing observations, wrong sections and picks targeting a non-option or dead option. Require rejection.
- Localize each section with `localizeSection` and `commentContext(lang)`. Formulas, route guidance and shrinking quizzes share `derivedRules`. Compare formula rows with the expression tree and script points. Check that alternatives remain distinct, route links resolve, observations retain date and scene, and a directly revisited outcome uses revisit wording. Formula and skip links must show both menu and choice.
- Compare route guidance rows with the scoped choices, route badges and transition targets. Check the dates in order and follow each link to the intended occurrence, including when two visits share an answer. Try adding `routeGuidance` to a later quiz menu and require `checkNodeSchema` to reject the conflict.
- Probe `formatConditionFormula` with `not(all(A, not(B)))`. Compare all four truth assignments with `any(not(A), B)`. Check that the final outcome follows the checks and names both localized branches in script order. Compare with `formulaBranches` in `@clannad/core/condition-formula`. Removing a branch edge or duplicating its sibling’s script points must throw.

## 3. Resolve notes and references

Inspect `comment.selectRefs`, aside and ending references with the template checks in `scripts/web/validate-ui.ts`. Include selection, caution, rule, event and option notes. Across each owning template set, every reference must be used and every placeholder in range. Inject `<red>`, `<blue>` or `<b>`, an invalid index and a dropped reference separately. Require each error. Read rendered notes for unlinked prose references to routes or earlier choices.

Verify that `validCommentTarget(kind)` accepts only `option`, `selection`, `condition` and `quit`. Check that it rejects `date` and `event`. Add a `color` field to an otherwise valid reference and verify that the strict schema rejects it. Trace `localizeComment` through event and option segments. Check `routeTextResolver` with a title, explicit name and label. Expect the title formatted through `ui_route_name`. Remove the title and expect the explicit name. Then remove the name and expect the route label.

## 4. Compare the corpus with Storybook

For each locale, derive expected types from all incoming edges and live menu bindings before chart contraction. Compare with `classifyDetailNode`, then compare `visualKind` with chart and search kinds. Build sets of observed capabilities by type and record a real node ID for each.

| Kind | Inspect |
| --- | --- |
| `choice-menu` | Live bindings, alternatives, variants, extra choices and outcomes. Current destinations appear only across sections. Referenced and historical menus show destinations even within a section. |
| `choice-option` | Sole live parent, inherited notes and cautions, attributed effects, referenced menus, retry and reduced returns. |
| `condition` | Sources, historical menus, formulas with and without notes or references, named branches, basis variants and minimum, exact or maximum orb checks. |
| `condition-branch` | Sole condition parent, choice source before parent fallback, correct owning section, deduplicated or absent sources and skipped variants. |
| `ending` | Terminal quit, positive and bad outcomes, ending notes and links. |
| `event` | Date roles, option styles, narrative events, records, transitions, context and event requirements. |

Include save scopes, asides, script notes, routes, event marks, distinct titles, summaries, cautions, rules, selection links, option groups, multi-step paths, return menus and jumps. Check path attribution against the owning choices. Inventory card visual kinds and slots separately, including badge effects, skips, save points, event counts, note indicators, sources, date exits, jumps and reduced returns.

Resolve `detailStoryExamples` and `cardStoryExamples` in `packages/web/src/stories/node-examples.ts`. Require unique, correctly grouped drawer IDs. Subtract displayed sets from corpus sets for each locale. Report covered/total and a witness for every missing capability or slot. Pass only with complete coverage. Inspect exported card and drawer galleries and both SideSheet history boundaries in local Storybook. Switch locales and check real loaded labels, focus, visited and planner states, empty badges and clipping.

## 5. Check rendering boundaries

- Inspect `node-detail-panel.tsx`, `node-schema.ts`, `game-menu.tsx` and `flowchart-node-card.tsx` under `packages/web/src/`. Flag hardcoded guide node IDs or decisions based on translated text.
- Trace card props, `card-slots.ts`, `chart.tsx`, `layout.ts`, card stories and `scripts/test/geometry.test.ts`. Never pass, render or measure aside prose (`asideNotes`, `asideNoteIds`) or `comment.summary`, `caution` or `eventNote` on cards. Confirm notes remain searchable and readable in drawers. Vary prose length with the indicator unchanged and compare slots and height.
- Check card-height measurement for a card titled `Choice` with an icon, no actions, exit badges `A` and `B` and event badges `Event` and `Other`, measuring single-character labels as 11 px and longer labels as 66 px. It must reserve two rows and one icon; the reference height is 86 px. Investigate differences against current geometry.
- In `chapter-markdown.ts`, a link labelled `Hello! ![alt](url)` must render as `[Hello! \!\[alt\](url)](/)`: one ordinary link with punctuation intact and no embedded image.
