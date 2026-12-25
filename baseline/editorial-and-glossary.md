# Editorial and glossary audit

Use the [suite report](README.md). Read the [glossary](../docs/glossary.md), especially §9, and [content conventions](../docs/content-conventions.md) before classifying a match. A text search only locates candidates.

## 1. Establish coverage

- Enumerate `data/locales/{zh,en,ja}/` recursively. Use the checked guide loader via `scripts/test/guide-fixture.ts`. Pair values by file and key. Include section titles, short ending tags and the `endingSummary.*` templates in `core.json`. Skip verbatim Steam menus (`menus.json`) and achievement titles and descriptions. In each catalog inspect `editorial`, `introCard`, `markdown` and `eventAliases`.
- Pair `packages/web/messages/{zh-CN,en,ja}.json` by key and `packages/web/src/content/*.mdx` by page and heading. For every `about.*.mdx`, read only the portion above the `{/* BEGIN verbatim 2008 original guidebook credits ... */}` MDX comment immediately before the original 2008 credits. Never audit or edit those credits. Inspect localized labels in `packages/web/src/content/editions.ts`.
- Report files and keys reviewed per locale. Compare prerequisites, outcomes, badge explanations and repeated names across all surfaces. Preserve verbatim Steam build `6751983` text. If a quotation cannot be verified, record the evidence gap.

## 2. Compare endings

Enumerate all `quit` nodes in `sections`. Join each ID to `buildNodeIndex(lang)[id].text` for all three locales. Compare the class, character, numbering and spacing with the source and glossary, including references in prose. Account separately for special names such as the Forbidden Route Ending. Report unexplained additions or omissions.

For the generated notes, use `localizedNodeIndexes(guide, generateGraph(guide).graph.endingSummaries)` from `scripts/planner/guide-index.ts` and `scripts/planner/generate-planner.ts`. Compare `[lang][id].endingMeta.guideNote` and its links across locales for every node with `endingMeta`, including nonterminal wishes.

- Chinese and English use `Good Ending`, `Bad Ending`, `True Ending` or the special `汐 Ending` / `Ushio Ending`. Flag `GOOD ENDING`, `BAD ENDING`, `TRUE ENDING`, abbreviated classes and standalone `GOOD` or `TRUE`. Accept `Nagisa’s Good Ending` and `Common Bad Ending` as canonical English forms. Reject `Nagisa Good Ending` and `Common Route Bad Ending`.
- Japanese uses `グッドエンド`, `バッドエンド`, `トゥルーエンド` or `汐エンド`. Flag English `Ending` and `共通ルート` in ending labels. Separate numeric suffixes with one space in all locales.

## 3. Review terminology in context

Trace route names, character spellings, Light Orbs and special events to the glossary. Distinguish character routes from local choice and condition branches. Allow dated English short tags describing a local branch. Check that the same event is recognizable in the chart, notes and UI.

Resolve each condition node’s `textId` in its section. Compare it with its source title. Flag trailing `?` or `？`, Chinese `是否` (also in short tags), endings `线进入` or `线完全进入`, and straight English apostrophes in conditions or route possessives. Use `’`.

## 4. Read for localization and typography

Read corresponding paragraphs together. Flag unexplained kana, romaji or untranslated English in Chinese and English, and unlocalized names such as `PROTOTYPE` in Japanese editorial or UI copy. Distinguish official titles and creator handles. Keep `CLANNAD ~After Story~` for the published work, preserve the TBS credit and use `AFTER STORY` for the game arc.

Check Japanese editorial pages for consistent polite register and route notes for plain register. Use `・` in Japanese prose, preserving ASCII `·` only in code paths and machine metadata. Check UI spacing in `PC 版`, tight fractions such as `{count}/12` and full-width `／` between compound labels. Cite each violation by file, line, key and applicable convention.
