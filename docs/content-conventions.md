# Scene and condition titles

## Route entry dates

Use a bare calendar date for Common Route day entries. For a personal route,
prefix the entry date with the localized route name. Use a space in Chinese
and Japanese and a spaced middle dot in English, as in “Misae’s route · April 21”.
Edit entry text only in the section locale file. The loader derives the node index.
Chapter links and drawer buttons use that title directly, so destinations
must be distinct even when they share a date with each other or the source.

## Choice menus

Read the full lead-in to the Steam menu, including the calling scene when the
menu starts a separate script. Check the available choices. Name the action,
person or decision a player can recognize at that point. Keep clear titles.
Replace vague or literary 2008 captions such as “A dull afternoon” with the
specific situation, “Drowsy in afternoon class”. Never reveal a later outcome.

Use the same scene in zh, en and ja, with natural phrasing in each language
and the names in the [glossary](glossary.md). Aim for one or two lines on a
224 px card. Keep explanations in the drawer and dialogue out of titles.

## Conditions

When a condition has a `conditionRef` to a live choice menu and no
`conditionFormula`, repeat the entire localized menu title. An optional date,
time or arc prefix can distinguish repeated scenes. For example, “April 23:
Drowsy in afternoon class” refers to the menu above. Add nothing after the
title. `node scripts/web/validate.ts` checks the suffix in all three languages
and ignores case only in English outside the Common Route.

In the Common Route (`data/locales/*/sections/public/`), dated and time-of-day
condition cards follow one prefix format per language:

- **Simplified Chinese (`zh`)**: day-only prefix with a fullwidth comma (`17日，`,
  `15日或16日，`, `15日和17日，`, `上午，`, `中午，`). Do not prepend `4月` or use
  a colon after the prefix on Common Route cards; cross-month personal routes
  still use `M月D日，`.
- **English (`en`)**: full month-day or time-of-day prefix with a colon and
  space (`April 17: `, `April 15 or 16: `, `April 15 and 17: `, `Morning: `,
  `Noon: `, `Lunch: `), followed by a capitalized title matching the source menu
  title’s casing. Never use ordinal-only prefixes (`15th:`, `21st:`).
- **Japanese (`ja`)**: day-only or time-of-day prefix with a Japanese comma
  (`17日、`, `15日または16日、`, `15日と17日、`, `朝、`, `午前、`, `正午、`,
  `昼休み、`). Do not prepend `4月`, join dates with `か`, or use a fullwidth
  colon `：` after the prefix on Common Route cards.

For every other condition, describe the actual check. Read the VM
`scriptPoints` in context, including the selected predicate and its scope.
Follow the alternatives and negations in `conditionFormula` and preserve
exact versus minimum counts in `progressRequirement`. Distinguish an earlier
choice, a route commitment and a prior clear. Keep detailed rules in Condition
basis.

## Notes, quotes and inline chips

- **Simplified Chinese quotation marks**: Use Simplified Chinese double
  quotation marks (`“...”`) rather than Japanese corner brackets (`「...」`) in
  Simplified Chinese Common Route copy.
- **Inline `{N}` reference chips**: Comment templates render `{N}` node
  placeholders as inline chips. Do not wrap `{N}` node placeholders in
  quotation marks (`"..."`, `“...”`, `「...」`, `'...'`, `‘...’`, or `『...』`).
- **Japanese prose register**: Write Japanese guide notes, summaries and asides
  in plain dictionary style (`だ/である/する`) rather than polite `です/ます`
  style. Verbatim Steam choices and quoted in-game dialogue remain exempt.

Update the section text in each locale. Check dependent titles,
search results and the rendered cards with `pnpm check` and `pnpm test:e2e --project=chart`.

## Skip causes

Author one entry in `data/skip-causes.json` per source menu. Look up the
parent's `conditionRef` first. A branch's `choiceRef` names an answer and
takes precedence only for the visible source link. Keep School Life
references pointing to the original run even when After Story reads them.

Locate the live menu and its alternate sites in the Steam scripts. Trace
the calling scenes, choice writes, enclosing tests and route transfers
against the chart and `generatePlanner`. Work backward to the nearest
choices or condition outcomes that feed the menu. Include every incoming
path, folding options that always rejoin. Link an actual option with
`picked` and an automatic branch with `observed`. An automatic branch can
itself accept a skipped choice, so substituting the original choice can
change the meaning. Keep script text out of the cause file.

Converging paths do not share a skipped-menu badge. For example,
`gunfight_0370` and `gunfight_0380` both lead to `gunfight_0430`. Only the
latter represents the missing menu. Keep the badge on that branch alone.

For a formula, intersect the skipped histories with the result being
explained. For example, the lunch decision at `seen4418.ss` lines 1019–1027
also depends on the drama club promise. The path to the later check at
`seen6418.ss` line 583 already requires that promise. The bypass without
the promise cannot reach this check.
Only missing the earlier decision to stay with Kotomi explains the skipped
menu on the Nagisa outcome.

Run `node scripts/web/validate.ts` for reference and incoming path checks. Keep the
corpus counts and negative cases in `scripts/test/guide-validation.test.ts` current
and inspect both skip semantics in the ConditionBranch gallery.
