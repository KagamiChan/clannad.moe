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
title. `node scripts/web/validate.ts` checks the suffix in all three languages and ignores
case only in English.

For personal routes and AFTER STORY, CI runs `scripts/web/validate.ts` to
check date and arc prefix formatting in condition and selection titles.
These checks exclude the Common Route (`sections/public/*.json`).

- **English**: Use full month names (no `Apr` abbreviations or bare ordinals
  like `23rd:`), a colon separator rather than a middle dot after a date or
  recap/check label, and an uppercase letter immediately after the colon (for
  example, “April 28: Tomoyo joined the team” and “School Life, April 28:
  Tomoyo joined the team”).
- **Japanese**: Use full `M月D日` dates (no bare `D日`) and a comma separator
  `、` instead of a full-width colon `：` on dated or arc prefixes.
- **Chinese**: Use compact `M月D日` dates without spaces around `月` or `日`
  (no bare `D日`) and a full-width comma `，` instead of `：` on dated or arc
  prefixes.

Editors review Japanese register separately from CI. Use plain form
(`だ`/`である`) in notes, comments, and asides for personal routes and AFTER
STORY. Preserve Steam choice options and quotations inside `「...」` verbatim.

For every other condition, describe the actual check. Read the VM
`scriptPoints` in context, including the selected predicate and its scope.
Follow the alternatives and negations in `conditionFormula`. For `orbs`, preserve
the exact, minimum or maximum Light Orb count. Distinguish an earlier
choice, a route commitment and a prior clear. Keep detailed rules in Condition
basis.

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
skip-cause corpus counts and negative cases in `scripts/test/guide-skip-causes.test.ts`
(and schema rejection cases in `scripts/test/guide-loader-rejections.test.ts`) current
and inspect both skip semantics in the ConditionBranch gallery.
