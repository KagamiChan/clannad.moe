# Scene and condition titles

## Route entry dates

Use a bare calendar date for Common Route day entries. For a personal route,
prefix the entry date with the localized route name. Use a space in Chinese
and Japanese and a spaced middle dot in English, as in “Misae’s route · April 21”.
Keep the entry node text in the section locale file and its node index entry identical.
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
title. `pnpm validate` checks the suffix in all three languages and ignores
case only in English.

For every other condition, describe the actual check. Read the VM
`scriptPoints` in context, including the selected predicate and its scope.
Follow the alternatives and negations in `conditionFormula` and preserve
exact versus minimum counts in `progressRequirement`. Distinguish an earlier
choice, a route commitment and a prior clear. Keep detailed rules in Condition
basis.

Update each locale’s section and node index together. Check dependent titles,
search results and the rendered cards with `pnpm check` and `pnpm check:chart`.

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

A badge can also mark paths that converge at the next scene. For example,
`gunfight_0370` and `gunfight_0380` both lead to `gunfight_0430`. Only the
latter represents the missing menu. Describe the common result without
crediting a skipped choice to the player.

For a formula, intersect the skipped histories with the result being
explained. For example, the lunch decision at `seen4418.ss` lines 1019–1027
also depends on the drama club promise. Continuing with Kotomi without
that promise bypasses the menu but sets the flag tested at
`seen6418.ss` line 583. That bypass belongs to the opposite outcome.
Only missing the earlier decision to stay with Kotomi explains the skipped
menu on the Nagisa outcome.

Run `pnpm validate` for reference and incoming path checks. Keep the
corpus counts and negative cases in `scripts/regressions.test.ts` current
and inspect both skip semantics in the ConditionBranch gallery.
