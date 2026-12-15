# Scene and condition titles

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
