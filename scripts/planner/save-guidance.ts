import { optionEndingExclusions } from '@clannad/core/option-events'
import { formulaBranches } from '@clannad/core/condition-formula'
import type { GuidanceContext } from './route-guidance.ts'

/** Bind School Life advice to the same archived answers and award branches as the planner. */
export function addSaveGuidance(ctx: GuidanceContext) {
  const { sections, nodes, parents, saves, note, ref, route, one, related, get, next, prev } = ctx
  const check: GuidanceContext['check'] = ctx.check
  const parent = (id: string) => {
    const owner = parents.get(id)
    check(owner, 'Missing save choice parent at ' + id)
    return owner
  }
  const school = saves.school
  const clear = saves.clears.find((c) => c.kind === 'clear' && c.flag === school.requires)
  check(clear?.kind === 'clear', 'Missing School Life ending')
  const ending = one(clear.endings, 'school save')
  const replay = saves.clears.find((c) => c.kind === 'clear' && c.replay)
  check(replay?.kind === 'clear', 'Missing replay ending')
  const final = get(one(replay.endings, 'replay ending'))
  check(final.endingKind === 'true', 'Expected a true ending on replay')
  const after = sections.get(nodes.get(final.id)!.sectionId)!
  const overwrite = school.overwriteAnswer ? 'save.yes' : 'save.no'
  const keep = school.overwriteAnswer ? 'save.no' : 'save.yes'
  note(
    ending,
    { kind: 'summary', key: 'schoolAuto', refs: [route(after.route)] },
    { kind: 'caution', key: 'schoolPrompt', refs: [route(after.route)], labels: { overwrite, keep } },
  )
  const transfer = (question: string) =>
    one(
      after.nodes.filter((n) => n.conditionRef?.nodeId === question),
      question,
    )
  const branch = (id: string, answer: string) =>
    one(
      related(id).filter((n) => n.choiceRef?.nodeId === answer),
      id,
    )
  function award(gate: string) {
    const f = get(gate).conditionFormula
    check(f?.kind === 'not' && f.expr.kind === 'flag', 'Expected an unclaimed orb test at ' + gate)
    const card = next(formulaBranches(after, gate).yes.id)
    const flag = f.expr.flag
    check(
      after.clearAwards?.some((a) => a.cardId === card.id && a.flag === flag),
      'Missing orb award at ' + gate,
    )
    return card.id
  }

  // Follow the archived answer through the follow-up menu to its shared orb test.
  const menus = new Set(parents.values())
  const feeling = one(
    school.records.filter(
      (r) => r.fallback && related(transfer(r.question).id).some((arm) => related(arm.id).some((n) => menus.has(n.id))),
    ),
    ending,
  )
  const test = transfer(feeling.question)
  const yes = one(feeling.answers, feeling.question).value
  const menu = next(branch(test.id, yes).id)
  const gate = one([...new Set(related(menu.id).map((n) => next(n.id)))], menu.id)
  note(feeling.question, {
    kind: 'select',
    key: 'schoolOrb',
    refs: [ref(yes), ref(award(gate.id)), ref(ending)],
    labels: { overwrite },
  })
  note(test.id, { kind: 'caution', key: 'schoolLoad', refs: [ref(ending)], labels: { overwrite } })

  const graduation = one(
    after.nodes.filter((n) => n.eventMark === 'Graduation'),
    after.sectionId,
  )
  const visits = [...nodes.values()].flatMap(({ sectionId, node }) =>
    (node.comment?.optionGroups ?? [])
      .filter((g) => g.graduationGuest === 'koukoStory')
      .map((group) => ({ sectionId, node, group })),
  )
  const earlier = one(
    visits.filter((v) => v.sectionId !== after.sectionId),
    graduation.id,
  )
  const help = earlier.group.choices.at(-1)!.choiceRef.nodeId
  const question = parent(help)
  const record = one(
    school.records.filter((r) => r.question === question),
    question,
  )
  check(record.answers.some((a) => a.value === help) && record.fallback === null, 'Missing help record at ' + question)
  const other = one(
    record.answers.filter((a) => a.value !== help),
    question,
  ).value
  const starts = transfer(question)
  const first = next(branch(starts.id, help).id)
  const path = one(
    visits.filter((v) => v.node === first),
    first.id,
  ).group.choices.map((c) => c.choiceRef.nodeId)
  const last = next(path.at(-1)!)
  const visit = one(
    visits.filter((v) => v.node === last && v.group.appearances?.includes('Graduation')),
    last.id,
  )
  const bypass = one(
    visit.group.eventRoles?.filter((r) => r.event === 'Graduation' && r.role === 'alternative') ?? [],
    last.id,
  )
  check(bypass.role === 'alternative', 'Missing graduation alternative at ' + last.id)
  const revisit = one(
    after.nodes.filter((n) => n.conditionRef?.nodeId === parent(path.at(-1)!)),
    last.id,
  )
  const gain = award(next(branch(revisit.id, path.at(-1)!).id).id)
  note(first.id, { kind: 'summary', key: 'yoshinoStory', refs: [ref(path[0]), ref(bypass.bypass.nodeId), ref(gain)] })
  const savedEnd = one(
    saves.targets.filter((t) => after.nodes.some((n) => n.id === t.id && n.endingKind === 'ending')),
    starts.id,
  )
  // The same answer both unlocks Yoshino's saved story and determines which
  // ending follows the lodging decision in Kappei's chapter.
  const advice = earlier.node
  const choices = earlier.group.choices.map((p) => p.choiceRef.nodeId)
  const exclusion = one(advice.endingExclusions ?? [], advice.id)
  const good = one(exclusion.excludedTargets, advice.id)
  const chapter = sections.get(good.sectionId)!
  const enter = one(
    [...nodes.values()].filter(({ node }) =>
      node.jumps.some((j) => j.kind === 'transition' && j.target.sectionId === chapter.sectionId),
    ),
    good.nodeId,
  ).node
  const requirements = prev(prev(enter.id).id)
  const formula = requirements.conditionFormula
  check(formula?.kind === 'all', 'Missing route entry at ' + requirements.id)
  const firstDay = formula.items
    .filter((i) => i.kind === 'picked')
    .map((i) => i.ref)
    .sort((a, b) => a.sectionId.localeCompare(b.sectionId))[0]
  check(firstDay, 'Missing first choice at ' + requirements.id)
  const resume = firstDay.nodeId
  const recap = one(
    chapter.nodes.filter((n) => n.conditionRef?.nodeId === question),
    question,
  )
  const findRoom = prev(recap.id)
  const leave = ctx.sibling(findRoom.id)
  const finish = next(branch(recap.id, other).id)
  const alternate = next(leave.id)
  const orb = one(chapter.clearAwards ?? [], good.nodeId)
  check(choices.length === 3, 'Incomplete path to ' + question)
  note(advice.id, {
    kind: 'select',
    key: 'helpYoshino',
    refs: [
      ...choices.map(ref),
      ref(good.nodeId),
      ref(orb.cardId),
      ref(resume),
      ref(parent(resume)),
      route(chapter.route),
      ref(requirements.id),
      route(ctx.section(ending).route),
      ref(other),
      ref(starts.id),
      ref(gain),
      ref(savedEnd.id),
    ],
  })
  for (const choice of choices) {
    const skip = ctx.sibling(choice)
    one(optionEndingExclusions(skip, prev(skip.id)), 'lodging outcomes after ' + skip.id)
    note(skip.id, {
      kind: 'aside',
      key: 'lodging',
      refs: [parent(findRoom.id), findRoom.id, finish.id, leave.id, alternate.id].map(ref),
    })
  }
  note(starts.id, {
    kind: 'caution',
    key: 'schoolHelp',
    labels: { overwrite, count: path.length + 1 },
    refs: [ref(question), ref(help), ref(other), ref(gain), ref(savedEnd.id), ref(ending), ref(first.id)],
  })
  note(graduation.id, {
    kind: 'caution',
    key: 'schoolGuests',
    labels: { overwrite },
    refs: [
      ref(question),
      ref(help),
      ref(bypass.bypass.nodeId),
      ref(last.id),
      ref(one(visit.group.choices, last.id).choiceRef.nodeId),
      ref(ending),
    ],
  })

  const spend = one(
    saves.clears.filter((c) => c.kind === 'spend'),
    'orb spend',
  )
  const source = one(
    after.nodes.filter((n) => {
      const f = n.conditionFormula
      return f?.kind === 'not' && f.expr.kind === 'flag' && f.expr.flag === spend.flag
    }),
    'spent orb',
  )
  const park = next(formulaBranches(after, source.id).no.id)
  const pick = one(
    related(park.id).filter((n) => next(n.id).kind === 'condition'),
    park.id,
  )
  const recovered = award(next(pick.id).id)
  const extra = award(next(recovered).id)
  const enabled = after.clearAwards!.filter((a) => spend.enables.includes(a.flag)).map((a) => a.cardId)
  check(enabled.length === 2 && enabled.includes(recovered) && enabled.includes(extra), 'Wrong orb recovery awards')
  const threshold = one(
    after.nodes.filter((n) => n.conditionFormula?.kind === 'orbs' && 'exact' in n.conditionFormula),
    final.id,
  ).conditionFormula
  check(threshold?.kind === 'orbs' && 'exact' in threshold, 'Missing true ending orb threshold')
  for (const section of sections.values())
    for (const wish of section.lightOutcomes ?? []) {
      note(wish.cardId, {
        kind: 'caution',
        key: 'wish',
        labels: { orbs: threshold.exact },
        refs: [ref(pick.id), ref(recovered), ref(extra), ref(final.id)],
      })
    }

  const cycle = one(
    saves.clears.filter((c) => c.kind === 'counter'),
    'rap cycle',
  )
  const tape = prev(cycle.guard)
  const menuId = parent(cycle.advanceChoice)
  const day = sections.get(nodes.get(cycle.guard)!.sectionId)!
  check(next(formulaBranches(day, cycle.guard).yes.id).id === menuId, 'Rap choice is outside the counter guard')
  const skip = one(
    related(menuId).filter((n) => n.id !== cycle.advanceChoice),
    menuId,
  )
  const refs = [ref(tape.id), ref(cycle.advanceChoice), ref(skip.id)]
  note(parent(tape.id), { kind: 'select', key: 'rapUnlock', refs: [ref(tape.id), ref(menuId)] })
  note(
    menuId,
    { kind: 'caution', key: 'rapCycle', labels: { maximum: cycle.maximum }, refs },
    { kind: 'select', key: 'rapChoice', refs },
  )
}
