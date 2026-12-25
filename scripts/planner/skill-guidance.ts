import { boundMenus } from '@clannad/core/menu-table'
import type { GuidanceContext } from './route-guidance.ts'

/** Read the skill schedule from the same successful choices counted at the final gate. */
export function addSkillGuidance(ctx: GuidanceContext) {
  const { nodes, sections, menuTable, get, related, one, ref, note, route, parents, date } = ctx
  const check: GuidanceContext['check'] = ctx.check
  const live = boundMenus(menuTable).filter((m) => m.role === 'live-choice')
  const parent = (id: string) => {
    const menu = parents.get(id)
    check(menu, 'Missing choice parent at ' + id)
    return menu
  }
  const before = (id: string) =>
    one(
      related(id, true).filter((n) => !n.jumps.some((j) => j.kind === 'retry')),
      id,
    )
  const after = (id: string) => one(related(id), id)
  for (const { node, sectionId } of nodes.values()) {
    if (node.retryAfter) {
      const submenu = one(
        related(node.id).filter((n) => n.id !== parent(node.id)),
        node.id,
      )
      const rooms = related(submenu.id)
      check(rooms.length === node.retryAfter.length, 'Wrong retry room count at ' + node.id)
      note(node.id, { kind: 'conditional-retry', key: 'retryRooms', refs: rooms.map((r) => ref(r.id)) })
    }
    const rule = node.targetRule
    if (rule?.kind !== 'skills') continue
    const f = get(rule.condition).conditionFormula
    check(f?.kind === 'all', 'Missing skill formula at ' + rule.condition)
    const groups = f.items
      .filter((item) => item.kind === 'atLeast')
      .map((item) => {
        const ids = item.items.map((pick) => {
          check(pick.kind === 'picked', 'Expected a skill choice at ' + node.id)
          return pick.ref.nodeId
        })
        const common = ids.filter((id) => nodes.get(id)!.sectionId !== sectionId)
        const dayOf = (id: string) => Number(date(nodes.get(id)!.sectionId).split('/')[1])
        common.sort((a, b) => dayOf(a) - dayOf(b))
        check(common.length, 'Missing School Life skill at ' + node.id)
        return { ids, common, day: dayOf(common[0]), minimum: item.minimum }
      })
      .sort((a, b) => a.day - b.day)
    const count = groups.length
    const minimum = one([...new Set(groups.map((g) => g.minimum))], rule.condition)
    const choices = new Set(groups.flatMap((g) => g.ids))
    const panels = new Set([...choices].map(parent))
    const detailed = live.filter((m) => panels.has(m.parentId) && m.choices.some((c) => c.outcome))
    for (const m of detailed) {
      for (const { nodeId: id, outcome } of m.choices) {
        if (!id) continue
        const jumps = get(id).jumps.filter((j) => j.kind === 'retry')
        if (!jumps.length) continue
        check(!outcome, 'An advancing or exit choice cannot also retry at ' + id)
        check(one(jumps, id).target.nodeId === m.parentId, 'Wrong skill retry at ' + id)
        const forward = related(id).some((n) => n.id !== m.parentId)
        check(forward === choices.has(id), 'Inconsistent skill continuation at ' + id)
        note(
          id,
          forward
            ? { kind: 'conditional-retry', key: 'retryLevel', labels: { minimum }, refs: [] }
            : { kind: 'retry', key: 'retryMiss', refs: [] },
        )
      }
    }

    const final = one(
      detailed.filter((m) => m.choices.some((c) => c.outcome?.kind === 'advance')),
      node.id,
    )
    const advances = final.choices.filter((c) => c.outcome?.kind === 'advance').map((c) => c.nodeId!)
    const special = one(
      advances.filter((id) => !choices.has(id)),
      final.parentId,
    )
    const move = one(
      advances.filter((id) => choices.has(id)),
      final.parentId,
    )
    const gate = before(before(final.parentId).id)
    const skipped = one(
      related(gate.id).filter((n) => n.includesSkipped),
      gate.id,
    )
    const automatic = after(skipped.id)
    check(!get(special).asideNoteIds.length, 'Manual special prank aside at ' + special)
    note(final.parentId, {
      kind: 'select',
      key: 'prankSpecial',
      labels: { count },
      refs: [ref(special), ref(gate.id), ref(skipped.id), ref(automatic.id), ref(move)],
    })
    note(rule.condition, { kind: 'select', key: 'prankTitle', labels: { count }, refs: [ref(node.id)] })

    // The first route panel is reached after a recap of a School Life menu.
    const recap = one(
      detailed.map((m) => before(m.parentId)).filter((n) => n.choiceRef && n.choiceRef.sectionId !== sectionId),
      node.id,
    )
    const test = before(recap.id)
    const start = before(test.id)
    const menu = after(recap.id)
    const bypass = one(
      related(test.id).filter((n) => n.includesSkipped),
      test.id,
    )
    const next = after(bypass.id)
    check(related(menu.id).includes(next), 'Expected a shared date after ' + menu.id)
    note(start.id, {
      kind: 'select',
      key: 'prankGate',
      refs: [ref(test.conditionRef!.nodeId), ref(recap.choiceRef!.nodeId), ref(menu.id), ref(next.id)],
    })

    const first = parent(groups[0].common[0])
    const intro = before(first)
    const initial = sections.get(nodes.get(intro.id)!.sectionId)!
    const routeSection = sections.get(sectionId)!
    note(intro.id, {
      kind: 'summary',
      key: 'prankIntro',
      labels: { parts: panels.size + 1, first: groups[0].day },
      refs: [route(initial.route), route(routeSection.route)],
    })
    note(first, { kind: 'select', key: 'prankFirst', refs: [ref(groups[0].common[0]), ref(intro.id)] })
    const schedule = parent(groups[1].common[0])
    const days = Object.fromEntries(groups.map(({ day }, i) => ['day' + i, day]))
    // The opening offer is worded as a full sentence. Use its short name from the next panel.
    const short = one(
      groups[0].ids.filter((id) => parent(id) === schedule),
      schedule,
    )
    note(schedule, {
      kind: 'select',
      key: 'prankSchedule',
      labels: { minimum, ...days },
      refs: [ref(short), ...groups.slice(1).map((g) => ref(g.common[0])), ref(special)],
    })
    const moving = one(
      groups.filter((g) => g.ids.includes(move)),
      move,
    )
    const second = moving.common[minimum - 1]
    const sleep = rule.referenceRoomAfter.nodeId
    note(parent(second), {
      kind: 'summary',
      key: 'prankLocation',
      labels: { minimum },
      refs: [ref(second), ref(parent(sleep)), ref(sleep)],
    })
  }
}
