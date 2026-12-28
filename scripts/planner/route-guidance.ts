import { formulaBranches, formulaRefs } from '@clannad/core/condition-formula'
import { addSaveGuidance } from './save-guidance.ts'
import { addSkillGuidance } from './skill-guidance.ts'
import { addCastGuidance } from './cast-guidance.ts'
import { addEndingGuidance } from './ending-guidance.ts'
import type { MenuTable } from '@clannad/core/menu-table'
import type { SaveBindings } from './guide-loader.ts'
import { parseSelectTemplate, routeIdForBadge, routeTextResolver } from '@clannad/core/node-labels'
import type { SkipCauses, StoredSection } from '@clannad/core/node-schema'
import type {
  ChoiceRef,
  CommentSelectRef,
  GuidanceRule,
  NodeIndexEntry,
  OptionEventLinks,
  RouteGuidance,
} from '@clannad/core/types'

type Node = StoredSection['nodes'][number]
type Row = {
  kind: GuidanceRule['kind'] | 'aside' | 'caution' | 'summary' | 'select' | 'retry' | 'conditional-retry'
  key: string
  refs: CommentSelectRef[]
  date?: string
  labels?: Record<string, string | number>
}

function guidanceContext(
  sections: ReadonlyMap<string, StoredSection>,
  nodes: ReadonlyMap<string, { sectionId: string; node: Node }>,
  parents: ReadonlyMap<string, string>,
  saves: SaveBindings,
  menuTable: MenuTable,
  links: OptionEventLinks,
  skipCauses: SkipCauses,
  gamebookTarget: string,
  check: (ok: unknown, message: string) => asserts ok,
) {
  const result = new Map<string, Row[]>()
  const get = (id: string) => nodes.get(id)!.node
  const ref = (id: string): CommentSelectRef => ({ kind: 'node', sectionId: nodes.get(id)!.sectionId, nodeId: id })
  const route = (key: string): CommentSelectRef => ({ kind: 'route', routeId: routeIdForBadge(key), effect: 'enter' })
  function date(sectionId: string) {
    const day = sectionId.match(/^public\/apr-(\d+)$/)
    check(day, 'Expected a School Life day at ' + sectionId)
    return '4/' + day[1]
  }
  function one<T>(items: T[], id: string): T {
    check(items.length === 1, 'Expected one route guidance binding at ' + id)
    return items[0]
  }
  function related(id: string, incoming = false) {
    return sections
      .get(nodes.get(id)!.sectionId)!
      .edges.filter((e) => (incoming ? e.to === id : e.from === id))
      .map((e) => get(incoming ? e.from : e.to))
  }
  const next = (id: string) => one(related(id), id)
  const prev = (id: string) => one(related(id, true), id)
  const section = (id: string) => sections.get(nodes.get(id)!.sectionId)!
  const arms = (id: string) => formulaBranches(section(id), id)
  const pick = (arm: string) => {
    const link = get(arm).choiceRef
    check(link, 'Missing earlier choice at ' + arm)
    return get(link.nodeId)
  }
  const earlier = (id: string) => {
    const link = get(id).conditionRef
    check(link, 'Missing earlier event at ' + id)
    return get(link.nodeId)
  }
  const sibling = (id: string) =>
    one(
      related(prev(id).id).filter((n) => n.id !== id),
      id,
    )
  function note(id: string, ...rows: Row[]) {
    for (const { kind } of rows) {
      if (kind === 'summary') check(!get(id).comment?.selectRefs, 'Manual summary references at ' + id)
      if (kind === 'caution' || kind === 'summary' || kind === 'select')
        check(!get(id).comment?.[`${kind}Id`], 'Derived ' + kind + ' has a manual owner at ' + id)
    }
    result.set(id, [...(result.get(id) ?? []), ...rows])
  }
  return {
    sections,
    nodes,
    parents,
    saves,
    menuTable,
    links,
    skipCauses,
    gamebookTarget,
    check,
    result,
    get,
    ref,
    route,
    date,
    one,
    related,
    note,
    next,
    prev,
    section,
    arms,
    pick,
    earlier,
    sibling,
  }
}

export type GuidanceContext = ReturnType<typeof guidanceContext>

// Use live script bindings, the condition formula and the achievement target.
// The End is on the sibling path, not the Steam grant.
function addGamebook(ctx: GuidanceContext) {
  const { get, prev, next, sibling, one, ref, route, note, menuTable, gamebookTarget } = ctx
  const check: GuidanceContext['check'] = ctx.check
  function answer(site: string, index: number) {
    const binding = one(
      menuTable.bindings.filter((m) => m.role === 'live-choice' && m.scriptMenuId === site),
      site,
    )
    const id = binding.choiceNodes[index]
    check(id, 'Missing gamebook answer at ' + site)
    return get(id)
  }
  const read = answer('0420:279', 1)
  const menu = prev(read.id)
  const book = next(read.id)
  const gate = prev(prev(menu.id).id)
  const formula = gate.conditionFormula
  check(
    formula?.kind === 'all' && formula.items.length === 2 && ctx.next(ctx.arms(gate.id).yes.id).id === menu.id,
    'Missing gamebook entrance at ' + gate.id,
  )
  const [excluded, fortune] = formula.items
  check(
    excluded.kind === 'not' &&
      excluded.expr.kind === 'all' &&
      excluded.expr.items.length === 2 &&
      fortune.kind === 'any' &&
      fortune.items.length === 2,
    'Invalid gamebook clauses at ' + gate.id,
  )
  const [early, exception] = excluded.expr.items
  const [first, second] = fortune.items
  check(
    early.kind === 'picked' &&
      exception.kind === 'not' &&
      exception.expr.kind === 'picked' &&
      first.kind === 'picked' &&
      second.kind === 'picked',
    'Invalid gamebook choices at ' + gate.id,
  )
  const routes = get(early.ref.nodeId)
    .routeBadges.filter((b) => b.effect === 'enter')
    .map((b) => route(b.key))
  check(routes.length === 2, 'Missing early routes at ' + gate.id)
  const other = prev(second.ref.nodeId)
  const visit = next(sibling(prev(gate.id).id).id)
  const cause = ctx.skipCauses.causes[visit.id]
  check(cause?.bypasses === null, 'Missing dorm visit at ' + visit.id)
  const seen = one(cause.expr.items, visit.id)
  check(seen.kind === 'observed', 'Missing dorm visit recap at ' + visit.id)
  const dorm = ctx.pick(seen.ref.nodeId)
  const stay = answer('4420:427', 1)
  const help = answer('7100:270', 0)
  const commitment = one(
    next(stay.id).routeBadges.filter((b) => b.effect === 'enter'),
    stay.id,
  )
  note(prev(first.ref.nodeId).id, {
    kind: 'select',
    key: 'bookFortune',
    refs: [first.ref.nodeId, gate.id, other.id, book.id].map(ref),
  })
  note(other.id, {
    kind: 'select',
    key: 'bookConditions',
    refs: [
      ...[
        first.ref.nodeId,
        second.ref.nodeId,
        prev(early.ref.nodeId).id,
        sibling(early.ref.nodeId).id,
        exception.expr.ref.nodeId,
        dorm.id,
        stay.id,
        help.id,
        book.id,
      ].map(ref),
      ...routes,
      ref(visit.id),
    ],
  })
  note(menu.id, { kind: 'select', key: 'bookStart', refs: [ref(read.id), ref(book.id)] })
  note(book.id, {
    kind: 'select',
    key: 'bookBypass',
    refs: [ref(gate.id), ref(visit.id), ref(stay.id), ref(help.id), route(commitment.key)],
  })
  const rose = prev(gamebookTarget)
  const steve = prev(prev(rose.id).id)
  const shelf = prev(prev(steve.id).id)
  check(
    shelf.id === answer('0555:151', 0).id &&
      steve.id === answer('0555:201', 1).id &&
      rose.id === answer('0555:225', 1).id,
    'Invalid ACH_GAMEBOOK path',
  )
  const end = next(answer('0555:160', 1).id)
  for (const id of [book.id, gamebookTarget])
    note(id, { kind: 'summary', key: 'bookAchievement', refs: [shelf.id, steve.id, rose.id, end.id].map(ref) })
}

/** Use the physical questions and the existing recaps as the source of
prerequisites. Only the two endings highlighted at the fork are editorial. */
function schoolLife(ctx: GuidanceContext) {
  const { menuTable, get, one, nodes, ref, route, prev, next, sibling, arms, earlier, note, section } = ctx
  const check: GuidanceContext['check'] = ctx.check
  function menu(key: string) {
    const m = one(
      menuTable.bindings.filter((b) => b.role === 'live-choice' && b.scriptMenuId === key),
      key,
    )
    const [a, b] = m.choiceNodes
    check(m.choiceNodes.length === 2 && a && b, 'Expected two choices at ' + key)
    return { id: m.parentId, a, b }
  }
  function recap(scene: string, line: number) {
    const card = one(
      [...nodes.values()].filter(
        ({ node: n }) => n.conditionFormula && n.scriptPoints?.some((p) => p.scene === scene && p.line === line),
      ),
      scene + ':' + line,
    ).node
    return { id: card.id, picks: formulaRefs(card.conditionFormula!).map((r) => r.nodeId) }
  }
  function select(id: string, key: string, ...refs: CommentSelectRef[]) {
    check(get(id).comment && !get(id).comment?.selectRefs, 'Manual school guidance at ' + id)
    note(id, { kind: 'select', key, refs })
  }
  const classRep = menu('3415:135')
  select(classRep.id, 'kotomiClass', ref(classRep.a), ref(classRep.b), route('fujibayashi'), route('kotomi'))
  const courtyard = menu('0415:1341')
  const setup = get(courtyard.id).routeGuidance
  check(setup?.kind === 'sequence', 'Missing courtyard sequence')
  const gate = menu('2415:42'),
    interest = menu('2415:159'),
    talk = menu('0415:1500')
  select(
    gate.id,
    'gateSetup',
    ref(gate.b),
    ref(interest.a),
    route('tomoyo'),
    ref(courtyard.a),
    ref(talk.b),
    ref(courtyard.b),
    ref(talk.a),
    ref(setup.ending.nodeId),
  )
  const hall = menu('0415:2196'),
    last = menu('0418:636')
  select(hall.id, 'hallTalks', ref(hall.a), ref(menu('0417:1996').id), ref(last.id), route('misae'))
  const offer = menu('2511:1478')
  const clear = next(offer.a),
    unclaimed = next(arms(clear.id).no.id)
  select(
    last.id,
    'hallOrb',
    ref(last.a),
    ref(last.b),
    route('misae'),
    route(section(offer.id).route),
    ref(next(arms(unclaimed.id).yes.id).id),
    ref(earlier(clear.id).id),
  )

  const drama = menu('0416:1170'),
    sandwich = menu('0416:588')
  const [help, lunch] = recap('seen0420.ss', 29).picks
  check(help === drama.a && lunch === menu('4418:1027').a, 'Invalid Tomoyo re-entry')
  select(
    drama.id,
    'dramaHelp',
    ref(help),
    ref(drama.b),
    route('nagisa'),
    route('fuko'),
    route('misae'),
    route('kappei'),
    route('tomoyo'),
    ref(lunch),
    ref(sandwich.id),
    ref(sandwich.b),
    route('kotomi'),
  )
  const challenge = menu('0417:925')
  select(challenge.id, 'challenges', ref(challenge.b), route('tomoyo'))
  const wait = menu('0417:1821'),
    watch = menu('1418:288')
  const steps = one(get(wait.id).comment?.optionGroups ?? [], wait.id).choices
  check(steps.length === 3, 'Missing classroom encounter at ' + wait.id)
  const [look, door, speak] = steps.map((c) => c.choiceRef.nodeId)
  select(wait.id, 'findFuko', ref(drama.id), ref(help), ref(look), ref(door), ref(speak), route('fuko'))
  select(watch.id, 'watchFuko', ref(prev(speak).id), ref(speak), ref(watch.b), ref(watch.a), route('fuko'))

  const invite = menu('5422:49')
  const meeting = recap('seen0424.ss', 1101)
  const [early, late, window, job, reply] = meeting.picks
  check(
    meeting.picks.length === 5 &&
      window === menu('6421:104').b &&
      job === menu('7100:270').a &&
      reply === menu('2422:265').b,
    'Invalid Yukine deferral',
  )
  select(
    invite.id,
    'meetYukine',
    ...[prev(job).id, sibling(job).id, prev(window).id, sibling(window).id, window, job, reply, early, late].map(ref),
  )
  const yes = arms(meeting.id).yes,
    follow = next(yes.id)
  check(!get(meeting.id).comment?.selectRefs && earlier(follow.id).id === invite.id, 'Invalid Yukine recap')
  note(meeting.id, {
    kind: 'summary',
    key: 'commitYukine',
    refs: [route('yukine'), ref(follow.id), ref(yes.id), ref(invite.a)],
  })
  const fork = menu('6444:392'),
    stay = menu('6424:651')
  const ends = get(fork.id).routeGuidance
  check(ends?.kind === 'routeFork', 'Missing hallway endings')
  select(
    fork.id,
    'hallFork',
    ref(stay.id),
    ref(stay.a),
    ref(watch.id),
    ref(watch.b),
    ref(fork.a),
    route('fuko'),
    route('nagisa'),
    ref(next(fork.b).id),
    ref(ends.first.nodeId),
    ref(ends.second.nodeId),
  )
}

/** Resolve shared paths, route badges and verified save rules before localization. */
export function compileRouteGuidance(...args: Parameters<typeof guidanceContext>) {
  const ctx = guidanceContext(...args)
  const { sections, nodes, parents, saves, result, get, ref, route, date, one, related, note } = ctx
  const check: GuidanceContext['check'] = ctx.check
  const enters = (n: Node) => n.routeBadges.filter((badge) => badge.effect === 'enter').map((badge) => badge.key)
  function path(n: Node) {
    const group = one(n.comment?.optionGroups ?? [], n.id)
    return group.choices.map((c) => bind(c.choiceRef).id)
  }
  function bind(r: ChoiceRef) {
    check(nodes.get(r.nodeId)?.sectionId === r.sectionId, 'Invalid route guidance reference ' + r.nodeId)
    return get(r.nodeId)
  }
  function add(id: string, rows: Row[]) {
    check(!result.has(id) && get(id).comment && !get(id).comment?.selectId, 'Conflicting route guidance at ' + id)
    result.set(id, rows)
  }
  for (const { node: owner, sectionId } of nodes.values()) {
    const spec = owner.routeGuidance
    if (!spec) continue
    const id = owner.id
    switch (spec.kind) {
      case 'sequence': {
        const steps = path(owner)
        check(steps.length === 3 && bind(spec.ending).kind === 'quit', 'Invalid sequence at ' + id)
        const extra = steps[2]
        const extended = enters(get(extra))
        const first = enters(get(steps[0]))
        const other = one(
          first.filter((k) => !extended.includes(k) && routeIdForBadge(k) !== spec.ending.sectionId),
          id,
        )
        check(extended.length === 2, 'Invalid additional step at ' + id)
        add(id, [
          { kind: 'checklist', key: 'path', date: date(sectionId), refs: steps.slice(0, -1).map(ref) },
          {
            kind: 'outcome',
            key: 'sequence',
            refs: [route(other), ref(spec.ending.nodeId), ref(extra), ...extended.map(route)],
          },
        ])
        break
      }
      case 'encounter': {
        const choice = one(path(owner), id)
        const target = one(enters(get(choice)), choice)
        const person = 'route.' + routeIdForBadge(target) + '.title'
        const other = one(
          related(id).filter((n) => n.id !== choice && enters(n).length),
          id,
        )
        const exit = one(
          related(id).filter((n) => !enters(n).length),
          id,
        )
        const next = one(related(choice), choice)
        const finish = one(
          related(next.id).filter((n) => enters(n).includes(target)),
          next.id,
        )
        const [help, meet] = spec.requires.map(bind)
        const helper = one(
          enters(help).filter((k) => k !== target),
          help.id,
        )
        const menu = parents.get(help.id)
        check(menu, 'Expected a prerequisite menu at ' + help.id)
        const decline = one(
          related(menu).filter((n) => n.id !== help.id),
          menu,
        )
        const alt = bind(spec.alternativeMenu)
        add(alt.id, [
          {
            kind: 'case',
            key: 'alternative',
            labels: { person },
            date: date(spec.requires[0].sectionId),
            refs: [ref(menu), ref(help.id), ref(decline.id)],
          },
          { kind: 'checklist', key: 'path', date: date(spec.alternativeMenu.sectionId), refs: path(alt).map(ref) },
          {
            kind: 'outcome',
            key: 'encounterOnly',
            labels: { person },
            date: date(sectionId),
            refs: [ref(choice), ref(finish.id), route(target)],
          },
        ])
        add(id, [
          {
            kind: 'outcome',
            key: 'exclusive',
            labels: { person },
            refs: [ref(other.id), route(one(enters(other), other.id)), route(target)],
          },
          {
            kind: 'outcome',
            key: 'encounter',
            labels: {
              person,
              helper: 'route.' + routeIdForBadge(helper) + '.title',
              firstDay: 'section.' + spec.requires[0].sectionId + '.title',
              secondDay: 'section.' + spec.requires[1].sectionId + '.title',
            },
            refs: [ref(choice), ref(finish.id), ref(exit.id), ref(help.id), ref(meet.id), route(target)],
          },
        ])
        break
      }
      case 'conditionalEntry': {
        const trigger = one(
          related(id).filter((n) => enters(n).length),
          id,
        )
        const destination = route(one(enters(trigger), trigger.id))
        const via = bind(spec.via)
        const menu = parents.get(via.id)
        check(menu, 'Expected an entry choice at ' + via.id)
        const arm = one(related(menu, true), menu)
        const condition = one(related(arm.id, true), arm.id).conditionFormula
        check(condition?.kind === 'any', 'Expected route alternatives before ' + menu)
        const alternatives = condition.items.map((item) => {
          check(item.kind === 'all' || item.kind === 'any', 'Expected a route clause at ' + menu)
          const key = one(item.routes ?? [], menu)
          for (const pick of item.items) {
            check(
              pick.kind === 'picked' && one(enters(bind(pick.ref)), pick.ref.nodeId) === key,
              'Route label disagrees with the choices at ' + menu,
            )
          }
          return key
        })
        check(
          alternatives.length === 2 && alternatives[0] !== alternatives[1],
          'Expected two distinct routes at ' + menu,
        )
        const routes = alternatives.map(route)
        add(id, [
          { kind: 'require', key: 'entry', date: date(sectionId), refs: [ref(trigger.id), ...routes] },
          {
            kind: 'case',
            key: 'automatic',
            date: date(spec.via.sectionId),
            refs: [...routes, route(sections.get(sectionId)!.route), destination],
          },
          { kind: 'case', key: 'manual', refs: [...routes, ref(menu), ref(via.id), destination] },
        ])
      }
    }
  }
  const counts = new Map<string, Record<string, number>>()
  // The shared April 26/28 episodes count once. Use the Nagisa callers
  // for those episodes, just as in the checked completion sequence.
  function at(scene: number, line: number, kind: Node['kind']) {
    const file = 'seen' + String(scene).padStart(4, '0') + '.ss'
    return one(
      [...nodes.values()].filter(
        ({ node }) => node.kind === kind && node.scriptPoints?.some((p) => p.scene === file && p.line === line),
      ),
      file + ':' + line,
    ).node
  }
  const school = [
    [416, 11],
    [418, 12],
    [420, 10],
    [422, 12],
    [424, 11],
    [6426, 10],
    [6428, 10],
    [6502, 1235],
    [6506, 10],
    [6511, 997],
  ].map(([scene, line]) => at(scene, line, 'option'))
  const after = [at(6800, 27, 'option'), at(6802, 8120, 'option')]
  const summary = school[0].comment?.summaryId
  check(summary, 'Missing Illusionary World summary')
  counts.set(summary, { total: school.length + after.length, school: school.length, after: after.length })
  for (const [gate, ending, slot] of [
    [at(6800, 10667, 'condition'), at(7200, 2383, 'quit'), 'minimum'],
    [at(6801, 5055, 'condition'), at(6803, 649, 'quit'), 'exact'],
  ] as const) {
    const f = gate.conditionFormula
    check(ending.endingMeta && f?.kind === 'orbs' && slot in f, 'Invalid held-orb gate at ' + gate.id)
    const value = 'minimum' in f ? f.minimum : 'exact' in f ? f.exact : undefined
    check(value !== undefined, 'Missing held-orb count at ' + gate.id)
    counts.set(ending.endingMeta.safeTagId, { [slot]: value })
  }
  // Each top-level checklist awards one point per satisfied clause. The
  // last choice precedes the threshold check, so include its point first.
  for (const { sectionId, node } of nodes.values()) {
    const formula = node.conditionFormula
    if (formula?.kind !== 'atLeast') continue
    const choices = new Set(formulaRefs(formula).map((r) => r.nodeId))
    const first = [...nodes.keys()].find((id) => choices.has(id))
    const start = first && parents.get(first)
    const last = one(related(node.id, true), node.id)
    check(start && choices.has(last.id) && formula.minimum > 0, 'Invalid affection checklist at ' + node.id)
    const { no } = formulaBranches(sections.get(sectionId)!, node.id)
    const request = one(related(no.id), no.id)
    const [answer, ending] = one(
      related(request.id).flatMap((option) =>
        related(option.id)
          .filter((n) => n.endingKind === 'bad')
          .map((n) => [option, n] as const),
      ),
      request.id,
    )
    const labels = { score: 'event.Impression.label', minimum: formula.minimum }
    counts.set(node.textId, { minimum: formula.minimum })
    note(start, {
      kind: 'caution',
      key: 'affection',
      labels,
      refs: [ref(node.id), ref(last.id), ref(request.id), ref(answer.id), ref(ending.id)],
    })
    note(last.id, {
      kind: 'outcome',
      key: 'affectionCheck',
      labels: { ...labels, below: formula.minimum - 1 },
      refs: [ref(request.id)],
    })
  }

  for (const event of saves.events) {
    if (event.fact !== 'hit64') continue
    const { counter, target } = event
    const spec = get(target).targetRule
    check(counter && spec?.kind === 'choices' && spec.clear, 'Missing combo counter at ' + target)
    const { bonus, minimum, recordChoice } = counter
    const trigger = one(related(target, true), target)
    const menu = parents.get(trigger.id)
    const early = parents.get(recordChoice)
    check(menu && early && early !== menu, 'Expected separate combo choices at ' + target)
    const section = sections.get(nodes.get(target)!.sectionId)!
    const clear = one(
      section.nodes.filter((n) => n.persistentGuard?.kind === 'flag' && n.persistentGuard.flag === spec.clear),
      target,
    )
    check(!get(menu).comment?.selectId && !get(early).comment?.selectId, 'Combo hints must be derived at ' + target)
    note(early, { kind: 'outcome', key: 'comboRecord', labels: { bonus }, refs: [ref(recordChoice)] })
    note(menu, {
      kind: 'require',
      key: 'comboStart',
      labels: { bonus, minimum },
      refs: [ref(trigger.id), ref(target), ref(clear.id)],
    })
    const rows: Row[] = [{ kind: 'require', key: 'comboTotal', labels: { bonus, minimum }, refs: [ref(trigger.id)] }]
    // Each group contributes once. The alternative routes into a shared
    // branch must resolve to the same card, even if both choices were made.
    for (const group of spec.groups) {
      const arms = group.map((id) =>
        one(
          section.nodes.filter((n) => n.choiceRef?.nodeId === id && n.scriptPoints?.some((p) => p.branch)),
          id,
        ),
      )
      const next = one([...new Set(arms.map((n) => one(related(n.id), n.id)))], target)
      const gated = next === clear
      const effect = gated ? one(related(formulaBranches(section, clear.id).yes.id), clear.id) : next
      check(effect.kind === 'option' && !counts.has(effect.textId), 'Invalid combo bonus at ' + effect.id)
      counts.set(effect.textId, { bonus })
      check(group.length === 1 || (!gated && group.length === 2), 'Unexpected combo alternatives at ' + effect.id)
      rows.push({
        kind: 'checklist',
        key: gated ? 'comboBoth' : group.length === 1 ? 'path' : 'comboEither',
        refs: [...group.map(ref), ...(gated ? [ref(clear.id)] : []), ref(effect.id)],
      })
      if (gated) {
        const question = parents.get(group[0])
        check(
          question && get(question).comment?.optionGroups.some((g) => g.participants?.includes('koumura')),
          'Missing Koumura combo choice at ' + group[0],
        )
        note(question, { kind: 'summary', key: 'koumuraCombo', refs: [ref(group[0]), ref(clear.id), ref(target)] })
        continue
      }
      if (group.length > 1) continue
      const choice = group[0]
      for (const { node } of nodes.values()) {
        if (node.comment?.optionGroups.some((g) => g.choices.at(-1)?.choiceRef.nodeId === choice))
          note(node.id, { kind: 'outcome', key: 'comboBonus', labels: { bonus }, refs: [ref(choice), ref(target)] })
      }
    }
    note(target, ...rows)
  }
  addGamebook(ctx)
  addSaveGuidance(ctx)
  addSkillGuidance(ctx)
  addCastGuidance(ctx)
  // The same physical prompts are checked by SubEvent in the VM audit.
  // Historical copies of a question do not start another episode.
  for (const { role, scriptMenuId, parentId } of ctx.menuTable.bindings) {
    if (role !== 'live-choice') continue
    if (scriptMenuId === '1503:1063' || scriptMenuId === '0422:141') {
      note(ctx.prev(parentId).id, { kind: 'aside', key: 'optionalEpisode', refs: [] })
    }
    if (scriptMenuId === '0418:456') note(parentId, { kind: 'aside', key: 'referenceVisit', refs: [] })
  }
  schoolLife(ctx)
  addEndingGuidance(ctx)
  return { rules: result, counts }
}

export function localizeRouteGuidance(
  rows: Row[],
  index: Readonly<Record<string, NodeIndexEntry>>,
  core: Readonly<Record<string, string>>,
  check: (ok: unknown, message: string) => asserts ok,
): RouteGuidance {
  const route = routeTextResolver(core)
  const guidance: RouteGuidance = {}
  for (const { kind, key, refs, date, labels = {} } of rows) {
    const template = key === 'path' ? refs.map((_, i) => '{' + i + '}').join(' → ') : core['routeGuide.' + key]
    check(template, 'Missing routeGuide.' + key)
    const slots = new Set(Array.from(template.matchAll(/\{([^{}]+)\}/g), (m) => m[1]))
    const expected = [...refs.map((_, i) => String(i)), ...Object.keys(labels)]
    check(
      slots.size === expected.length && expected.every((slot) => slots.has(slot)),
      'Invalid placeholders in routeGuide.' + key,
    )
    let text = template
    for (const [name, id] of Object.entries(labels)) {
      const label = typeof id === 'number' ? String(id) : core[id]
      check(label, 'Missing route guidance label ' + id)
      text = text.replaceAll('{' + name + '}', label)
    }
    const segments = parseSelectTemplate(text, refs, (r) =>
      r.kind === 'node' ? index[r.nodeId].text : route(r.routeId),
    )
    if (kind === 'aside' || kind === 'caution' || kind === 'summary' || kind === 'select') {
      check(!guidance[kind], 'Duplicate derived ' + kind + ' at ' + key)
      guidance[kind] = segments
    } else if (kind === 'retry' || kind === 'conditional-retry') {
      check(!guidance.retry, 'Duplicate retry at ' + key)
      guidance.retry = { kind, text: segments.map((s) => s.text).join('') }
    } else (guidance.rules ??= []).push({ kind, date, segments })
  }
  return guidance
}
