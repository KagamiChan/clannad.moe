import { historyDiagram } from '../planner/history-diagram.ts'
import { rankChoices } from '@clannad/core/planner-ranking'
import { allCounts, initialState, forward, type History } from '@clannad/core/planner-transition'
import assert from 'node:assert/strict'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { test } from 'vitest'
import { generateGraph, historySets, verifyForks } from '../planner/generate-planner.ts'
import { createPathPlanner, isKeyChoice } from '@clannad/core/path-planner'
import type { Gate, PlannerNode, PlannerGraph } from '@clannad/core/planner-types'
import type { NeutralSection } from '@clannad/core/types'
import { MAX_ORBS, plannerClearKey, setOrbCount } from '@clannad/core/save'
import { guide } from './guide-fixture.ts'
import { data } from './planner-snapshot.ts'
import { planner, unlocked, prerequisites, fixture } from './planner-fixture.ts'

test('seen menus retain the visit value exactly once alongside ordinary answers', () => {
  const graph = fixture([{ id: 'X', section: 0, menu: true, seen: true, edges: [] }])
  for (const choices of [
    ['A', 'B'],
    ['A', 'B', 'X'],
  ]) {
    graph.questions.X = choices
    assert.deepEqual(historyDiagram(graph).domains.get('X'), [null, 'A', 'B', 'X'])
  }
})

test('save witnesses evaluate earlier menus after observations and first awards', () => {
  const graph = fixture([
    { id: 'step', section: 0, seen: true, award: { flag: 1, orbs: 1 }, edges: [{ to: 'X' }] },
    { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }] },
    { id: 'A', section: 0, pick: ['X', 'A'], edges: [{ to: 'Y' }] },
    { id: 'Y', section: 0, menu: true, edges: [{ to: 'end' }] },
    { id: 'end', section: 0, pick: ['Y', 'end'], edges: [] },
  ])
  graph.roots.school = 'step'
  graph.questions.Y = ['end']
  const sets = historySets(graph)
  const [visit] = sets.analyze('Y', 'end', 'end', []).witness(sets.picked('A'))
  assert.equal(visit.menu.id, 'X')
  assert.ok(visit.matches(sets.equals('step', 'step')))
  assert.ok(visit.matches(sets.equals(plannerClearKey(1), 'yes')))
  assert.ok(visit.matches(sets.equals('orbs', '1')))
  assert.ok(visit.matches(sets.equals('X', null)))
  assert.ok(!visit.matches(sets.picked('A')))
})

test('forward and backward agree on every local state and singleton postcondition', () => {
  const history: Gate = { kind: 'history', key: 'X', accepts: [null, 'A'] }
  const clear: Gate = { kind: 'clear', flag: 1, matches: true }
  const event: Gate = { kind: 'progress', requirement: { kind: 'event', key: 'event' }, matches: true }
  const exact: Gate = { kind: 'progress', requirement: { kind: 'orbs', exact: 4 }, matches: true }
  const minimum: Gate = { kind: 'progress', requirement: { kind: 'orbs', minimum: 3 }, matches: false }
  const maximum: Gate = { kind: 'progress', requirement: { kind: 'orbs', maximum: 8 }, matches: true }
  const pick: PlannerNode['pick'] = ['X', 'B']
  const award = { flag: 1, orbs: 1 }
  const cases: [Partial<PlannerNode>, Gate[]][] = [
    ...[history, clear, event, exact, minimum, maximum].map((g): [Partial<PlannerNode>, Gate[]] => [
      { gates: [g] },
      [],
    ]),
    [{ pick }, []],
    [{ seen: true }, []],
    [{ award }, []],
    [{ award: { flag: 1, orbs: -1 } }, []],
    [
      { gates: [history], pick, seen: true, award },
      [{ ...history, accepts: ['B'] }, { kind: 'history', key: 'step', accepts: ['step'] }, clear, exact],
    ],
  ]
  for (const [effects, gates] of cases) {
    const edge = { to: 'end', gates }
    const node = { id: 'step', section: 0, edges: [edge], ...effects }
    const sets = historySets(
      fixture([{ id: 'X', menu: true, section: 0, edges: [] }, node, { id: 'end', section: 0, edges: [] }]),
    )
    const states: { current: History; progress: string[]; key: string; singleton: number; next?: string }[] = []
    for (const X of [null, 'A', 'B'])
      for (const step of node.seen ? [null, 'step'] : [null]) {
        for (const owned of [false, true])
          for (const n of allCounts)
            for (const done of effects.gates?.includes(event) ? [false, true] : [false]) {
              const current = { X, step }
              const progress = setOrbCount([...(owned ? ['clear:1'] : []), ...(done ? ['event'] : [])], n)
              const { enter, leave } = forward(new Set(progress), (g, s) => s.current[g.key] ?? null)
              const entered = enter(node, initialState(n, owned ? 2n : 0n, current), [], 'strict')
              const result = entered && leave(edge, entered, [], 'strict')
              const key = (h: History, count: number, flag: boolean) => JSON.stringify([h.X, h.step, count, flag, done])
              if (effects.award && !gates.length)
                assert.equal(result?.orbs, owned ? n : Math.max(0, Math.min(MAX_ORBS, n + effects.award.orbs)))
              let singleton = sets.and(sets.equals('X', X), sets.equals('orbs', String(n)))
              singleton = sets.and(singleton, sets.equals('clear:1', owned ? 'yes' : null))
              if (node.seen) singleton = sets.and(singleton, sets.equals('step', step))
              if (effects.gates?.includes(event))
                singleton = sets.and(singleton, sets.equals('event', done ? 'yes' : null))
              states.push({
                current,
                progress,
                key: key(current, n, owned),
                singleton,
                next: result && key(result.current, result.orbs, Boolean(result.clears & 2n)),
              })
            }
      }
    for (const post of states) {
      const pre = sets.backward('end', post.singleton).get('step') ?? 0
      for (const state of states)
        assert.equal(sets.matches(pre, state.progress, state.current), state.next === post.key)
    }
  }
})

test('a resume needs one run through both sides of a diamond', () => {
  const gate = (value: string): Gate => ({ kind: 'history', key: 'X', accepts: [value] })
  const graph = fixture([
    { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    ...['A', 'B'].map((id): PlannerNode => ({ id, section: 0, pick: ['X', id], edges: [{ to: 'join' }] })),
    { id: 'join', section: 0, edges: [{ to: 'start', gates: [gate('A')] }] },
    { id: 'start', section: 0, edges: [{ to: 'end', gates: [gate('B')] }] },
    { id: 'end', section: 0, edges: [] },
  ])
  const game = createPathPlanner(graph)
  assert.equal(game.plan('end', []).status, 'unavailable')
  for (const current of [{}, { X: 'A' }, { X: 'B' }, { X: null }] as History[]) {
    assert.equal(game.resume('end', [], { start: 'start', current }).status, 'unavailable')
  }
  graph.nodes[4].edges[0].gates = [gate('A')]
  assert.equal(createPathPlanner(graph).resume('end', [], { start: 'start', current: { X: 'A' } }).status, 'reachable')
})

test('reversing ranking preserves feasibility across all targets and starting states', () => {
  const nodes = new Map(data.nodes.map((node) => [node.id, node]))
  const parents = new Map<string, string[]>()
  for (const node of data.nodes)
    for (const { to } of node.edges) {
      if (!parents.has(to)) parents.set(to, [])
      parents.get(to)!.push(node.id)
    }
  const reversed = createPathPlanner(data, 'reverse')
  const maxOrbs = setOrbCount(unlocked, MAX_ORBS)
  const isFeasible = (status: string) => status === 'conditional' || status === 'reachable'
  let changed = 0
  for (const { id } of data.targets) {
    const { progress, school } = prerequisites(id)
    // At every possible starting card the same declarations must survive
    // by identity. This checks the entire guarded relation for every valuation,
    // including states that no sampled root playthrough visits.
    const order = new Map([[id, 0]])
    for (const child of order.keys())
      for (const parent of parents.get(child) ?? []) {
        if (!order.has(parent)) order.set(parent, order.size)
      }
    const after = planner.sectionOf(id) === 'after-story'
    const forward = rankChoices(nodes, order, after, 'normal', data.preferences.preferred)
    const backward = rankChoices(nodes, order, after, 'reverse', data.preferences.preferred)
    for (const node of data.nodes) {
      const a = forward.get(node.id) ?? node.edges
      const b = backward.get(node.id) ?? node.edges
      assert.equal(a.length, node.edges.length)
      assert.equal(b.length, a.length)
      for (const edge of node.edges) assert.ok(a.includes(edge) && b.includes(edge))
      if (node.menu && order.has(node.id)) a.forEach((edge, i) => assert.equal(edge, b[b.length - i - 1]))
    }
    const normal = planner.plan(id, progress, { school })
    const other = reversed.plan(id, progress, { school })
    assert.equal(other.path.length > 0, normal.path.length > 0, id)
    if (normal.path.join() !== other.path.join()) changed++
    const cut = Math.floor(normal.path.length / 2)
    const current: Record<string, string | null> = {}
    for (const at of normal.path.slice(0, cut)) {
      const node = nodes.get(at)!
      if (node.pick) current[node.pick[0]] = node.pick[1]
      if (node.seen) current[node.id] = node.id
    }
    const midway = { start: normal.path[cut], school, current }
    assert.equal(reversed.resume(id, progress, midway).status, planner.resume(id, progress, midway).status, id)
    const seenStates = new Set<string>()
    for (const state of [progress, [], unlocked, maxOrbs]) {
      const stateKey = [...state].sort().join('\0')
      if (seenStates.has(stateKey)) continue
      seenStates.add(stateKey)
      if (!after && state === progress) {
        assert.equal(isFeasible(other.status), isFeasible(normal.status), id + ' from undefined')
      } else {
        assert.equal(
          isFeasible(reversed.resume(id, state, {}).status),
          isFeasible(planner.resume(id, state, {}).status),
          id + ' from undefined',
        )
      }
      const startHistory = { school, start: normal.path[1] }
      assert.equal(
        isFeasible(reversed.resume(id, state, startHistory).status),
        isFeasible(planner.resume(id, state, startHistory).status),
        id + ' from ' + startHistory.start,
      )
    }
  }
  assert.ok(changed > 0)
})

test('unresolved predicates remain conditional and a relaxed blocker never produces a path', () => {
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'end', unresolved: true }] },
    { id: 'end', section: 0, edges: [] },
  ])
  const conditional = createPathPlanner(graph).plan('end', [])
  assert.equal(conditional.status, 'conditional')
  assert.equal(conditional.conditions[0].branch, 'end')
  graph.nodes[0].gates = [{ kind: 'clear', flag: 1, matches: true }]
  const blocked = createPathPlanner(graph).plan('end', [])
  assert.equal(blocked.status, 'blocked')
  assert.deepEqual(blocked.path, [])
})

test('additional menu guards distinguish occurrences and live choice negation uses the question domain', () => {
  function occurrence(taken: boolean) {
    const input = loadGuide((file) => {
      const raw = readGuideJson(file)
      if (file === 'menus.json') {
        const table = raw as typeof guide.menuTable
        const pair = table.bindings.filter((b) => b.scriptMenuId === '1417:75' && b.role === 'live-choice')
        for (const [i, b] of pair.entries()) {
          b.scope = pair[0].scope
          b.additionalScope = [{ scene: 'seen0417.ss', line: 1, taken: i === 0 || taken }]
        }
      }
      return raw
    })
    const { graph } = generateGraph(input)
    return ['apr17_0440', 'apr17_0530'].map((id) => graph.nodes.find((n) => n.id === id)!.pick![0])
  }
  assert.deepEqual(occurrence(true), ['apr17_0420', 'apr17_0420'])
  assert.deepEqual(occurrence(false), ['apr17_0420', 'apr17_0510'])
  const original = generateGraph(guide).graph
  assert.ok(!data.nodes.find((n) => n.id === 'apr24_0400')!.seen)
  const skipped = (graph: PlannerGraph) =>
    graph.nodes.find((n) => n.id === 'gunfight_0430')!.edges.find((e) => e.to === 'gunfight_0460')!.gates
  assert.deepEqual(original.nodes.find((n) => n.id === 'gunfight_0440')!.gates, [
    { kind: 'history', key: 'apr24_0380', accepts: ['apr24_0400'], school: undefined },
  ])
  assert.deepEqual(skipped(original), [{ kind: 'history', key: 'apr24_0380', accepts: [null], school: undefined }])

  // Negating one answer also accepts the other answer, unlike an absent-only branch.
  const input = loadGuide((file) => {
    const raw = readGuideJson(file)
    if (file === 'sections/gunfight.json') {
      const { nodes } = raw as NeutralSection
      nodes.find((n) => n.id === 'gunfight_0430')!.conditionRef!.nodeId = 'apr24_0400'
      delete nodes.find((n) => n.id === 'gunfight_0460')!.skippedOnly
    }
    return raw
  })
  assert.deepEqual(skipped(generateGraph(input).graph), [
    { kind: 'history', key: 'apr24_0380', accepts: ['apr24_0390', null], school: undefined },
  ])
})

test('a dropped Library guard contradicts the two-option Steam occurrence', () => {
  const menu = 'apr18_0290'
  const occurrence = guide.menuTable.bindings.find((b) => b.scriptMenuId === '0418:389')!
  const combo = planner.plan('tomoyo_0520', [plannerClearKey(15)])
  const prefix = combo.path.slice(0, combo.choices.find((step) => step.menu === menu)!.visit)
  const current = Object.fromEntries(
    prefix.flatMap((id) => {
      const pick = data.nodes.find((n) => n.id === id)!.pick
      return pick ? [pick] : []
    }),
  )
  function check(graph: PlannerGraph) {
    const { guards, matches } = historySets(graph)
    const visible = graph.nodes.find((n) => n.id === menu)!.edges.filter((e) => matches(guards(e.gates), [], current))
    assert.deepEqual([...new Set(visible.map((e) => e.to))].sort(), occurrence.choiceNodes)
  }
  check(data)
  const changed = structuredClone(data)
  delete changed.nodes.find((n) => n.id === menu)!.edges.find((e) => e.to === 'apr18_0300')!.gates
  assert.throws(() => check(changed))
})

test('a repeat award cannot justify crossing an orb threshold at a fork', () => {
  const graph = fixture([
    { section: 0, id: 'X', menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    { section: 0, id: 'A', pick: ['X', 'A'], edges: [{ to: 'end' }] },
    { section: 0, id: 'B', pick: ['X', 'B'], edges: [{ to: 'step' }] },
    { section: 0, id: 'step', award: { flag: 1, orbs: 1 }, edges: [{ to: 'other' }] },
    {
      section: 0,
      id: 'other',
      edges: [],
      gates: [{ kind: 'progress', matches: true, requirement: { kind: 'orbs', minimum: 11 } }],
    },
    { section: 0, id: 'end', edges: [] },
  ])
  graph.targets.push({ id: 'other', kind: 'good' })
  const sets = historySets(graph)
  const wins = sets.analyze('X', 'B', 'other', []).success
  assert.ok(sets.matches(wins, setOrbCount([], 10)))
  assert.ok(!sets.matches(wins, setOrbCount([plannerClearKey(1)], 10)))
  const forks = verifyForks(graph, [
    {
      menu: 'X',
      section: 'school',
      scope: 'in-route',
      arms: [
        { choice: 'A', targets: ['end'], paths: {} },
        { choice: 'B', targets: ['other'], paths: {} },
      ],
    },
  ])
  assert.deepEqual(forks.A.end, [])
})

function checkAwards(graph: PlannerGraph) {
  const parents = (id: string) => graph.nodes.filter((n) => n.edges.some((e) => e.to === id))
  for (const card of graph.nodes) {
    if (!card.award) continue
    const { flag, orbs } = card.award
    if (!orbs) {
      // Ending clears are idempotent writes, never first-only entrances.
      assert.ok(!card.gates?.some((g) => g.kind === 'clear' && g.flag === flag), card.id)
      continue
    }
    assert.ok(
      card.gates?.some((g) => g.kind === 'clear' && g.flag === flag && !g.matches),
      card.id,
    )
    for (const parent of parents(card.id)) {
      const bypass = parent.edges.find(
        (e) => e.to !== card.id && e.gates?.some((g) => g.kind === 'clear' && g.flag === flag && g.matches),
      )
      if (bypass) {
        assert.deepEqual(bypass.gates, [{ kind: 'clear', flag, matches: true }], card.id)
        assert.ok(
          card.edges.some((e) => e.to === bypass.to),
          card.id,
        )
        continue
      }
      const forks = parents(parent.id)
      assert.ok(forks.length, card.id)
      for (const fork of forks) {
        assert.ok(
          fork.edges.some(
            (e) => e.to === parent.id && e.gates?.some((g) => g.kind === 'clear' && g.flag === flag && !g.matches),
          ),
          card.id,
        )
        assert.ok(
          fork.edges.some(
            (e) =>
              e.to !== parent.id &&
              e.gates?.length === 1 &&
              e.gates[0].kind === 'clear' &&
              e.gates[0].flag === flag &&
              e.gates[0].matches,
          ),
          card.id,
        )
      }
    }
  }
}

test('every persistent award has an owned continuation independent of other flags', () => {
  checkAwards(data)
  for (const misae of [false, true])
    for (const owned of [false, true])
      for (const tomoyo of [false, true]) {
        const progress = [misae && 13, owned && 31, tomoyo && 3].flatMap((f) => (f ? [plannerClearKey(f)] : []))
        const plan = planner.plan('tomoyo_0950', progress, { start: 'tomoyo_0880' })
        assert.equal(plan.path.at(-1), 'tomoyo_0950')
        assert.equal(plan.path.includes('tomoyo_0930'), misae && !owned)
        assert.equal(plan.path.includes('tomoyo_0940'), !tomoyo)
      }
})

test('Kyou recovery respects earlier answers even when an intervening menu was not recorded', () => {
  const start = 'apr16_0410',
    target = 'fujibayashi_0680'
  const current = { apr15_0020: 'apr15_0040' }
  const gate = { kind: 'history' as const, key: 'apr16_0080', accepts: ['apr16_0090'] }
  assert.ok(planner.canSkipHistory(gate, start, [], { current }))
  assert.ok(!planner.canSkipHistory(gate, start, [], { current: { apr15_0020: 'apr15_0030' } }))
  assert.ok(!planner.canRecordHistory(gate, 'apr16_0090', start, [], { current }))
  for (const answers of [
    current,
    { ...current, apr16_0080: null },
    { ...current, apr15_0140: 'apr15_0150', apr16_0080: 'apr16_0090' },
  ]) {
    const history = { start, current: answers }
    const plan = planner.plan(target, [], history)
    assert.equal(plan.status, 'unavailable')
    assert.deepEqual(plan.choices, [])
    assert.deepEqual(planner.rewind(target, [], history)?.accepts, ['apr15_0030'])
  }
})

test('public menus across days reject mutually exclusive earlier answers', () => {
  const menus = data.nodes.filter(
    (n) =>
      n.menu &&
      data.sections[n.section].startsWith('public/') &&
      n.section > data.nodes.find((x) => x.id === 'apr16_0080')!.section,
  )
  const game = createPathPlanner({ ...data, targets: menus.map((n) => ({ id: n.id, kind: 'event' })) })
  const current = { apr15_0020: 'apr15_0040', apr16_0080: 'apr16_0090' }
  assert.ok(new Set(menus.map((n) => n.section)).size >= 9)
  for (const { id } of menus) {
    assert.equal(game.resume(id, [], { start: id, current }).status, 'unavailable', id)
  }
})

test('late targets prefer the stable bread choice and only consequential decisions', () => {
  for (const id of ['after_story_1860', 'after_story_1760']) {
    for (const n of [8, 9, 10]) {
      const plan = planner.plan(id, setOrbCount(unlocked, n))
      assert.ok(plan.path.includes('after_story_0440'))
      assert.deepEqual(
        plan.choices.filter(isKeyChoice).map((c) => c.choice),
        ['after_story_0810', 'after_story_0840'],
      )
    }
    const full = setOrbCount(unlocked, 13)
    const blocked = planner.plan(id, full)
    assert.equal(blocked.status, 'blocked')
    assert.deepEqual(blocked.path, [])
    assert.deepEqual(blocked.missing, [{ kind: 'clear', flag: 43, matches: true }])
    assert.equal(planner.plan(id, [...full, 'clear:43']).status, 'reachable')
  }
})

test('negated flag guards preserve both VM destinations', () => {
  for (const [id, flag, yes, no] of [
    ['tomoyo_0900', 13, 'tomoyo_0910', 'tomoyo_0920'],
    ['tomoyo_0921', 31, 'tomoyo_0923', 'tomoyo_0922'],
    ['tomoyo_0931', 3, 'tomoyo_0933', 'tomoyo_0932'],
    ['after_story_1770', 32, 'after_story_1780', 'after_story_1790'],
  ] as const) {
    const edges = data.nodes.find((n) => n.id === id)!.edges
    for (const to of [yes, no])
      assert.deepEqual(edges.find((e) => e.to === to)?.gates, [{ kind: 'clear', flag, matches: to === yes }])
  }
})

// Mutate the actual implementation in memory. No production switches for
// intentionally unsound caching policies are shipped to the browser.

test('projected reachability answers repeated possible() and reachable() queries with one unstopped backward() pass', () => {
  const graph = fixture([
    { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    { id: 'A', section: 0, pick: ['X', 'A'], edges: [{ to: 'Y' }] },
    { id: 'B', section: 0, pick: ['X', 'B'], edges: [{ to: 'Z' }] },
    { id: 'Y', section: 0, menu: true, edges: [{ to: 'C' }, { to: 'D' }] },
    { id: 'C', section: 0, pick: ['Y', 'C'], edges: [{ to: 'Z' }] },
    { id: 'D', section: 0, pick: ['Y', 'D'], edges: [{ to: 'Z' }] },
    { id: 'Z', section: 0, menu: true, edges: [{ to: 'end' }] },
    { id: 'end', section: 0, pick: ['Z', 'end'], edges: [] },
  ])
  graph.questions.Y = ['C', 'D']
  graph.questions.Z = ['end']
  const sets = historySets(graph)
  const proj = sets.project('Z', ['X', 'Y'])
  const first = sets.analyze('Z', 'end', 'end', [])
  const stoppedAfterFirst = sets.stats.backward - sets.stats.unstopped
  const second = sets.analyze('Z', 'end', 'end', ['clear:1'])
  assert.equal(sets.stats.backward - sets.stats.unstopped, stoppedAfterFirst)
  assert.equal(first.success, second.success)

  const queries = [
    sets.and(sets.equals('X', 'A'), sets.equals('Y', 'C')),
    sets.and(sets.equals('X', 'A'), sets.equals('Y', 'D')),
    sets.and(sets.equals('X', 'A'), sets.equals('Y', null)),
    sets.and(sets.equals('X', 'B'), sets.equals('Y', null)),
    sets.and(sets.equals('X', 'B'), sets.equals('Y', 'C')),
  ]
  const expected = [true, true, false, true, false]
  const beforeUnstopped = sets.stats.unstopped
  for (const [i, q] of queries.entries()) {
    assert.equal(proj.reachable(q), expected[i])
    assert.equal(first.possible(q), expected[i])
    assert.equal(second.possible(q), expected[i])
  }
  assert.equal(sets.stats.unstopped - beforeUnstopped, 1)

  // Guardrail fallback (key-count and MDD-node limits) matches projected results.
  const keyFallback = sets.project('Z', ['X', 'Y'], { maxKeys: 1 })
  const nodeFallback = sets.project('Z', ['X', 'Y'], { maxNodes: 0 })
  for (const [i, q] of queries.entries()) {
    assert.equal(keyFallback.reachable(q), expected[i])
    assert.equal(nodeFallback.reachable(q), expected[i])
    assert.equal(keyFallback.possible(q, []), expected[i])
    assert.equal(nodeFallback.possible(q, []), expected[i])
  }
})

test('After Story projection preserves school-history transfer and persistent-state reset semantics', () => {
  const graph: PlannerGraph = {
    sections: ['school', 'after-story'],
    roots: { school: 'S1', after: 'AS1' },
    nodes: [
      { id: 'S1', section: 0, menu: true, edges: [{ to: 'SA' }, { to: 'SB' }] },
      { id: 'SA', section: 0, pick: ['S1', 'SA'], edges: [{ to: 'S2' }] },
      { id: 'SB', section: 0, pick: ['S1', 'SB'], edges: [{ to: 'clear' }] },
      { id: 'S2', section: 0, menu: true, edges: [{ to: 'SC' }, { to: 'SD' }] },
      { id: 'SC', section: 0, pick: ['S2', 'SC'], edges: [{ to: 'clear' }] },
      { id: 'SD', section: 0, pick: ['S2', 'SD'], edges: [{ to: 'dead' }] },
      { id: 'clear', section: 0, award: { flag: 1, orbs: 0 }, edges: [] },
      { id: 'dead', section: 0, edges: [] },
      {
        id: 'AS1',
        section: 1,
        gates: [{ kind: 'clear', flag: 1, matches: true }],
        menu: true,
        edges: [
          { to: 'ASA', gates: [{ kind: 'history', key: 'S1', accepts: ['SA'], school: true }] },
          { to: 'ASB', gates: [{ kind: 'history', key: 'S1', accepts: ['SB'], school: true }] },
        ],
      },
      { id: 'ASA', section: 1, pick: ['AS1', 'ASA'], edges: [{ to: 'AS2' }] },
      { id: 'ASB', section: 1, pick: ['AS1', 'ASB'], edges: [{ to: 'AS2' }] },
      { id: 'AS2', section: 1, edges: [] },
    ],
    targets: [{ id: 'AS2', kind: 'ending' }],
    questions: { S1: ['SA', 'SB'], S2: ['SC', 'SD'], AS1: ['ASA', 'ASB'] },
    clears: { 1: 'clear' },
    schoolClear: 1,
    replayClear: 1,
    spend: { flag: 1, enables: [] },
  }
  const sets = historySets(graph)
  const proj = sets.project('AS2', ['S1', 'S2', 'AS1'])
  const cases = [
    sets.and(sets.equals('AS1', 'ASA'), sets.equals('S2', 'SC')),
    sets.and(sets.equals('AS1', 'ASA'), sets.equals('S2', 'SD')),
    sets.and(sets.equals('AS1', 'ASB'), sets.equals('S2', null)),
    sets.and(sets.equals('AS1', 'ASB'), sets.equals('S2', 'SC')),
    sets.and(sets.equals('S1', 'SA'), sets.equals('AS1', 'ASB')),
  ]
  const u0 = sets.stats.unstopped
  const projected = cases.map((q) => proj.reachable(q))
  // 1 unstopped backward for AS2 + 1 unstopped backward for schoolClear ('clear').
  assert.equal(sets.stats.unstopped - u0, 2)
  assert.deepEqual(projected, [true, false, true, false, false])
  for (const [i, q] of cases.entries()) {
    assert.equal(projected[i], sets.reachable('AS2', q))
  }
})

test('repeated backward calls preserve ancestor orders across undefined and explicit stops', () => {
  const graph = fixture([
    { id: 'root', section: 0, edges: [{ to: 'X' }] },
    { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    { id: 'A', section: 0, pick: ['X', 'A'], edges: [{ to: 'Y' }] },
    { id: 'B', section: 0, pick: ['X', 'B'], edges: [{ to: 'end' }] },
    { id: 'Y', section: 0, menu: true, edges: [{ to: 'C' }, { to: 'D' }] },
    { id: 'C', section: 0, pick: ['Y', 'C'], edges: [{ to: 'end' }] },
    { id: 'D', section: 0, pick: ['Y', 'D'], edges: [{ to: 'Y' }] },
    { id: 'end', section: 0, edges: [] },
  ])
  graph.questions.Y = ['C', 'D']
  const d = historyDiagram(graph)

  // Mix unstopped (stop === undefined) and stopped calls repeatedly on the same end node.
  const condA = d.and(d.equals('X', 'A'), d.equals('Y', 'C'))
  const condB = d.and(d.equals('X', 'B'), d.equals('Y', null))
  for (let i = 0; i < 3; i++) {
    const unstoppedA = d.backward('end', condA, undefined, true)
    assert.ok(d.matches(unstoppedA.get('root') ?? 0, []))
    assert.ok(d.matches(unstoppedA.get('Y') ?? 0, [], { X: 'A' }))

    const stoppedAtY = d.backward('end', condA, 'Y', true)
    assert.equal(stoppedAtY.has('root'), false)
    assert.equal(stoppedAtY.has('X'), false)
    assert.ok(d.matches(stoppedAtY.get('Y') ?? 0, [], { X: 'A' }))
    assert.ok(!d.matches(stoppedAtY.get('Y') ?? 0, [], { X: 'B' }))

    const unstoppedB = d.backward('end', condB, undefined, true)
    assert.ok(d.matches(unstoppedB.get('root') ?? 0, []))
    assert.equal(unstoppedB.get('A') ?? 0, 0)

    const stoppedAtX = d.backward('end', condB, 'X', true)
    assert.equal(stoppedAtX.has('root'), false)
    assert.ok(d.matches(stoppedAtX.get('X') ?? 0, []))
  }
})

test('dynamic @ transfer keys work across branch, equals, before, invert, and schoolTransfers', () => {
  const graph: PlannerGraph = {
    sections: ['school', 'after-story'],
    roots: { school: 'S1', after: 'AS1' },
    nodes: [
      { id: 'S1', section: 0, menu: true, edges: [{ to: 'SA' }, { to: 'SB' }] },
      { id: 'SA', section: 0, pick: ['S1', 'SA'], edges: [{ to: 'S2' }] },
      { id: 'SB', section: 0, pick: ['S1', 'SB'], edges: [{ to: 'clear' }] },
      { id: 'S2', section: 0, menu: true, edges: [{ to: 'SC' }, { to: 'SD' }] },
      { id: 'SC', section: 0, pick: ['S2', 'SC'], edges: [{ to: 'clear' }] },
      { id: 'SD', section: 0, pick: ['S2', 'SD'], edges: [{ to: 'clear' }] },
      { id: 'clear', section: 0, award: { flag: 1, orbs: 0 }, edges: [] },
      {
        id: 'AS1',
        section: 1,
        edges: [
          {
            to: 'AS2',
            gates: [
              { kind: 'history', key: 'S1', accepts: ['SA'], school: true },
              { kind: 'history', key: 'S2', accepts: ['SC'], school: true },
            ],
          },
        ],
      },
      { id: 'AS2', section: 1, edges: [] },
    ],
    targets: [{ id: 'AS2', kind: 'ending' }],
    questions: { S1: ['SA', 'SB'], S2: ['SC', 'SD'] },
    clears: { 1: 'clear' },
    schoolClear: 1,
    replayClear: 1,
    spend: { flag: 1, enables: [] },
  }

  // Direct @ shadow key operations after setup (mirrors schoolTransfers dynamic domains.set).
  const d = historyDiagram(graph)
  assert.equal(d.domains.has('@S1'), false)
  const s1Values = d.domains.get('S1')!
  d.domains.set('@S1', s1Values)
  const mirror = d.branch(
    'S1',
    s1Values.map((v) => d.equals('@S1', v)),
  )
  const afterPickA = d.before(mirror, 'S1', 'SA')
  assert.equal(afterPickA, d.equals('@S1', 'SA'))
  assert.equal(d.invert(d.invert(afterPickA)), afterPickA)
  assert.ok(d.contains(afterPickA, (k) => (k === '@S1' ? 'SA' : null)))
  assert.ok(!d.contains(afterPickA, (k) => (k === '@S1' ? 'SB' : null)))

  // End-to-end schoolTransfers preserves correlated (S1, S2) runs.
  const { keys, runs } = historySets(graph).schoolTransfers()
  assert.deepEqual(keys.sort(), ['S1', 'S2'])
  const pairs = runs.flatMap((run) => {
    const s1 = run.find((g) => g.key === 'S1')!.accepts
    const s2 = run.find((g) => g.key === 'S2')!.accepts
    return s1.flatMap((a) => s2.map((b) => `${a}:${b}`))
  })
  assert.deepEqual(pairs.sort(), ['SA:SC', 'SA:SD', 'SB:null'])
})

test('inverting a chain preserves both branches when scratch grows', () => {
  // Each binary variable needs two slots, so the 513th frame exceeds 1024.
  const nodes: PlannerNode[] = Array.from({ length: 513 }, (_, i) => ({
    id: `v${i}`,
    section: 0,
    seen: true,
    edges: [],
  }))
  const d = historyDiagram(fixture(nodes))
  let allSeen = 1
  let anyUnseen = 0
  for (const { id } of nodes) {
    allSeen = d.branch(id, [0, allSeen])
    anyUnseen = d.branch(id, [1, anyUnseen])
  }
  assert.equal(d.invert(allSeen), anyUnseen)
})

test('before() orb-count substitutions skip null value lookup and clamp shifts', () => {
  const graph = fixture([
    { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }] },
    { id: 'A', section: 0, pick: ['X', 'A'], edges: [{ to: 'end' }] },
    { id: 'end', section: 0, edges: [] },
  ])
  const d = historyDiagram(graph)
  const inc = allCounts.map((n) => Math.min(MAX_ORBS, n + 1))
  const dec = allCounts.map((n) => Math.max(0, n - 2))
  const atMax = d.and(d.equals('X', 'A'), d.equals('orbs', String(MAX_ORBS)))
  const atZero = d.and(d.equals('X', 'A'), d.equals('orbs', '0'))

  // Positive shift clamps at MAX_ORBS: both MAX_ORBS - 1 and MAX_ORBS map to MAX_ORBS.
  const preInc1 = d.before(atMax, 'orbs', null, inc)
  const preInc2 = d.before(atMax, 'orbs', null, [...inc])
  assert.equal(preInc1, preInc2)
  for (const n of allCounts) {
    assert.equal(d.matches(preInc1, setOrbCount([], n), { X: 'A' }), n >= MAX_ORBS - 1, `inc at orbs=${n}`)
    assert.equal(d.matches(preInc1, setOrbCount([], n), { X: 'B' }), false)
  }

  // Negative shift clamps at 0: 0, 1, and 2 all map to 0.
  const preDec = d.before(atZero, 'orbs', null, dec)
  for (const n of allCounts) {
    assert.equal(d.matches(preDec, setOrbCount([], n), { X: 'A' }), n <= 2, `dec at orbs=${n}`)
  }

  // Terminal inputs short-circuit cleanly.
  assert.equal(d.before(0, 'orbs', null, inc), 0)
  assert.equal(d.before(1, 'orbs', null, inc), 1)
})
