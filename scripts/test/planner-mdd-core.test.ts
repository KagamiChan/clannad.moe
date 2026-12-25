import { historyDiagram } from '../planner/history-diagram.ts'
import { allCounts, initialState, forward, type History } from '@clannad/core/planner-transition'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { historySets } from '../planner/generate-planner.ts'
import type { Gate, PlannerNode, PlannerGraph } from '@clannad/core/planner-types'
import { MAX_ORBS, plannerClearKey, setOrbCount } from '@clannad/core/save'

function fixture(nodes: PlannerNode[]): PlannerGraph {
  return {
    schoolClear: 1,
    replayClear: 43,
    spend: { flag: 32, enables: [33, 10] },
    nodes,
    questions: { X: ['A', 'B'] },
    clears: { 1: 'step' },
    sections: ['school', 'after-story'],
    roots: { school: 'X', after: 'after' },
    targets: [{ id: 'end', kind: 'ending' }],
  }
}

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
