import { historyDiagram } from '../planner/history-diagram.ts'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { createPathPlanner } from '@clannad/core/path-planner'
import type { PlannerGraph, PlannerNode } from '@clannad/core/planner-types'

type PlannerTestOptions = Parameters<typeof createPathPlanner>[2]
const uncached = (graph: PlannerGraph) =>
  createPathPlanner(graph, 'normal', { disablePruning: true, disableMemo: true, disableWitnessCache: true })
const accepts = (key: string, ...values: string[]) => ({ kind: 'history' as const, key, accepts: values })
const decoy: PlannerNode = {
  id: 'locked',
  section: 0,
  gates: [{ kind: 'clear', flag: 1, matches: true }],
  edges: [{ to: 'end' }],
}
const endNode: PlannerNode = { id: 'end', section: 0, edges: [] }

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

function counterexample(nodes: PlannerNode[], options: PlannerTestOptions) {
  const graph = fixture([...nodes, decoy, endNode])
  const oracle = uncached(graph).plan('end', [])
  assert.equal(oracle.status, 'reachable')
  assert.deepEqual(createPathPlanner(graph).plan('end', []), oracle)
  assert.notEqual(createPathPlanner(graph, 'normal', options).plan('end', []).status, oracle.status)
}

test('fault injection: stack-relative failure cannot close another entry into a cycle', () => {
  counterexample(
    [
      { id: 'X', section: 0, edges: [{ to: 'A' }, { to: 'B' }] },
      { id: 'A', section: 0, pick: ['X', 'A'], edges: [{ to: 'H' }] },
      { id: 'B', section: 0, pick: ['X', 'B'], edges: [{ to: 'J' }] },
      { id: 'H', section: 0, edges: [{ to: 'J' }, { to: 'end', gates: [accepts('X', 'B')] }, { to: 'locked' }] },
      { id: 'J', section: 0, edges: [{ to: 'H' }] },
    ],
    { faultIgnoreStackLow: true },
  )
})

test('fault injection: a fresh option advances a loop that a repeat cannot', () => {
  // Reproduce the old observation-only stack identity. With full answer
  // tracking, writing Y also advances the first entry through P.
  counterexample(
    [
      { id: 'X', section: 0, edges: [{ to: 'prior' }, { to: 'H' }] },
      { id: 'prior', section: 0, pick: ['P', 'P'], edges: [{ to: 'H' }] },
      {
        id: 'H',
        section: 0,
        menu: true,
        edges: [
          { to: 'P' },
          { to: 'end', gates: [accepts('Y', 'win')] },
          { to: 'locked' },
          { to: 'dead', gates: [accepts('P', 'P')] },
        ],
      },
      { id: 'dead', section: 0, edges: [] },
      { id: 'P', section: 0, seen: true, pick: ['Y', 'win'], edges: [{ to: 'H' }] },
    ],
    { faultObservationOnlyRetry: true },
  )
})

test('fault injection: failed sibling guards must contribute their reads', () => {
  counterexample(
    [
      { id: 'X', section: 0, edges: [{ to: 'A' }, { to: 'B' }] },
      { id: 'A', section: 0, pick: ['X', 'A'], edges: [{ to: 'H' }] },
      { id: 'B', section: 0, pick: ['X', 'B'], edges: [{ to: 'H' }] },
      { id: 'H', section: 0, edges: [{ to: 'end', gates: [accepts('X', 'B')] }, { to: 'locked' }] },
    ],
    { faultDropGuardReads: true },
  )
})

test('fault injection: exhaustion of a bypass probe proves neither outcome', () => {
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'menu' }, { to: 'end' }] },
    { id: 'menu', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    { id: 'A', section: 0, pick: ['menu', 'A'], edges: [{ to: 'end' }] },
    { id: 'B', section: 0, pick: ['menu', 'B'], edges: [] },
    endNode,
  ])
  const probe = (options?: PlannerTestOptions) =>
    createPathPlanner(graph, 'normal', options).plan('end', []).choices[0].conditional
  assert.equal(uncached(graph).plan('end', []).choices[0].conditional, true)
  const expected = probe({ bypassProbeLimit: 1, disableMemo: true })
  assert.equal(expected, 'unknown')
  assert.equal(probe({ bypassProbeLimit: 1 }), expected)
  for (const limitedConditional of [true, false]) {
    assert.notEqual(probe({ bypassProbeLimit: 1, limitedConditional }), expected)
  }
})

test('a retry can establish an observation before its final answer', () => {
  const trace = ['X', 'H', 'P', 'N', 'H', 'Q', 'end']
  for (const visit of [true, false]) {
    const graph = fixture([
      { id: 'X', section: 0, edges: [{ to: 'H' }] },
      { id: 'H', section: 0, menu: true, edges: [{ to: 'P' }, { to: 'Q' }] },
      { id: 'P', section: 0, pick: ['H', 'P'], edges: [{ to: visit ? 'N' : 'H' }] },
      { id: 'N', section: 0, seen: true, edges: [{ to: 'H' }] },
      { id: 'Q', section: 0, pick: ['H', 'Q'], edges: [{ to: 'end', gates: [accepts('N', 'N')] }] },
      endNode,
    ])
    graph.questions = { H: ['P', 'Q'] }
    // Enumerate the finite state space directly, independent of forward() and the solver.
    const pending = [{ path: ['X'], answer: '', observed: false }]
    const seen = new Set<string>()
    let witness
    for (const { path, answer, observed } of pending) {
      const node = graph.nodes.find((n) => n.id === path.at(-1))!
      const state = JSON.stringify([node.id, answer, observed])
      if (seen.has(state)) continue
      seen.add(state)
      if (node === endNode) witness = path
      for (const edge of node.edges) {
        if (edge.to === 'end' && !observed) continue
        pending.push({ path: [...path, edge.to], answer: node.pick?.[1] ?? answer, observed: observed || !!node.seen })
      }
    }
    assert.deepEqual(witness, visit ? trace : undefined)
    const diagram = historyDiagram(graph)
    assert.equal(diagram.matches(diagram.backward('end', 1).get('X') ?? 0, []), visit)
    for (const make of [createPathPlanner, uncached]) {
      const result = make(graph).plan('end', [])
      assert.equal(result.status, visit ? 'reachable' : 'unavailable')
      assert.deepEqual(result.path, witness ?? [])
    }
  }
})

test('a retry can change an ordinary answer without any seen observation', () => {
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'H' }] },
    { id: 'H', section: 0, menu: true, edges: [{ to: 'P' }, { to: 'Q', gates: [accepts('H', 'P')] }] },
    { id: 'P', section: 0, pick: ['H', 'P'], edges: [{ to: 'H' }] },
    { id: 'Q', section: 0, pick: ['H', 'Q'], edges: [{ to: 'end' }] },
    endNode,
  ])
  graph.questions = { H: ['P', 'Q'] }
  const diagram = historyDiagram(graph)
  assert.ok(diagram.matches(diagram.backward('end', 1).get('X')!, []))
  for (const make of [createPathPlanner, uncached]) {
    assert.deepEqual(make(graph).plan('end', []).path, ['X', 'H', 'P', 'H', 'Q', 'end'])
  }
})

test('mid-game resume keeps join caches bounded, canonicalizes join keys, and rejects invalid deferred paths', () => {
  // Prefix forces (M1=A => M2=C) and (M1=B => M2=D) before resume node R.
  // Suffix branch 1 requires incompatible (M1=A, M2=D) in fewer gates (must be rejected at targetId).
  // Suffix branches 2 & 3 require equivalent (M1=B, M2=D) accumulated in opposite gate orders.
  const graph = fixture([
    { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    { id: 'A', section: 0, pick: ['M1', 'A'], edges: [{ to: 'C' }] },
    { id: 'B', section: 0, pick: ['M1', 'B'], edges: [{ to: 'D' }] },
    { id: 'C', section: 0, pick: ['M2', 'C'], edges: [{ to: 'R' }] },
    { id: 'D', section: 0, pick: ['M2', 'D'], edges: [{ to: 'R' }] },
    {
      id: 'R',
      section: 0,
      menu: true,
      edges: [{ to: 'bad1' }, { to: 'ok1' }, { to: 'ok2' }],
    },
    { id: 'bad1', section: 0, gates: [accepts('M1', 'A')], edges: [{ to: 'bad2', gates: [accepts('M2', 'D')] }] },
    { id: 'bad2', section: 0, edges: [{ to: 'end' }] },
    {
      id: 'ok1',
      section: 0,
      gates: [accepts('M1', 'B')],
      edges: [{ to: 'ok1b', gates: [accepts('M2', 'D')] }],
    },
    { id: 'ok1b', section: 0, edges: [{ to: 'end', gates: [accepts('M1', 'B')] }] },
    {
      id: 'ok2',
      section: 0,
      gates: [accepts('M2', 'D')],
      edges: [{ to: 'ok2b', gates: [accepts('M1', 'B')] }],
    },
    { id: 'ok2b', section: 0, edges: [{ to: 'end' }] },
    endNode,
  ])
  graph.questions = { M1: ['A', 'B'], M2: ['C', 'D'] }

  const actual = createPathPlanner(graph).plan('end', [], { start: 'R' })
  const expected = uncached(graph).plan('end', [], { start: 'R' })
  assert.deepEqual(actual, expected)
  assert.equal(actual.status, 'blocked')
  assert.deepEqual(
    actual.missing.map((g) => (g.kind === 'history' ? [g.key, g.accepts] : g)),
    [
      ['M1', ['B']],
      ['M2', ['D']],
    ],
  )

  // Negative control: when only the incompatible (M1=A, M2=D) suffix branch exists,
  // deferred intermediate checks must still reject the path at targetId.
  const impossible = fixture(
    graph.nodes
      .filter((n) => !n.id.startsWith('ok'))
      .map((n) => ({ ...n, edges: n.edges.filter((e) => !e.to.startsWith('ok')) })),
  )
  impossible.questions = graph.questions
  assert.equal(createPathPlanner(impossible).plan('end', [], { start: 'R' }).status, 'unavailable')
  assert.equal(uncached(impossible).plan('end', [], { start: 'R' }).status, 'unavailable')

  // Verify bounded analysis.caches growth and canonical joins cache reuse.
  let syntheticMaxCaches = 0
  const syntheticInstrumented = createPathPlanner(graph, 'normal', {
    onResolveStep(size) {
      syntheticMaxCaches = Math.max(syntheticMaxCaches, size)
    },
  })
  syntheticInstrumented.plan('end', [], { start: 'R' })
  assert.ok(syntheticMaxCaches <= 1, `expected bounded analysis.caches, got ${syntheticMaxCaches}`)

  // Verify canonical joins key reuse when equivalent evidence is accumulated in different orders.
  let joinMisses = 0
  let joinsSize: number | undefined
  const joinsInstrumented = createPathPlanner(graph, 'normal', {
    onJoinMiss() {
      joinMisses++
    },
    onJoinsSize(size) {
      joinsSize = size
    },
  })
  joinsInstrumented.plan('end', [], { start: 'R' })
  assert.equal(joinMisses, joinsSize)
  assert.ok((joinsSize ?? 99) <= 3, `expected canonical joins reuse, got ${joinsSize}`)
})

test('replay cache isolates non-root start candidates with different initial persistent state', () => {
  const eventGate = (key: string) => ({
    kind: 'progress' as const,
    requirement: { kind: 'event' as const, key },
    matches: true,
  })
  const graph = fixture([
    { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    { id: 'A', section: 0, pick: ['M1', 'A'], edges: [{ to: 'C' }] },
    { id: 'B', section: 0, pick: ['M1', 'B'], award: { flag: 1, orbs: 0 }, edges: [{ to: 'D' }] },
    { id: 'C', section: 0, pick: ['M2', 'C'], edges: [{ to: 'R' }] },
    { id: 'D', section: 0, pick: ['M2', 'D'], edges: [{ to: 'R' }] },
    {
      id: 'R',
      section: 0,
      menu: true,
      gates: [{ kind: 'progress', requirement: { kind: 'orbs', exact: 0 }, matches: true }],
      award: { flag: 1, orbs: 0 },
      edges: [{ to: 'P1' }, { to: 'P2' }],
    },
    { id: 'P1', section: 0, gates: [eventGate('evt1'), eventGate('evt2')], edges: [{ to: 'M' }] },
    { id: 'P2', section: 0, gates: [eventGate('evt1')], edges: [{ to: 'M' }] },
    {
      id: 'M',
      section: 0,
      edges: [
        { to: 'end', gates: [accepts('M1', 'B')] },
        { to: 'bad', gates: [accepts('M1', 'A')] },
      ],
    },
    { id: 'bad', section: 0, edges: [{ to: 'end', gates: [accepts('M2', 'D')] }] },
    endNode,
  ])
  graph.questions = { M1: ['A', 'B'], M2: ['C', 'D'] }

  const expected = uncached(graph).plan('end', [], { start: 'R' })
  const actual = createPathPlanner(graph, 'normal', { replayCacheHits: true }).plan('end', [], { start: 'R' })
  assert.equal(expected.status, 'blocked')
  assert.deepEqual(expected.missing, [eventGate('evt1'), accepts('M1', 'B')])
  assert.deepEqual(actual, expected)
})
