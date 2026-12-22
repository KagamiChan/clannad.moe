import assert from 'node:assert/strict'
import { test } from 'vitest'
import { buildPlannerIndex, type ChoiceStep, type Visit } from '@clannad/core/planner-index'
import { prepare } from '@clannad/core/planner-analysis'
import { absences, canonicalJoin, recordedGates } from '@clannad/core/planner-join'
import { choiceVisit, pathHasMenu } from '@clannad/core/planner-inspection'
import { computeRequirements, wishForFuko } from '@clannad/core/planner-queries'
import { initialState } from '@clannad/core/planner-transition'
import type { Gate, PlannerNode } from '@clannad/core/planner-types'
import { fixture } from './planner-fixture.ts'

const endNode: PlannerNode = { id: 'end', section: 0, edges: [] }

test('buildPlannerIndex computes Kosaraju SCC order, cycleFacts, prefixMask, dominates, and observationParent', () => {
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'obs' }, { to: 'bypass' }] },
    { id: 'obs', section: 0, seen: true, edges: [{ to: 'loop' }] },
    { id: 'bypass', section: 0, edges: [{ to: 'merge' }] },
    { id: 'loop', section: 0, menu: true, edges: [{ to: 'p1' }, { to: 'merge' }] },
    { id: 'p1', section: 0, pick: ['Q', 'A'], edges: [{ to: 'loop' }] },
    { id: 'merge', section: 0, edges: [{ to: 'end' }] },
    endNode,
  ])
  const index = buildPlannerIndex(graph)

  // Topological SCC ordering puts X before merge and merge before end.
  assert.ok(index.order.get('X')! < index.order.get('merge')!)
  assert.ok(index.order.get('merge')! < index.order.get('end')!)

  // Only the cycle {loop, p1} has cycleFacts containing the loop write r:Q.
  assert.equal(index.cycleFacts.has('X'), false)
  assert.equal(index.cycleFacts.has('merge'), false)
  assert.ok(index.cycleFacts.get('loop')?.has('r:Q'))
  assert.ok(index.cycleFacts.get('p1')?.has('r:Q'))

  // prefixMask at loop excludes writes only reachable by going through loop (Q), but includes obs.
  assert.ok((index.prefixMask('loop') & index.bit('obs')) !== 0n)
  assert.equal(index.prefixMask('loop') & index.bit('Q'), 0n)

  // obs dominates loop from root X, but does not dominate merge (bypass avoids obs).
  assert.equal(index.dominates('X', 'obs', 'loop'), true)
  assert.equal(index.dominates('X', 'obs', 'merge'), false)

  // observationParent resolves the branching non-menu parent of obs.
  assert.equal(index.observationParent('obs'), 'X')
  assert.equal(index.observationParent('loop'), undefined)

  // siteChoice resolves alias for menu site.
  assert.equal(index.siteChoice('loop', 'A'), 'p1')
  assert.equal(index.siteChoice('loop', 'unknown'), 'unknown')
})

test('prepare computes backward liveness, retry frames, and acyclic tail', () => {
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'H' }] },
    {
      id: 'H',
      section: 0,
      menu: true,
      edges: [{ to: 'P' }, { to: 'tail', gates: [{ kind: 'history', key: 'H', accepts: ['P'] }] }],
    },
    { id: 'P', section: 0, pick: ['H', 'P'], edges: [{ to: 'H' }] },
    { id: 'tail', section: 0, edges: [{ to: 'end' }] },
    endNode,
  ])
  const index = buildPlannerIndex(graph)
  const analysis = prepare(index, 'end', true, false, 0n, true)

  // H is read on the exit edge, so H is live at H and P, and tracked in retry frames at H.
  assert.ok((analysis.relevant.get('H')! & index.bit('H')) !== 0n)
  assert.ok(analysis.frames.get('H')?.includes('H'))

  // tail and end are in the acyclic tail, while cyclic nodes H and P are excluded.
  assert.equal(analysis.tail.has('end'), true)
  assert.equal(analysis.tail.has('tail'), true)
  assert.equal(analysis.tail.has('H'), false)
  assert.equal(analysis.tail.has('P'), false)
})

test('canonicalJoin normalizes gate order, intersects duplicate keys, and rejects contradictions', () => {
  const state = initialState(2, 5n, {}, {})
  const g1: Gate[] = [
    { kind: 'history', key: 'B', accepts: ['b2', 'b1'] },
    { kind: 'history', key: 'A', accepts: ['a1'] },
  ]
  const g2: Gate[] = [
    { kind: 'history', key: 'A', accepts: ['a1', 'a2'] },
    { kind: 'history', key: 'B', accepts: ['b1', 'b2'] },
    { kind: 'history', key: 'A', accepts: ['a1'] },
  ]
  const first = canonicalJoin(g1, {}, false, state)
  const second = canonicalJoin(g2, {}, false, state)
  assert.ok(first && second)
  assert.equal(first.key, second.key)
  assert.deepEqual(first.required, second.required)

  // Contradictory requirements on the same key yield undefined.
  const impossible = canonicalJoin(
    [
      { kind: 'history', key: 'A', accepts: ['a1'] },
      { kind: 'history', key: 'A', accepts: ['a2'] },
    ],
    {},
    false,
    state,
  )
  assert.equal(impossible, undefined)

  // absences and recordedGates handle null and concrete values.
  const index = buildPlannerIndex(fixture([{ id: 'X', section: 0, edges: [{ to: 'end' }] }, endNode]))
  assert.deepEqual(absences(index, { A: null, B: 'b1' }), new Set(['A']))
  assert.deepEqual(recordedGates({ A: null, B: 'b1' }), [
    { kind: 'history', key: 'A', accepts: [null] },
    { kind: 'history', key: 'B', accepts: ['b1'] },
  ])
})

test('choiceVisit lazy getters and pathHasMenu inspect choice visits cleanly', () => {
  const menuNode: PlannerNode = {
    id: 'M',
    section: 0,
    menu: true,
    edges: [{ to: 'A', gates: [{ kind: 'history', key: 'X', accepts: ['X'] }] }, { to: 'B' }],
  }
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'M' }] },
    menuNode,
    { id: 'A', section: 0, pick: ['M', 'A'], edges: [{ to: 'end' }] },
    { id: 'B', section: 0, pick: ['M', 'B'], edges: [] },
    endNode,
  ])
  graph.forks = { A: { end: [{ choice: 'B', targets: ['other'] }] } }
  const baseStep: ChoiceStep = {
    visit: 1,
    menu: 'M',
    choice: 'A',
    kind: 'critical',
    conditional: false,
    free: [],
    unresolvedAlternatives: false,
    traps: ['B'],
  }
  const decorated = choiceVisit(graph, 'end', menuNode, baseStep)
  assert.equal(decorated.variable, true)
  assert.deepEqual(decorated.fork, { target: 'end', alternatives: [{ choice: 'B', targets: ['other'] }] })

  const state = initialState(0, 0n, {}, {})
  const visitWithMenu: Visit = {
    node: graph.nodes[0],
    state,
    missing: [],
    allowed: [],
    next: { node: menuNode, state, missing: [], allowed: [] },
  }
  const visitWithoutMenu: Visit = {
    node: menuNode,
    state,
    missing: [],
    allowed: [],
    next: { node: endNode, state, missing: [], allowed: [] },
  }
  assert.equal(pathHasMenu(visitWithMenu), true)
  assert.equal(pathHasMenu(visitWithoutMenu), false)
})

test('computeRequirements and wishForFuko operate directly on PlannerIndex', () => {
  const graph = fixture([{ id: 'X', section: 0, edges: [{ to: 'end' }] }, endNode])
  graph.saveRequirements = {
    end: [
      { kind: 'clear', flag: 1, matches: true },
      { kind: 'history', key: 'S', school: true, accepts: ['yes'] },
    ],
  }
  graph.clears = { 9: 'end' }
  graph.spend = { flag: 9, enables: [10] }
  const index = buildPlannerIndex(graph)

  const req = computeRequirements(index, [], { S: 'no' })
  assert.equal(req.missing.get('end')?.length, 1)
  assert.equal(req.excluded.has('end'), true)

  assert.equal(wishForFuko(index, [])?.id, 'end')
  assert.equal(wishForFuko(index, ['clear:9']), undefined)
})
