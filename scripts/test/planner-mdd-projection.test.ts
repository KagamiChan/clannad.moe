import assert from 'node:assert/strict'
import { test } from 'vitest'
import { historySets } from '../planner/generate-planner.ts'
import type { PlannerGraph, PlannerNode } from '@clannad/core/planner-types'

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
