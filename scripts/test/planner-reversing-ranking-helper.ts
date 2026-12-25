import assert from 'node:assert/strict'
import { createPathPlanner } from '@clannad/core/path-planner'
import { rankChoices } from '@clannad/core/planner-ranking'
import { MAX_ORBS, setOrbCount } from '@clannad/core/progress-keys'
import { data } from './planner-snapshot.ts'
import { planner, prerequisites, unlocked } from './planner-fixture.ts'

export function partitionReversingRankingTargets() {
  const afterStory: typeof data.targets = []
  const school: typeof data.targets = []
  for (const target of data.targets) {
    if (planner.sectionOf(target.id) === 'after-story') afterStory.push(target)
    else school.push(target)
  }
  assert.ok(afterStory.length > 0 && school.length > 0)
  const combined = [...afterStory, ...school].map((target) => target.id)
  assert.equal(combined.length, data.targets.length)
  assert.deepEqual([...combined].sort(), data.targets.map((target) => target.id).sort())
  return { afterStory, school }
}

export function assertReversingRankingPreservesFeasibility(targets: typeof data.targets) {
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
  for (const { id } of targets) {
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
}
