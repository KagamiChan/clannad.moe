import assert from 'node:assert/strict'
import { createPathPlanner } from '@clannad/core/path-planner'
import { rankChoices } from '@clannad/core/planner-ranking'
import type { Gate } from '@clannad/core/planner-types'
import { MAX_ORBS, countOrbs, plannerClearKey, setOrbCount } from '@clannad/core/progress-keys'
import { data } from './planner-snapshot.ts'
import { planner, prerequisites, unlocked } from './planner-fixture.ts'

const nodes = new Map(data.nodes.map((node) => [node.id, node]))
const parents = new Map<string, string[]>()
for (const node of data.nodes) {
  for (const { to } of node.edges) {
    let list = parents.get(to)
    if (!list) {
      list = []
      parents.set(to, list)
    }
    list.push(node.id)
  }
}
const maxOrbs = setOrbCount(unlocked, MAX_ORBS)
let cachedReversed: ReturnType<typeof createPathPlanner> | undefined
function sharedReversed() {
  return (cachedReversed ??= createPathPlanner(data, 'reverse'))
}

function collectPersistentGuards(target: (typeof data.targets)[number], order: Map<string, number>) {
  const clearFlags = new Set<number>()
  const eventKeys = new Set<string>()
  const orbAwardFlags = new Set<number>()
  let checksOrbs = false

  const visitGates = (gates?: readonly Gate[]) => {
    for (const gate of gates ?? []) {
      if (gate.kind === 'clear') clearFlags.add(gate.flag)
      else if (gate.kind === 'progress') {
        if (gate.requirement.kind === 'orbs') checksOrbs = true
        else eventKeys.add(gate.requirement.key)
      }
    }
  }

  if (target.eventKey) eventKeys.add(target.eventKey)
  if (target.kind === 'orb' && target.flag !== undefined) clearFlags.add(target.flag)
  for (const route of target.routes ?? []) visitGates(route)

  for (const nodeId of order.keys()) {
    const node = nodes.get(nodeId)!
    visitGates(node.gates)
    if (node.award && node.award.orbs !== 0) orbAwardFlags.add(node.award.flag)
    for (const edge of node.edges) {
      if (order.has(edge.to)) visitGates(edge.gates)
    }
  }

  if (checksOrbs) {
    for (const flag of orbAwardFlags) clearFlags.add(flag)
  }

  return {
    clearKeys: [...clearFlags].sort((a, b) => a - b).map(plannerClearKey),
    eventKeys: [...eventKeys].sort(),
    checksOrbs,
  }
}

function projectedStateKey(state: readonly string[], guards: ReturnType<typeof collectPersistentGuards>) {
  const keys = new Set(state)
  let out = guards.checksOrbs ? 'o:' + countOrbs(state) : 'o:-'
  for (const clearKey of guards.clearKeys) out += keys.has(clearKey) ? '1' : '0'
  for (const eventKey of guards.eventKeys) out += keys.has(eventKey) ? '1' : '0'
  return out
}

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
  const schoolFirst = school.filter((_, index) => index % 2 === 0)
  const schoolSecond = school.filter((_, index) => index % 2 === 1)
  return { afterStory, school, schoolHalves: [schoolFirst, schoolSecond] as const }
}

export function assertReversingRankingPreservesFeasibility(targets: typeof data.targets) {
  const reversed = sharedReversed()
  const isFeasible = (status: string) => status === 'conditional' || status === 'reachable'
  let changed = 0
  for (const target of targets) {
    const { id } = target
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
    const guards = collectPersistentGuards(target, order)
    const seenStates = new Set<string>()
    for (const state of [progress, [], unlocked, maxOrbs]) {
      const stateKey = projectedStateKey(state, guards)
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
