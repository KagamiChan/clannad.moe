import assert from 'node:assert/strict'
import { test } from 'vitest'
import { createPathPlanner, type Plan, type RunHistory } from '@clannad/core/path-planner'
import type { Gate, PlannerGraph, PlannerNode } from '@clannad/core/planner-types'
import { countOrbs, MAX_ORBS, plannerClearKey, setOrbCount } from '@clannad/core/progress-keys'
import { fixture, planner, planWithPrerequisites, prerequisites } from './planner-fixture.ts'
import { data } from './planner-snapshot.ts'

// Replay independently of solver reachability. Only displayed instructions
// constrain menus. At an unmodeled fork use the explicit route assumption.
function replayChecklist(
  graph: PlannerGraph,
  id: string,
  plan: Plan,
  progress: string[],
  history: RunHistory = {},
  probe?: { start: string; key: string; visit: number },
) {
  assert.equal(plan.path.at(-1), id)
  const nodes = new Map(graph.nodes.map((node) => [node.id, node]))
  const after = nodes.get(id)!.section === nodes.get(graph.roots.after)?.section
  assert.equal(plan.path[0], history.start ?? (after ? graph.roots.after : graph.roots.school))
  const instructions = new Map(
    plan.choices.filter((s) => s.kind !== 'free').map((step) => [step.menu, [step.choice, ...step.free]]),
  )
  const assumptions = new Map(plan.conditions.map((c) => [c.node, c.branch]))
  assert.equal(assumptions.size, plan.conditions.length, id)
  for (const [node, branch] of assumptions) {
    assert.ok(plan.path.includes(node), node)
    if (node !== branch) assert.equal(plan.path[plan.path.indexOf(node) + 1], branch)
  }
  const routes = graph.targets.find((target) => target.id === id)?.routes
  const written = new Set(
    [
      ...(routes?.flat() ?? []),
      ...graph.nodes.flatMap((node) => [...(node.gates ?? []), ...node.edges.flatMap((edge) => edge.gates ?? [])]),
    ].flatMap((g) => (g.kind === 'history' && !g.school ? [g.key] : [])),
  )
  const witnesses = new Set<string | null>()
  if (probe) written.add(probe.key)
  const visited = new Set<string>()
  const stack = new Set<string>()
  function walk(
    at: string,
    current: NonNullable<RunHistory['current']>,
    flags: Set<string>,
    count: number,
    matching = true,
  ) {
    const index = stack.size
    if (matching && probe?.start === at && index === probe.visit + 2) witnesses.add(current[probe.key] ?? null)
    const node = nodes.get(at)!
    const key = JSON.stringify([at, current, [...flags], count, matching])
    assert.ok(!stack.has(key), id + ' cycles at ' + at)
    if (visited.has(key)) return
    stack.add(key)
    function allows(gate: Gate) {
      if (gate.kind === 'history') {
        const answers = gate.school ? (history.school ?? {}) : current
        return gate.accepts.includes(answers[gate.key] ?? null)
      }
      if (gate.kind === 'clear') return flags.has(plannerClearKey(gate.flag)) === gate.matches
      const r = gate.requirement
      const met =
        r.kind === 'event'
          ? flags.has(r.key)
          : 'exact' in r
            ? count === r.exact
            : 'maximum' in r
              ? count <= r.maximum
              : count >= r.minimum
      return met === gate.matches
    }
    assert.ok(node.gates?.every(allows) ?? true, id + ' invalid entry ' + at)
    if (at === id) {
      assert.ok(!routes || routes.some((route) => route.every(allows)), id + ' missing event prerequisites')
      stack.delete(key)
      return
    }
    if (node.seen) current = { ...current, [at]: at }
    if (node.pick && written.has(node.pick[0])) current = { ...current, [node.pick[0]]: node.pick[1] }
    if (node.award && !flags.has(plannerClearKey(node.award.flag))) {
      flags = new Set(flags).add(plannerClearKey(node.award.flag))
      count = Math.max(0, Math.min(MAX_ORBS, count + node.award.orbs))
    }
    const choice = instructions.get(at)
    const edges = node.edges
    const next = new Set(
      edges
        .filter((edge) => {
          if (choice && !choice.includes(nodes.get(edge.to)!.pick ? edge.to : at)) return false
          if (edge.basis && !edge.modeled && assumptions.has(at) && edge.to !== assumptions.get(at)) return false
          return (edge.gates?.every(allows) ?? true) && (nodes.get(edge.to)!.gates?.every(allows) ?? true)
        })
        .map((edge) => edge.to),
    )
    assert.ok(next.size, id + ' dead end at ' + at)
    if (assumptions.has(at) && assumptions.get(at) !== at) {
      assert.deepEqual([...next], [assumptions.get(at)], id + ' contradicts ' + at)
    }
    for (const to of next)
      walk(
        to,
        current,
        flags,
        count,
        !!probe && matching && index <= probe.visit + 1 && (index === probe.visit || to === plan.path[index + 1]),
      )
    stack.delete(key)
    visited.add(key)
  }
  walk(plan.path[0], history.current ?? {}, new Set(progress), countOrbs(progress))
  return witnesses
}

const nodes = new Map(data.nodes.map((n) => [n.id, n]))
function prefix(plan: Plan, index: number, progress: string[]) {
  const current: Record<string, string> = {}
  for (const key of plan.path.slice(0, index)) {
    const n = nodes.get(key)!
    if (n.pick) current[n.pick[0]] = n.pick[1]
    if (n.seen) current[key] = key
    if (n.award && !progress.includes(plannerClearKey(n.award.flag)))
      progress = setOrbCount([...progress, plannerClearKey(n.award.flag)], countOrbs(progress) + n.award.orbs)
  }
  return { current, progress }
}

test('all emitted policies survive every allowed combination from fresh and resumed runs', () => {
  let rewinds = 0,
    free = 0,
    empty = 0,
    mid = 0
  for (const { id } of data.targets) {
    const fresh = planner.plan(id, [])
    if (fresh.status === 'reachable' || fresh.status === 'conditional') {
      empty++
      replayChecklist(data, id, fresh, [])
    }
    const { progress, school } = prerequisites(id)
    const plan = planWithPrerequisites(id)
    assert.ok(!plan.conditions.some((c) => c.node === 'apr14_0050'), id)
    const inBook = id === 'apr20_0360' || id === 'apr20_0780'
    if (!inBook) assert.ok(!plan.path.includes('apr20_0360'), id)

    rewinds += checkRewind(id, plan)
    free += plan.choices.filter((c) => c.kind === 'free').length
    const index = Math.floor(plan.path.length / 2)
    const entry = prefix(plan, index, progress)
    const history = { start: plan.path[index], current: entry.current, school }
    const resumed = planner.plan(id, progress, history)
    replayChecklist(data, id, resumed, entry.progress, history)
    mid += resumed.choices.filter((c) => c.kind === 'free').length
  }
  console.info({ empty, free, mid, rewinds })
})

function binary(menu: string, a: string, b: string, to: string, section: number): PlannerNode[] {
  return [
    { id: menu, menu: true, section, edges: [{ to: a }, { to: b }] },
    ...[a, b].map((id): PlannerNode => ({ id, section, pick: [menu, id], edges: [{ to }] })),
  ]
}

test('three individually harmless deviations cannot compose into a losing policy', () => {
  const graph = fixture([
    { id: 'X', section: 0, edges: [] },
    ...binary('q', 'a', 'b', 'r', 1),
    ...binary('r', 'c', 'd', 's', 1),
    ...binary('s', 'e', 'f', 'end', 1),
    { id: 'end', section: 1, edges: [] },
  ])
  graph.roots.after = 'q'
  graph.transfers = { keys: [], runs: [[]] }
  graph.questions = { q: ['a', 'b'], r: ['c', 'd'], s: ['e', 'f'] }
  graph.targets[0].routes = Object.entries(graph.questions).map(([key, [answer]]) => [
    { kind: 'history', key, accepts: [answer] },
  ])
  const plan = createPathPlanner(graph).plan('end', [])
  assert.equal(plan.choices.length, 3)
  assert.equal(plan.choices.filter((s) => s.kind === 'free').length, 2)
  replayChecklist(graph, 'end', plan, [])
  const allowed = plan.choices.map((s) => [s.choice, ...s.free])
  for (const q of allowed[0])
    for (const r of allowed[1]) for (const s of allowed[2]) assert.ok(q === 'a' || r === 'c' || s === 'e')
  assert.throws(() => replayChecklist(graph, 'end', { ...plan, choices: [] }, []), /missing event prerequisites/)
})

test('rewind does not silently change persistent progress', () => {
  const graph = fixture([
    ...binary('X', 'A', 'B', 'join', 0),
    { id: 'join', section: 0, edges: [{ to: 'end' }] },
    { id: 'end', section: 0, edges: [] },
    { id: 'after', section: 1, edges: [] },
    { id: 'prior', section: 0, award: { flag: 13, orbs: 0 }, edges: [] },
  ])
  graph.clears[13] = 'prior'
  const clear: Gate = { kind: 'clear', flag: 13, matches: true }
  graph.targets[0].routes = [[{ kind: 'history', key: 'X', accepts: ['A'] }, clear]]
  const run = createPathPlanner(graph)
  const history = { start: 'join', current: { X: 'B' } }
  assert.equal(run.plan('end', [], history).status, 'unavailable')
  const blocked = run.resume('end', [], { start: 'join', current: { X: 'A' } })
  assert.equal(blocked.status, 'blocked')
  assert.deepEqual(blocked.missing, [clear])
  assert.equal(run.rewind('end', [], history), undefined)
  assert.deepEqual(run.rewind('end', ['clear:13'], history)?.accepts, ['A'])
})

// The independently checked root policy supplies a concrete winning
// witness for each accepted edit. Introduce one contradiction immediately
// after a decision so that no later recorded answers need to be discarded.
function checkRewind(id: string, plan: Plan) {
  const { progress, school } = prerequisites(id)
  const decisions = [...plan.choices]
    .reverse()
    .filter((s) => s.visit + 2 < plan.path.length && nodes.get(s.menu)!.edges.length === 2)
  const step = decisions.find((s) => s.kind === 'critical') ?? decisions.at(-1)!
  const [key] = nodes.get(step.choice)!.pick!
  const start = plan.path[step.visit + 2]
  const { current } = prefix(plan, step.visit, progress)
  const wrong = step.kind === 'critical' ? nodes.get(step.traps[0])!.pick![1] : null
  const history = { start, school, current: { ...current, [key]: wrong } }
  const winning = replayChecklist(data, id, plan, progress, { school }, { start, key, visit: step.visit })
  assert.equal(planner.resume(id, progress, history).status, 'unavailable', id)
  const edit = planner.rewind(id, progress, history)
  assert.ok(edit, id)
  assert.equal(edit.key, key, id)
  assert.ok(!edit.school, id)
  assert.ok(edit.accepts.length, id)
  for (const answer of edit.accepts) assert.ok(winning.has(answer), id + ' ' + answer)
  for (const before of edit.before ?? []) assert.ok(plan.path.slice(0, step.visit).includes(before), id)
  return edit.accepts.length
}

test('an optional retry with an exit still admits a nonterminating policy', () => {
  const graph = fixture([
    { id: 'X', section: 0, edges: [] },
    { id: 'q', section: 1, menu: true, edges: [{ to: 'a' }, { to: 'b' }] },
    { id: 'a', section: 1, pick: ['q', 'a'], edges: [{ to: 'end' }] },
    { id: 'b', section: 1, pick: ['q', 'b'], edges: [{ to: 'r' }] },
    { id: 'r', section: 1, menu: true, edges: [{ to: 'c' }, { to: 'd' }] },
    { id: 'c', section: 1, pick: ['r', 'c'], edges: [{ to: 'end' }] },
    { id: 'd', section: 1, pick: ['r', 'd'], edges: [{ to: 'r' }] },
    { id: 'end', section: 1, edges: [] },
  ])
  graph.roots.after = 'q'
  graph.questions = { q: ['a', 'b'], r: ['c', 'd'] }
  graph.transfers = { keys: [], runs: [[]] }
  const plan = createPathPlanner(graph).plan('end', [])
  replayChecklist(graph, 'end', plan, [])
  assert.throws(() => replayChecklist(graph, 'end', { ...plan, choices: [] }, []), /cycles at r/)
})
