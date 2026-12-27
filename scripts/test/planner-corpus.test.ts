import { unreachableFactory } from './planner-variant.ts'
import type { Gate } from '@clannad/core/planner-types'
import { forward, initialState, type History } from '@clannad/core/planner-transition'
import assert from 'node:assert/strict'
import { test, inject } from 'vitest'
import { createPathPlanner, type RunHistory } from '@clannad/core/path-planner'
import { MAX_ORBS, PLANNER_CLEAR_FLAGS, plannerClearKey, setOrbCount } from '@clannad/core/save'
import { data } from './planner-snapshot.ts'
import { planner, unlocked, prerequisites, planWithPrerequisites, sharedHistorySets } from './planner-fixture.ts'

const partition = inject('partition')
const inPartition = (_: unknown, index: number) => index % partition.count === partition.index

function partitionTargets(targets: typeof data.targets, count: number): (typeof data.targets)[] {
  const nodes = new Map(data.nodes.map((node) => [node.id, node]))
  const shards: (typeof data.targets)[] = Array.from({ length: count }, () => [])
  // Shard 0 also runs the fixed resume history checks below, so start it with a base load.
  const loads = Array.from({ length: count }, (_, index) => (index === 0 ? 22 : 0))
  const weighted = targets.map((target, index) => {
    const section = data.sections[nodes.get(target.id)!.section]
    const weight =
      section !== 'after-story'
        ? 1
        : target.kind === 'ending'
          ? 4
          : target.kind === 'true'
            ? 3
            : target.kind === 'orb'
              ? 2
              : 1
    return { target, index, weight }
  })
  weighted.sort((a, b) => b.weight - a.weight || a.index - b.index)
  for (const { target, weight } of weighted) {
    let best = 0
    for (let i = 1; i < count; i++) {
      if (loads[i] < loads[best]) best = i
    }
    shards[best].push(target)
    loads[best] += weight
  }
  return shards
}

const accepts = (key: string, ...values: string[]) => ({ kind: 'history' as const, key, accepts: values })

test('all live sites forbid absence and recovery agrees with direct prefix checks', () => {
  const nodes = new Map(data.nodes.map((n) => [n.id, n]))

  let menus = 0,
    blocked = 0,
    options = 0,
    skips = 0
  for (const node of data.nodes.filter((node) => node.menu).filter(inPartition)) {
    menus++
    const start = node.id
    const picks = node.edges.flatMap((e) => (nodes.get(e.to)!.pick ? [nodes.get(e.to)!.pick!] : []))
    const key = picks[0][0]
    assert.ok(
      picks.every((pick) => pick[0] === key),
      start,
    )
    const absent = planner.canSkipHistory(accepts(key), start, [])
    assert.equal(absent, false, start)
    for (const edge of node.edges) {
      const option = nodes.get(edge.to)!
      if (option.pick) assert.equal(planner.siteChoice(start, option.pick[1]), option.id)
    }
    const progress = data.sections[node.section] === 'after-story' ? setOrbCount(unlocked, 8) : []
    const history = { start }
    // Exercise witness reuse even when the current targets do not read
    // this menu. A prior question can supply a witness ending at the site.
    const prior = Object.keys(data.questions).find((q) => q !== key && planner.canHaveHistory(q, start))
    const missing = [prior, key].flatMap((q) =>
      q
        ? [
            {
              kind: 'history' as const,
              key: q,
              accepts: [...data.questions[q], null],
            },
          ]
        : [],
    )
    const probes: [string, Pick<ReturnType<typeof planner.plan>, 'status' | 'missing'>][] = [
      [start, { status: 'blocked', missing }],
    ]
    const downstream = new Set([start])
    for (const id of downstream) for (const edge of nodes.get(id)!.edges) downstream.add(edge.to)
    const goal = data.targets.find((t) => downstream.has(t.id) && nodes.get(t.id)!.section === node.section)
    if (goal) probes.push([goal.id, planner.resume(goal.id, progress, history)])
    // The direct prefix depends on the site and answer, not the downstream goal.
    const direct = new Map<string, { options: string[]; skip: boolean }>()
    for (const [id, plan] of probes) {
      if (plan.status !== 'blocked' || !plan.missing.every((g) => g.kind === 'history')) continue
      if (id !== start) blocked++
      const questions = planner.recoveryQuestions(
        { ...plan, path: [], choices: [], conditions: [] },
        id,
        progress,
        history,
      )
      assert.equal(questions.length, plan.missing.length)
      for (const [index, gate] of plan.missing.entries()) {
        assert.equal(gate.kind, 'history')
        const question = questions[index]
        if (id !== start) assert.ok(question.options.length + Number(question.skip) >= 2, start + ':' + gate.key)
        assert.equal(question.key, gate.key)
        const domain = data.questions[gate.key] ?? [gate.key]
        options += domain.length
        skips++
        const scope = (gate.school ? 'school:' : 'current:') + gate.key
        let expected = direct.get(scope)
        if (!expected) {
          expected = {
            options: domain.filter((answer) => planner.canRecordHistory(gate, answer, start, progress, history)),
            skip:
              !gate.school && gate.key === key && !progress.length
                ? absent
                : planner.canSkipHistory(gate, start, progress, history),
          }
          direct.set(scope, expected)
        }
        assert.deepEqual(question.options, expected.options, start + ':' + gate.key)
        assert.equal(question.skip, expected.skip, start + ':' + gate.key)
      }
    }
  }
  assert.ok(blocked && options && skips)
  console.info(JSON.stringify({ menus, blocked, options, skips }))
})

test('cached plans and recovery agree with uncached replay across the corpus and resumes', () => {
  const unreachable = unreachableFactory()
  const referenceOptions = {
    replayCacheHits: true,
    unreachableThreshold: 0,
    unreachable,
    disableRecoveryWorkspace: true,
    disableWitnessCache: true,
  }
  const reference = (graph: typeof data) => createPathPlanner(graph, 'normal', referenceOptions)
  const oracle = reference(data)
  // Independent feasibility has no bounded overlay probes. Their step
  // counts depend on pruning, so compare the full overlay separately above.
  const independent = createPathPlanner(data, 'normal', {
    disablePruning: true,
    disableMemo: true,
    exposeJoinPersistentGates: true,
    failFastKnownStart: true,
    unreachable,
  })
  function compare(id: string, progress: string[], history: RunHistory = {}) {
    const actual = planner.plan(id, progress, history)
    const expected = oracle.plan(id, progress, history)
    const context = JSON.stringify({ id, progress, history })
    assert.deepEqual(actual, expected, context)
    const check = independent.resume(id, progress, history)
    if (history.start) assert.deepEqual(check, planner.resume(id, progress, history), context)
    else {
      const success = (status: string) => ['reachable', 'conditional'].includes(status)
      assert.equal(success(check.status), success(actual.status), context)
    }
    assert.deepEqual(
      planner.recoveryQuestions(actual, id, progress, history),
      oracle.recoveryQuestions(expected, id, progress, history),
      context,
    )
    return actual
  }
  const shards = partitionTargets(data.targets, partition.count)
  if (partition.index === 0) {
    const assigned = shards.flat().map((target) => target.id)
    assert.equal(assigned.length, data.targets.length)
    assert.deepEqual([...assigned].sort(), data.targets.map((target) => target.id).sort())
  }
  const full = setOrbCount(PLANNER_CLEAR_FLAGS.map(plannerClearKey), MAX_ORBS)
  for (const { id } of shards[partition.index]) {
    compare(id, [])
    compare(id, full)
  }
  // These fixed resume histories are independent of the target partition.
  if (partition.index !== 0) return
  const start = 'nagisa_1630'
  const current = { nagisa_0110: 'nagisa_0130', nagisa_0520: null }
  const trial = { ...current, nagisa_0600: null }
  const conditional = { ...trial, nagisa_0050: 'nagisa_0070' }
  const complete = { ...trial, nagisa_0930: 'nagisa_0930', nagisa_1130: 'nagisa_1150' }
  const retry = {
    ...data,
    targets: [{ id: 'nagisa_2010', kind: 'good' as const, routes: [[accepts('nagisa_1010', 'nagisa_1020')]] }],
  }
  const loop = createPathPlanner(retry).plan('nagisa_2010', [])
  assert.equal(loop.path.filter((id) => id === 'nagisa_0300').length, 4)
  assert.deepEqual(loop, reference(retry).plan('nagisa_2010', []))
  compare('nagisa_1700', [], { start })
  for (const answers of [current, conditional, { ...conditional, apr20_0210: 'apr20_0230' }]) {
    compare('nagisa_1710', [], { start, current: answers })
  }
  const blocked = compare('nagisa_1710', [], { start, current: trial })
  assert.equal(blocked.status, 'blocked')
  assert.deepEqual(
    blocked.missing.map((g) => g.kind === 'history' && g.key),
    ['nagisa_0930', 'nagisa_1130'],
  )
  assert.equal(compare('nagisa_1710', [], { start, current: complete }).status, 'reachable')
  for (const answers of [conditional, { ...conditional, apr20_0210: 'apr20_0230' }]) {
    assert.equal(planner.canSkipHistory(accepts('nagisa_0930'), start, [], { start, current: answers }), false)
  }
  compare('fuuko_1700', [], { start: 'fuuko_0850' })
  for (const answer of [null, 'fuuko_0190']) {
    compare('fuuko_1700', [], { start: 'fuuko_0490', current: { fuuko_0190: answer } })
  }
  for (const school of [{}, { apr20_0210: 'apr20_0220' }, { apr20_0210: null }] as History[]) {
    compare('after_story_0970', setOrbCount(unlocked, 8), { start: 'after_story_0430', school })
  }
})

test('route entries and key goals never ask for a forced answer', () => {
  const entries = new Set<string>()
  const nodes = new Map(data.nodes.map((node) => [node.id, node]))
  for (const node of data.nodes)
    for (const { to } of node.edges) if (nodes.get(to)!.section !== node.section) entries.add(to)
  // The live-site test already covers menus with an owning-section goal.
  for (const node of data.nodes) if (node.menu) entries.add(node.id)
  for (const start of [...entries].filter(inPartition)) {
    const section = nodes.get(start)!.section
    const downstream = new Set([start])
    for (const id of downstream) for (const edge of nodes.get(id)!.edges) downstream.add(edge.to)
    const targets = data.targets.filter((t) => downstream.has(t.id))
    const local = targets.filter((t) => nodes.get(t.id)!.section === section)
    if (nodes.get(start)!.menu && local.length) continue
    const goal = local.find((t) => t.kind === 'good') ?? local[0] ?? targets[0]
    if (!goal) continue
    const progress = planner.sectionOf(start) === 'after-story' ? setOrbCount(unlocked, 8) : []
    const history = { start }
    const plan = planner.resume(goal.id, progress, history)
    const questions = planner.recoveryQuestions(
      { ...plan, path: [], choices: [], conditions: [] },
      goal.id,
      progress,
      history,
    )
    for (const q of questions) assert.ok(q.options.length + Number(q.skip) >= 2, start + ':' + q.key)
  }
})

test('returned plans replay to each objective and every Avoid marker loses from the actual menu state', () => {
  const sets = sharedHistorySets()
  const nodes = new Map(data.nodes.map((n) => [n.id, n]))
  const shards = partitionTargets(data.targets, partition.count)
  for (const target of shards[partition.index]) {
    const { progress, school } = prerequisites(target.id)
    const current: Record<string, string> = planner.sectionOf(target.id) === 'after-story' ? { ...school } : {}
    const plan = planWithPrerequisites(target.id)
    const winning = sets.backward(target.id, target.routes?.map(sets.guards).reduce(sets.or, 0) ?? 1, undefined, true)
    const steps = new Map(plan.choices.map((step) => [step.menu, step]))
    // Replay the returned tape without using the solver, its transition
    // compiler or the backward sets to decide whether a step is legal.
    let state = progress
    const balance = () => state.filter((k) => k.startsWith('orb:')).length
    const bits = () => state.reduce((v, k) => (k.startsWith('clear:') ? v | (1n << BigInt(k.slice(6))) : v), 0n)
    const transition = forward(new Set(progress), (g, s) => (g.school ? s.school : s.current)[g.key] ?? null)
    let actual = initialState(balance(), bits(), {}, school)
    const local: Record<string, string> = {}
    const accepts = (gate: Gate): boolean => {
      if (gate.kind === 'history')
        return gate.accepts.includes((gate.school ? (school as History) : local)[gate.key] ?? null)
      if (gate.kind === 'clear') return state.includes('clear:' + gate.flag) === gate.matches
      const r = gate.requirement
      const n = balance()
      return (
        (r.kind === 'event'
          ? state.includes(r.key)
          : 'minimum' in r
            ? n >= r.minimum
            : 'maximum' in r
              ? n <= r.maximum
              : n === r.exact) === gate.matches
      )
    }
    assert.equal(
      plan.path[0],
      data.sections[nodes.get(target.id)!.section] === 'after-story' ? data.roots.after : data.roots.school,
    )
    assert.equal(plan.path.at(-1), target.id)
    let unresolved = false
    for (const [i, id] of plan.path.entries()) {
      const node = nodes.get(id)!
      assert.ok(node.gates?.every(accepts) ?? true, target.id + ' entering ' + id)
      if (node.pick) local[node.pick[0]] = current[node.pick[0]] = node.pick[1]
      if (node.seen) local[id] = current[id] = id
      if (node.award && !state.includes('clear:' + node.award.flag)) {
        const n = Math.max(0, Math.min(13, balance() + node.award.orbs))
        state = [
          ...state.filter((k) => !k.startsWith('orb:')),
          'clear:' + node.award.flag,
          ...Array.from({ length: n }, (_, j) => 'orb:' + (j + 1)),
        ]
      }
      const entered = transition.enter(node, actual, [], 'strict')
      assert.ok(entered)
      actual = entered
      assert.equal(actual.orbs, balance())
      assert.equal(actual.clears, bits())
      assert.deepEqual(actual.current, local)
      if (i + 1 < plan.path.length) {
        const edges = node.edges.filter((e) => e.to === plan.path[i + 1] && (e.gates?.every(accepts) ?? true))
        assert.ok(edges.length, target.id + ' leaving ' + id + ' for ' + plan.path[i + 1])
        const left = transition.leave(edges[0], actual, [], 'strict')
        assert.ok(left)
        actual = left
        if (
          edges.every(
            (e) => e.unresolved || (e.basis && !e.modeled && !e.gates?.some((g) => g.kind === 'history' && g.school)),
          )
        )
          unresolved = true
      }
      if (data.targets.some((t) => t.id === id && t.eventKey && !progress.includes(t.eventKey))) unresolved = true
      const step = steps.get(id)
      if (!step) continue
      const succeeds = (choice: string) => sets.matches(winning.get(choice) ?? 0, state, current)
      assert.ok(succeeds(step.choice), target.id + ' via ' + step.choice)
      for (const trap of step.traps) assert.ok(!succeeds(trap), target.id + ' via ' + trap)
    }
    assert.equal(plan.status, unresolved ? 'conditional' : 'reachable', target.id)
    assert.ok(target.routes?.some((route) => route.every(accepts)) ?? true, target.id)
    for (const step of plan.choices) {
      const next = nodes.get(plan.path[step.visit + 1])!
      assert.equal(step.choice, next.pick ? next.id : step.menu)
    }
  }
})
