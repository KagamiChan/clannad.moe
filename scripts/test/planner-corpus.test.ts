import { variant, withoutPruning } from './planner-variant.ts'
import type { History } from '@clannad/core/planner-transition'
import assert from 'node:assert/strict'
import { test, inject } from 'vitest'
import { createPathPlanner, type RunHistory } from '@clannad/core/path-planner'
import { MAX_ORBS, PLANNER_CLEAR_FLAGS, plannerClearKey, setOrbCount } from '@clannad/core/save'
import { data } from './planner-snapshot.ts'
import { planner, unlocked } from './planner-fixture.ts'

const partition = inject('partition')
const inPartition = (_: unknown, index: number) => index % partition.count === partition.index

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

test('cached plans and recovery agree with uncached replay across the corpus and resumes', async () => {
  const reference = await variant(
    [
      'let budget = Infinity',
      `
      let budget = Infinity, replaying = false, work = 0
      function uncachedVisit(id, previous) {
        const remaining = budget
        replaying = true
        budget = Infinity
        const verified = solve(id, previous)
        budget = remaining
        replaying = false
        return verified
      }`,
    ],
    [
      'const result = explore(id, previous, frame)',
      `
      if (replaying && ++work > 1000 && id !== targetId && knownStart && !after && mode === 'strict' &&
          unreachable(targetId, skip, id, previous, keys, routes, forbidden)) {
        active = parent
        return
      }
      const result = explore(id, previous, frame)`,
    ],
    ['const base = (reverse', 'const base = !replaying && (reverse'],
    [/frame\.reads \|= mask\s+return/, 'frame.reads |= mask; return uncachedVisit(id, previous)'],
    ['return prepend(cached, state, missing)', 'return uncachedVisit(id, previous)'],
    ['const workspace: Workspace = new Map()', 'const workspace = undefined'],
    ['school ? undefined : remember', 'undefined'],
  )
  // Independent feasibility has no bounded overlay probes. Their step
  // counts depend on pruning, so compare the full overlay separately above.
  const exhaustive = await variant(
    withoutPruning,
    // Expose the exact join's persistent equality to the backward oracle.
    [
      'const required = recordedGates(current)',
      `
      const required = recordedGates(current)
      required.push({kind:'progress', matches:true, requirement:{kind:'orbs', exact:initial.orbs}})
      for (const flag of Object.keys(data.clears).map(Number)) {
        required.push({kind:'clear', flag, matches:Boolean(initial.clears & flagBit(flag))})
      }`,
    ],
    ['if (!first) {', "if (!first && knownStart) return blank('unavailable'); if (!first) {"],
    ['if (budget >= 0 && base)', 'if (false)'],
    [
      'const result = explore(id, previous, frame)',
      `
      if (id !== targetId && knownStart && !after && mode === 'strict' &&
          unreachable(targetId, skip, id, previous, keys, routes, forbidden)) {
        active = parent
        return
      }
      const result = explore(id, previous, frame)`,
    ],
  )
  const independent = exhaustive(data)
  const oracle = reference(data)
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
  const full = setOrbCount(PLANNER_CLEAR_FLAGS.map(plannerClearKey), MAX_ORBS)
  for (const { id } of data.targets.filter(inPartition)) {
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
