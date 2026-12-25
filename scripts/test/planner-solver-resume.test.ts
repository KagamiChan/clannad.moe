import type { History } from '@clannad/core/planner-transition'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { createPathPlanner } from '@clannad/core/path-planner'
import type { PlannerGraph, PlannerNode } from '@clannad/core/planner-types'
import { data } from './planner-snapshot.ts'
import { planner, fixture } from './planner-fixture.ts'

const uncached = (graph: PlannerGraph) =>
  createPathPlanner(graph, 'normal', { disablePruning: true, disableMemo: true, disableWitnessCache: true })
const accepts = (key: string, ...values: string[]) => ({ kind: 'history' as const, key, accepts: values })
const endNode: PlannerNode = { id: 'end', section: 0, edges: [] }

test('a recovery witness reaches the resume node before applying its updates', () => {
  const y = accepts('Y', 'Y')
  const k = { kind: 'history' as const, key: 'K', accepts: [null] }
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'Y' }, { to: 'K' }] },
    { id: 'Y', section: 0, seen: true, edges: [{ to: 'K' }] },
    { id: 'K', section: 0, menu: true, seen: true, gates: [y, k], edges: [{ to: 'end' }] },
    endNode,
  ])
  const game = createPathPlanner(graph)
  const history = { start: 'K' }
  const plan = game.plan('end', [], history)
  assert.equal(plan.status, 'blocked')
  assert.deepEqual(plan.missing, [k])
  assert.equal(game.canRecordHistory(y, 'Y', history.start, [], history), true)
  assert.equal(game.canSkipHistory(y, history.start, [], history), false)
  assert.equal(game.canSkipHistory(k, history.start, [], history), false)

  const [first, resume] = game.recoveryQuestions({ ...plan, missing: [y, k] }, 'end', [], history)
  assert.deepEqual(first.options, ['Y'])
  assert.equal(resume.key, 'K')
  assert.equal(resume.skip, false)
  assert.deepEqual(resume.accepts, [])
  assert.deepEqual(resume.options, [])
  assert.deepEqual(resume, uncached(graph).recoveryQuestions(plan, 'end', [], history)[0])
})

test('recoveryQuestions filters accepts by full-run feasibility and clears required when empty', () => {
  // M=A reaches resume node R (via M2=C), M=B reaches R (via M2=D).
  // Downstream of R, gate1 accepts M in {A, B}, while gate2 requires M2=D,
  // making M=A reachable to R yet infeasible for reaching end.
  const graph = fixture([
    { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    { id: 'A', section: 0, pick: ['M1', 'A'], edges: [{ to: 'C' }] },
    { id: 'B', section: 0, pick: ['M1', 'B'], edges: [{ to: 'D' }] },
    { id: 'C', section: 0, pick: ['M2', 'C'], edges: [{ to: 'R' }] },
    { id: 'D', section: 0, pick: ['M2', 'D'], edges: [{ to: 'R' }] },
    {
      id: 'R',
      section: 0,
      edges: [{ to: 'gate', gates: [accepts('M1', 'A', 'B')] }],
    },
    {
      id: 'gate',
      section: 0,
      edges: [{ to: 'end', gates: [accepts('M2', 'D')] }],
    },
    endNode,
  ])
  graph.questions = { M1: ['A', 'B'], M2: ['C', 'D'] }

  const game = createPathPlanner(graph)
  const history = { start: 'R' }
  const plan = game.plan('end', [], history)
  assert.equal(plan.status, 'blocked')

  const questions = game.recoveryQuestions(plan, 'end', [], history)
  assert.deepEqual(questions, uncached(graph).recoveryQuestions(plan, 'end', [], history))
  const m1 = questions.find((q) => q.key === 'M1')
  assert.ok(m1)
  assert.deepEqual(m1.options, ['A', 'B'])
  assert.deepEqual(m1.accepts, ['B'])
  assert.equal(m1.required, true)
  assert.equal(game.plan('end', [], { ...history, current: { M1: 'A' } }).status, 'unavailable')
  assert.notEqual(game.plan('end', [], { ...history, current: { M1: 'B' } }).status, 'unavailable')

  // When a synthetic gate has no feasible accepted answers, accepts is empty and required is false.
  const [empty] = game.recoveryQuestions({ ...plan, missing: [accepts('M1', 'A')] }, 'end', [], history)
  assert.deepEqual(empty.accepts, [])
  assert.equal(empty.required, false)
  assert.deepEqual(
    empty,
    uncached(graph).recoveryQuestions({ ...plan, missing: [accepts('M1', 'A')] }, 'end', [], history)[0],
  )
})

test('shared questions rewind at their route occurrence and preserve earlier choices', () => {
  const start = 'kappei_0180'
  const prefix = { apr24_0660: 'apr24_0670', kappei_0050: 'kappei_0060' }
  const site = planner.activeSite('apr25_0210', start)
  assert.equal(site, 'kappei_0120')
  assert.equal(
    planner.rewind('kappei_0270', [], { start, current: { ...prefix, apr25_0210: null } })?.key,
    'apr25_0210',
  )
  const current = { apr21_0310: 'apr21_0320', apr22_0760: 'apr22_0770', ...prefix, apr25_0210: 'apr25_0220' }
  const gate = planner.rewind('kappei_0270', [], { start, current })
  assert.equal(gate?.key, 'apr25_0210')
  assert.deepEqual(gate.accepts, ['apr25_0230', 'apr25_0240', 'apr25_0250'])
  assert.deepEqual(
    gate.accepts.map((id) => planner.siteChoice(site, id!)),
    ['kappei_0140', 'kappei_0150', 'kappei_0160'],
  )
  const gun = { start: 'gunfight_0660', current: { apr26_0230: null, gunfight_0630: 'gunfight_0650' } }
  const conflict = planner.rewind('gunfight_0760', [], gun)
  assert.equal(conflict?.key, 'apr26_0230')
  const menu = planner.activeSite(conflict.key, gun.start)
  assert.equal(menu, 'gunfight_0300')
  assert.deepEqual(
    conflict.accepts.map((id) => planner.siteChoice(menu, id!)),
    ['gunfight_0310', 'gunfight_0320'],
  )
})

test('observation parents are branching non-menu cards', () => {
  const nodes = new Map(data.nodes.map((n) => [n.id, n]))
  const keys = new Set([...Object.keys(data.questions), ...data.nodes.filter((n) => n.seen).map((n) => n.id)])
  for (const key of keys) {
    const parent = planner.observationParent(key)
    if (!parent) continue
    const card = nodes.get(parent)!
    assert.ok(!card.menu && !card.pick && card.edges.length > 1 && card.edges.some((e) => e.to === key), key)
  }
})

test('a skipped child rewinds to the decision that exposes it', () => {
  const run = { start: 'apr18_0260', current: { apr15_0140: null } }
  const gate = planner.rewind('tomoyo_0950', [], run)
  assert.deepEqual(gate?.before, ['apr15_0120'])
  assert.deepEqual(gate?.accepts, ['apr15_0160'])
  assert.equal(
    planner.resume('tomoyo_0950', [], { ...run, current: { apr15_0110: 'apr15_0130', apr15_0140: 'apr15_0160' } })
      .status,
    'unavailable',
  )
})

test('the cat changes the offered menu without requiring the combo detour', () => {
  for (const start of ['tomoyo_0010', 'tomoyo_0490']) {
    const target = 'tomoyo_0950'
    const plan = planner.plan(target, [], { start })
    const questions = planner.recoveryQuestions(plan, target, [], { start })
    assert.deepEqual(
      questions.map((q) => [q.key, q.required, q.skip, q.options]),
      [['apr20_0810', false, true, ['apr20_0810']]],
    )
    for (const event of [null, 'apr20_0810'])
      for (const progress of [[], ['clear:13'], ['clear:13', 'clear:31'], ['clear:3']]) {
        const run = { start, current: { apr20_0810: event } }
        const result = planner.plan(target, progress, run)
        assert.equal(result.path.at(-1), target)
        assert.ok(result.path.includes('tomoyo_0510'))
        assert.equal(result.path.includes('tomoyo_0870'), event !== null)
        assert.equal(result.path.includes('tomoyo_0940'), !progress.includes('clear:3'))
      }
  }
})

test('convergent retry menus recommend the direct exit and never mark the loop free', () => {
  for (const target of ['kotomi_0950', 'apr23_0560']) {
    const step = planner.plan(target, []).choices.find((c) => c.menu === 'apr18_0420')
    assert.equal(step?.choice, 'apr18_0440')
    assert.equal(step.kind, 'recommended')
    assert.deepEqual(step.free, [])
  }
})

test('the April 21 orb resume infers the skipped late lunch', () => {
  const history = { start: 'apr21_0590' }
  const target = 'tomoyo_0940'
  const result = planner.resume(target, [], history)
  assert.equal(result.status, 'blocked')
  assert.ok(!result.missing.some((g) => g.kind === 'history' && g.key === 'apr21_0050'))
  assert.deepEqual(result, planner.resume(target, [], { ...history, current: { apr21_0050: null } }))
})

test('a skipped conditional menu rewinds past the merge to the enabling answer', () => {
  const run = { start: 'apr18_0290', current: { apr18_0050: null } }
  const gate = planner.rewind('tomoyo_0950', [], run)
  assert.deepEqual(gate?.before, ['apr17_0120'])
  assert.deepEqual(gate?.accepts, ['apr18_0060'])
})

test('Fuko’s second good ending verifies the hallway call even when the prank proves it', () => {
  const target = 'fuuko_1870'
  const current = { apr24_0780: 'apr24_0800' }
  const plan = planner.plan(target, [], { start: 'fuuko_0190', current })
  assert.ok(plan.inferred?.some(([key, value]) => key === 'apr23_0930' && value === 'apr23_0940'))
  const later = { start: 'fuuko_0220', current: { ...current, apr23_0930: 'apr23_0950' } }
  assert.deepEqual(planner.resume(target, [], later).missing, [accepts('apr24_0200', 'apr24_0210')])
  assert.equal(
    planner.resume(target, [], { ...later, current: { ...later.current, apr24_0200: 'apr24_0220' } }).status,
    'unavailable',
  )
})

function schoolObservationPlan(school: History) {
  const observed = (key: string, value: string | null) => ({
    kind: 'history' as const,
    school: true,
    key,
    accepts: [value],
  })
  const a = 'nagisa_1250'
  const b = 'nagisa_1280'
  const graph = fixture([
    { id: 'X', section: 0, edges: [] },
    {
      id: 'after',
      section: 1,
      edges: [
        { to: 'seen', gates: [observed(a, a)] },
        { to: 'seen', gates: [observed(b, b)] },
        { to: 'skipped', gates: [observed(a, null), observed(b, null)] },
      ],
    },
    { id: 'seen', section: 1, edges: [{ to: 'end' }] },
    { id: 'skipped', section: 1, edges: [{ to: 'end' }] },
    { ...endNode, section: 1 },
  ])
  return createPathPlanner({ ...graph, transfers: data.transfers }).plan('end', [], { school })
}

test('the last School Life gate cannot select an observation incompatible with the transferred run', () => {
  const plan = schoolObservationPlan({ nagisa_0110: 'nagisa_0120', nagisa_1280: null })
  assert.deepEqual(plan.path, ['after', 'skipped', 'end'])
})

test('a recorded absence excludes one arm without blocking equivalent School Life continuations', () => {
  const plan = schoolObservationPlan({ nagisa_1280: null })
  assert.equal(plan.status, 'reachable')
  assert.deepEqual(plan.missing, [])
})
