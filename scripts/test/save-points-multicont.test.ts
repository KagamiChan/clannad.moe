import assert from 'node:assert/strict'
import { test } from 'vitest'
import { checkpointAnswers } from '@clannad/core/path-planner'
import { initialState, forward } from '@clannad/core/planner-transition'
import type { PlannerNode, SavePoint, HistoryGate } from '@clannad/core/planner-types'
import { checkSaveTiming } from '../planner/generate-planner.ts'
import {
  activeSavePoints,
  alternativeRecoveryForStep,
  projectSavePointCard,
  resolveSavePointForMenu,
} from '../../packages/web/src/save-points.ts'
import { planner } from './planner-fixture.ts'
import { data } from './planner-snapshot.ts'

const start = 'apr24_0380'

// Borrow a legal prefix from a different plan. Keep the selected target,
// menu and answer fixed so neither the canonical tape nor labels can decide.
function resume(from: string, progress: string[] = [], completed: string[] = []) {
  const { path } = planner.plan(from, [])
  const current: Record<string, string | null> = {}
  assert.ok(path.includes(start))
  for (const id of path.slice(0, path.indexOf(start))) {
    const node = data.nodes.find((n) => n.id === id)!
    if (node.pick) current[node.pick[0]] = node.pick[1]
    if (node.seen) current[id] = id
  }
  for (const key of Object.keys(data.questions)) if (planner.canHaveHistory(key, start)) current[key] ??= null
  const plan = planner.plan('fujibayashi_0680', progress, { start, current })
  const step = plan.choices[0]
  assert.equal(step.menu, start)
  const points = activeSavePoints(
    data,
    (id) => completed.includes(id),
    () => 'same',
    JSON.stringify,
    String,
    plan,
  )
  const recovery = alternativeRecoveryForStep(points, step)
  assert.deepEqual(alternativeRecoveryForStep(points, { ...step }), [])
  assert.ok(points.returns.some((p) => p.kind === 'return' && p.step === step && p.arms.length === 1))
  for (const arm of recovery)
    for (const dest of arm.destinations) {
      for (const reason of dest.prior)
        assert.ok(reason.alternatives.some((group) => group.every(([q, v]) => current[q] === v)))
    }
  return {
    reasons: recovery.flatMap((arm) =>
      arm.destinations.flatMap((d) => d.prior.flatMap((r) => r.alternatives.flat().map(([, v]) => v))),
    ),
    targets: step.fork!.alternatives.flatMap((a) => a.targets),
    displayed: recovery.flatMap((a) => a.destinations.map((d) => d.id)),
  }
}

test('one checkpoint admits two routes but excludes the conflicting earlier answer', () => {
  const both = resume('sunohara_0560')
  assert.deepEqual(both.targets, ['sunohara_0550', 'sunohara_0560', 'yukine_0590', 'yukine_0620'])
  assert.deepEqual(both.displayed, ['sunohara_0550', 'yukine_0590'])
  const exclusive = resume('gunfight_0760')
  assert.deepEqual(exclusive.targets, ['gunfight_0760'])
  assert.ok(exclusive.reasons.includes('apr23_0400'))
  assert.ok(!exclusive.reasons.includes('apr21_0060'))
})

test('persistent gates precede grouping and completion can expose the next feasible representative', () => {
  assert.deepEqual(resume('sunohara_0560', ['clear:9']).targets, ['sunohara_0570', 'yukine_0590', 'yukine_0620'])
  assert.deepEqual(resume('sunohara_0560', [], ['sunohara_0550', 'yukine_0590']).displayed, [
    'sunohara_0560',
    'yukine_0620',
  ])
  assert.deepEqual(resume('gunfight_0760', [], ['gunfight_0760']).displayed, [])
})

test('the Fujibayashi fork forgets the previous menu but retains the first-clear bit', () => {
  const start = 'fujibayashi_0200'
  for (const answer of ['fujibayashi_0170', 'fujibayashi_0180', 'fujibayashi_0190']) {
    const current = { fujibayashi_0160: answer }
    const alternatives = (progress: string[]) =>
      planner
        .plan('fujibayashi_0490', progress, { start, current })
        .choices[0].fork!.alternatives.flatMap((a) => a.targets)
    assert.deepEqual(alternatives([]), ['fujibayashi_0660', 'fujibayashi_0680'])
    assert.deepEqual(alternatives(['clear:4']), ['fujibayashi_0680'])
  }
})

test('recovery uses the strict prefix of this visit and intersects missing answers', () => {
  const menu: PlannerNode = { id: 'menu', section: 0, menu: true, edges: [], pick: ['q', 'first'], seen: true }
  const other: PlannerNode = { id: 'other', section: 0, edges: [], pick: ['q', 'second'] }
  const nodes = new Map([menu, other].map((n) => [n.id, n]))
  const path = ['menu', 'other', 'menu']
  const tests: SavePoint['tests'] = ['q', 'menu'].map((key, i) => ({
    gate: { kind: 'history', key, accepts: [i ? 'menu' : 'second'] },
    yes: 1,
    no: 0,
  }))
  for (const t of tests) assert.throws(() => checkSaveTiming(menu, [t]), /own menu write/)
  const read = (gate: HistoryGate, state: ReturnType<typeof initialState>) => state.current[gate.key]
  const { enter, permits } = forward(new Set(), read)
  const at = (visit: number) =>
    checkpointAnswers(
      nodes,
      path,
      visit,
      {},
      initialState(0, 0n),
      tests,
      read,
      (gate, state) => !!permits([gate], state, [], 'strict'),
    )
  const first = at(0),
    second = at(2)
  assert.deepEqual(first.answers, {})
  assert.deepEqual(first.wins, [false, true, false, false])
  assert.deepEqual(second.answers, { q: 'second', menu: 'menu' })
  assert.deepEqual(second.wins, [false, true, true, true])
  const inclusive = enter(menu, initialState(0, 0n, second.answers), [], 'strict')!
  assert.deepEqual(at(3).answers, inclusive.current)
  assert.notDeepEqual(at(3).wins, second.wins)
  assert.notDeepEqual(first.wins, second.wins)
  assert.notEqual(first.wins[2], first.wins[1] || first.wins[0])
})

test('a plan offers return copy only where no multi-arm reminder takes priority', () => {
  const points = activeSavePoints(data, () => false, String, JSON.stringify, String, planner.plan('tomoyo_0940', []))
  const point = resolveSavePointForMenu(points, 'apr21_0080')
  assert.ok(point && point.kind === 'return')
  const card = projectSavePointCard(point)
  assert.equal(card.arms.length, 1)
  assert.equal(card.heading, 'ui_save_return_heading')
  assert.equal(card.intro, 'ui_save_return_intro')
  assert.ok(points.size)
  for (const [menu, fork] of points) {
    assert.ok(points.returns.some((entry) => entry.menu === menu))
    assert.equal(resolveSavePointForMenu(points, menu), fork)
    assert.equal(projectSavePointCard(fork).heading, 'ui_save_heading')
  }
})
