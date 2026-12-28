import assert from 'node:assert/strict'
import { test } from 'vitest'
import { activeSavePoints, alternativeRecoveryForStep } from '../../packages/web/src/save-points.ts'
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
