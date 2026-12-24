import { activeSavePoints } from '../../packages/web/src/save-points.ts'
import assert from 'node:assert/strict'
import { loadGuide } from '../planner/guide-loader.ts'
import { test } from 'vitest'
import { generatePlanner } from '../planner/generate-planner.ts'
import { createPathPlanner } from '@clannad/core/path-planner'
import { data } from './planner-snapshot.ts'
import { planner, prerequisites, planWithPrerequisites } from './planner-fixture.ts'

test('rewind excludes impossible skips even when the suffix reads the answer', () => {
  const history = { start: 'apr18_0290', current: { apr15_0020: 'apr15_0040' } }
  assert.deepEqual(planner.rewind('fujibayashi_0490', [], history), {
    kind: 'history',
    key: 'apr15_0020',
    school: false,
    accepts: ['apr15_0030'],
  })
})

test('rewind and save points follow play order under node and edge permutations', () => {
  const fixture = loadGuide()
  for (const section of fixture.sections.values()) {
    section.nodes.reverse()
    section.edges.reverse()
  }
  const reversed = generatePlanner(fixture)
  const other = createPathPlanner(reversed)
  assert.deepEqual([...other.playOrder()], [...planner.playOrder()])
  const shuffled = createPathPlanner({
    ...reversed,
    nodes: reversed.nodes.map((node) => ({ ...node, edges: [...node.edges].reverse() })),
  })
  assert.deepEqual([...shuffled.playOrder()], [...planner.playOrder()])
  assert.equal(planner.canHaveHistory('apr17_0420', 'apr17_0540'), false)
  assert.equal(planner.canHaveHistory('apr17_0540', 'apr17_0420'), false)
  const siblings = { start: 'apr18_0290', current: { apr17_0420: 'apr17_0440', apr17_0540: null } }
  for (const [target, key, answer] of [
    ['misae_0140', 'apr17_0540', 'apr17_0550'],
    ['fuuko_1700', 'apr17_0420', 'apr17_0440'],
  ]) {
    const gate = planner.rewind(target, [], siblings)
    assert.deepEqual(gate, { kind: 'history', key, school: false, accepts: [answer] })
    assert.deepEqual(other.rewind(target, [], siblings), gate)
    assert.deepEqual(shuffled.rewind(target, [], siblings), gate)
  }
  const history = { start: 'apr22_0850', current: { apr22_0500: 'apr22_0510', apr22_0600: 'apr22_0620' } }
  const rewind = planner.rewind('apr22_0870', [], history)
  assert.equal(rewind?.key, 'apr22_0500')
  assert.deepEqual(rewind?.accepts, ['apr22_0520'])
  assert.deepEqual(other.rewind('apr22_0870', [], history), rewind)

  function points(graph: typeof data, source: Parameters<typeof activeSavePoints>[5]) {
    return activeSavePoints(graph, () => false, String, JSON.stringify, String, source, true)
  }
  assert.deepEqual(points(reversed, other.requirements([])), points(data, planner.requirements([])))
  const checked = new Set<string>()
  const targets = new Set(data.savePoints.flatMap((point) => point.arms.flatMap((arm) => arm.targets)))
  for (const id of targets) {
    const { progress, school } = prerequisites(id)
    const plan = planWithPrerequisites(id)
    const active = points(data, plan)
    const permuted = points(reversed, other.plan(id, progress, { school }))
    assert.deepEqual(permuted, active, id)
    assert.deepEqual(permuted.returns, active.returns, id)
    for (const point of active.returns)
      for (const dest of point.arms[0].destinations) {
        const choices = dest.prior.flatMap((reason) =>
          reason.alternatives.length === 1 ? reason.alternatives[0].map(([, choice]) => choice) : [],
        )
        const offsets = choices.map((c) => plan.path.indexOf(c)).filter((i) => i >= 0)
        assert.deepEqual(
          offsets,
          [...offsets].sort((a, b) => a - b),
          id + '/' + point.menu,
        )
        if (point.menu === 'apr24_0380' && id.startsWith('yukine_')) {
          assert.deepEqual(
            choices.filter((c) => c.startsWith('apr22_')),
            ['apr22_0510', 'apr22_0620'],
          )
          checked.add(id)
        }
        if (point.menu === 'apr23_1100' && id.startsWith('sunohara_')) {
          assert.deepEqual(
            choices.filter((c) => c.startsWith('apr21_')),
            ['apr21_0090', 'apr21_0250', 'apr21_0490'],
          )
          checked.add(id)
        }
      }
  }
  assert.deepEqual([...checked].sort(), [
    'sunohara_0550',
    'sunohara_0560',
    'sunohara_0570',
    'yukine_0590',
    'yukine_0620',
  ])
})
