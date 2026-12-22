import type { StoredSection } from '@clannad/core/node-schema'
import { createRecommendations } from '../../packages/web/src/planner-recommendations.ts'
import { rankChoices } from '@clannad/core/planner-ranking'
import { activeSavePoints } from '../../packages/web/src/save-points.ts'
import assert from 'node:assert/strict'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { test } from 'vitest'
import { generateGraph, generatePlanner } from '../planner/generate-planner.ts'
import { createPathPlanner } from '@clannad/core/path-planner'
import { MAX_ORBS, plannerClearKey, setOrbCount, countOrbs } from '@clannad/core/save'
import { guide } from './guide-fixture.ts'
import { data } from './planner-snapshot.ts'
import { planner, unlocked, prerequisites, planWithPrerequisites } from './planner-fixture.ts'
import { variant } from './planner-variant.ts'

test('completion follows checked replay guards and isolates shared endings', () => {
  const changed = loadGuide((file) => {
    const raw = readGuideJson(file)
    if (file === 'save-bindings.json') {
      const replay = (raw as typeof guide.saves).clears.find((c) => c.kind === 'clear' && c.replay)!
      assert.equal(replay.flag, 43)
      replay.flag = 44
    }
    if (file.startsWith('sections/'))
      for (const node of (raw as StoredSection).nodes) {
        const guard = node.persistentGuard
        if (guard?.kind === 'flag' && guard.flag === 43) guard.flag = 44
      }
    return raw
  })
  const snapshot = generatePlanner(changed)
  const { isCompleted } = createRecommendations(snapshot, createPathPlanner(snapshot))
  const target = (id: string) => snapshot.targets.find((t) => t.id === id)!
  const replay = target('after_story_1740')
  assert.deepEqual(snapshot.completionKeys[replay.id], [plannerClearKey(44)])
  assert.ok(isCompleted(replay, [plannerClearKey(44)]))
  assert.ok(!isCompleted(replay, [plannerClearKey(43)]))
  assert.ok(!isCompleted(target('fuuko_1860'), [plannerClearKey(2), 'fuuko_1870']))
  assert.ok(isCompleted(target('fuuko_1870'), ['fuuko_1870']))
})

test('editorial preferences rank feasible paths and recommendations without changing completion or forks', () => {
  const preferred = [
    'apr14_0040',
    'apr15_0160',
    'apr18_0320',
    'apr19_0470',
    'apr20_0340',
    'apr22_0620',
    'apr23_0920',
    'apr23_1120',
    'misae_0050',
    'misae_0130',
    'kotomi_0270',
    'kotomi_0640',
    'nagisa_0310',
    'nagisa_0360',
    'nagisa_1140',
    'fujibayashi_0420',
  ]
  const explore = ['after_story_1860', 'fuuko_0850', 'tomoyo_0520', 'sunohara_0570']
  const schoolOrder = [13, 31, 3, 5, 4, 6, 30, 12, 9, 2, 15, 1]
  assert.deepEqual(data.preferences, { preferred, explore, schoolOrder })
  const changed = generatePlanner(
    loadGuide((file) =>
      file === 'planner-preferences.json'
        ? {
            preferred: preferred
              .map((id) => {
                const menu = data.nodes.find((n) => n.id === id)!.pick![0]
                return data.questions[menu].find((answer) => answer !== id)!
              })
              .reverse(),
            explore: [...explore].reverse(),
            schoolOrder: [...schoolOrder].reverse(),
          }
        : readGuideJson(file),
    ),
  )
  const other = createPathPlanner(changed)
  const normal = createRecommendations(data, planner)
  const reversed = createRecommendations(changed, other)
  function recommend(model: typeof normal, progress: string[]) {
    const { mode, left, items } = model.recommendations(progress, {}, countOrbs(progress))
    return [mode, left, ...items.map((item) => item.id)]
  }
  assert.deepEqual(recommend(normal, []), ['school', 12, 'misae_0140', 'tomoyo_0930', 'tomoyo_0940'])
  assert.deepEqual(recommend(reversed, []), ['school', 12, 'nagisa_2010', 'nagisa_1690', 'fuuko_1700'])
  const full = setOrbCount(unlocked, MAX_ORBS)
  const done = [...full, 'clear:43']
  for (const model of [normal, reversed]) {
    assert.deepEqual(recommend(model, setOrbCount(unlocked, MAX_ORBS - 1)), [
      'orbs',
      1,
      'after_story_0560',
      'after_story_0630',
      'after_story_0970',
    ])
    assert.deepEqual(recommend(model, full), ['true', 0, 'after_story_1740'])
  }
  assert.deepEqual(recommend(normal, done), ['explore', 0, ...explore.slice(0, 3)])
  assert.deepEqual(recommend(normal, [...done, 'Master']), ['explore', 0, explore[0], explore[2], explore[3]])
  assert.deepEqual(recommend(reversed, done), ['explore', 0, ...explore.slice(1).reverse()])
  assert.deepEqual(changed.forks, data.forks)
  assert.deepEqual(changed.savePoints, data.savePoints)
  assert.deepEqual(changed.targets, generateGraph(guide).graph.targets)
  assert.deepEqual(changed.clears, data.clears)
  let reranked = false
  for (const target of data.targets) {
    const { progress, school } = prerequisites(target.id)
    const a = planWithPrerequisites(target.id)
    const b = other.plan(target.id, progress, { school })
    assert.equal(b.status, a.status, target.id)
    assert.deepEqual(reversed.completionKeys(target), normal.completionKeys(target))
    if (a.path.includes('apr14_0040') && b.path.includes('apr14_0030')) reranked = true
  }
  assert.ok(reranked)
})

test('preferred answers rank every occurrence of a shared question', () => {
  const nodes = new Map(data.nodes.map((node) => [node.id, node]))
  const order = planner.playOrder()
  for (const [original, alias] of [
    ['apr26_0240', 'gunfight_0310'],
    ['apr26_0250', 'gunfight_0320'],
  ]) {
    for (const choice of [original, alias]) {
      const ranked = rankChoices(nodes, order, false, 'normal', [choice])
      assert.equal(ranked.get('apr26_0230')?.[0].to, original)
      assert.equal(ranked.get('gunfight_0300')?.[0].to, alias)
    }
  }
})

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

test('feasibleOrb and nextOrbs match full plan() feasibility across progress states', () => {
  const { feasibleOrb, nextOrbs, orbTargets } = createRecommendations(data, planner)
  const expectedFeasible = (id: string, progress: string[]) => {
    const plan = planner.plan(id, progress, { school: {} })
    return plan.status !== 'unavailable' && plan.missing.every((gate) => gate.kind === 'history')
  }
  const allExceptTwo = orbTargets
    .filter(
      (item) =>
        item.flag !== undefined && !['after_story_0630', 'after_story_1830', 'after_story_1840'].includes(item.id),
    )
    .map((item) => plannerClearKey(item.flag!))
  const states = [
    [],
    unlocked,
    setOrbCount(unlocked, 6),
    setOrbCount(unlocked, MAX_ORBS - 1),
    [...new Set([...unlocked, ...allExceptTwo])],
  ]
  for (const progress of states) {
    for (const item of orbTargets) {
      assert.equal(feasibleOrb(item, progress, {}), expectedFeasible(item.id, progress), item.id)
    }
    const expected = orbTargets
      .filter((item) => item.flag !== undefined && !progress.includes(plannerClearKey(item.flag)))
      .filter((item) => expectedFeasible(item.id, progress))
      .slice(0, 3)
    const wish = planner.wishForFuko(progress)
    if (!expected.length && wish) expected.push(wish)
    assert.deepEqual(
      nextOrbs(progress, {}).map((item) => item.id),
      expected.map((item) => item.id),
    )
  }
})

test('nextOrbs stops checking orbs after finding 3 matches and skips trailing blocked orbs', () => {
  const checked: string[] = []
  const trackedPlanner = {
    ...planner,
    feasible: (...args: Parameters<typeof planner.feasible>) => {
      checked.push(args[0])
      return planner.feasible(...args)
    },
  }
  const { nextOrbs, orbTargets } = createRecommendations(data, trackedPlanner)
  const items = nextOrbs(unlocked, {})
  assert.deepEqual(
    items.map((item) => item.id),
    ['after_story_0630', 'after_story_0970', 'after_story_1760'],
  )
  assert.equal(checked.at(-1), 'after_story_1760')
  assert.ok(!checked.includes('after_story_1830'))
  assert.ok(!checked.includes('after_story_1840'))
  assert.ok(checked.length < orbTargets.length)
})

test("feasibleOrb rejects clear-blocked orbs without invoking run('all') while plan() and resume() still report full blockers", async () => {
  const withoutAll = (
    await variant([
      "const attempt = mode === 'strict' ? solve : mode === 'history' ? withHistory : solver(mode)",
      "if (mode === 'all') throw new Error('unexpected run(all)'); const attempt = mode === 'strict' ? solve : mode === 'history' ? withHistory : solver(mode)",
    ])
  )(data)
  const { feasibleOrb, orbTargets } = createRecommendations(data, withoutAll)
  for (const id of ['after_story_1830', 'after_story_1840']) {
    const item = orbTargets.find((target) => target.id === id)!
    assert.equal(feasibleOrb(item, unlocked, {}), false, id)
    assert.equal(withoutAll.feasible(id, unlocked, {}), false, id)
    const full = planner.plan(id, unlocked, {})
    const resumed = planner.resume(id, unlocked, {})
    assert.equal(full.status, 'blocked', id)
    assert.equal(resumed.status, 'blocked', id)
    assert.ok(
      full.missing.some((gate) => gate.kind === 'clear' && gate.flag === 32),
      id,
    )
    assert.deepEqual(resumed.missing, full.missing, id)
  }
})
