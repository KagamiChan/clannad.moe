import { createRecommendations } from '../../packages/web/src/planner-recommendations.ts'
import { rankChoices } from '@clannad/core/planner-ranking'
import assert from 'node:assert/strict'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { test } from 'vitest'
import { generateGraph } from '../planner/generate-planner.ts'
import { createPathPlanner } from '@clannad/core/path-planner'
import { MAX_ORBS, plannerClearKey, setOrbCount, countOrbs } from '@clannad/core/save'
import { data } from './planner-snapshot.ts'
import { planner, unlocked, prerequisites, planWithPrerequisites } from './planner-fixture.ts'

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
  assert.deepEqual(data.preferences, { preferred, explore })
  assert.deepEqual(data.campaignPolicy.schoolOrder, schoolOrder)
  const mutated = loadGuide((file) =>
    file === 'planner-preferences.json'
      ? {
          preferred: preferred
            .map((id) => {
              const menu = data.nodes.find((n) => n.id === id)!.pick![0]
              return data.questions[menu].find((answer) => answer !== id)!
            })
            .reverse(),
          explore: [...explore].reverse(),
          schoolOrder,
          afterOrbOrder: data.campaignPolicy.afterOrbOrder,
        }
      : readGuideJson(file),
  )
  const changed = { ...data, preferences: mutated.preferences }
  const other = createPathPlanner(changed)
  const normal = createRecommendations(data, planner)
  const reversed = createRecommendations(changed, other)
  function recommend(model: typeof normal, progress: string[]) {
    const { mode, left, items } = model.recommendations(progress, {}, countOrbs(progress))
    return [mode, left, ...items.map((item) => item.id)]
  }
  assert.deepEqual(recommend(normal, []), ['school', 12, 'misae_0140', 'tomoyo_0930', 'tomoyo_0940'])
  assert.deepEqual(recommend(reversed, []), recommend(normal, []))
  const full = setOrbCount(unlocked, MAX_ORBS)
  const done = [...full, 'clear:43', 'ach:ACH_TRUE_END']
  for (const model of [normal, reversed]) {
    assert.deepEqual(recommend(model, setOrbCount(unlocked, MAX_ORBS - 1)), [
      'orbs',
      1,
      'after_story_0630',
      'after_story_0970',
      'after_story_1760',
    ])
    assert.deepEqual(recommend(model, full), ['true', 0, 'after_story_1740'])
  }
  assert.deepEqual(recommend(normal, done), ['explore', 0, ...explore.slice(0, 3)])
  assert.deepEqual(recommend(normal, [...done, 'Master']), ['explore', 0, explore[0], explore[2], explore[3]])
  assert.deepEqual(recommend(reversed, done), ['explore', 0, ...explore.slice(1).reverse()])
  assert.deepEqual(changed.forks, data.forks)
  assert.deepEqual(changed.savePoints, data.savePoints)
  assert.deepEqual(changed.targets, JSON.parse(JSON.stringify(generateGraph(mutated).graph.targets)))
  assert.deepEqual(changed.clears, data.clears)
  for (const target of data.targets) {
    assert.deepEqual(reversed.completionKeys(target), normal.completionKeys(target))
  }
  const sampleTargets = [...explore, 'after_story_1740', 'misae_0140', 'nagisa_2010']
  let reranked = false
  for (const id of sampleTargets) {
    const { progress, school } = prerequisites(id)
    const a = planWithPrerequisites(id)
    const b = other.plan(id, progress, { school })
    assert.equal(b.status, a.status, id)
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
    const feasibleById = new Map<string, boolean>()
    const cachedExpectedFeasible = (id: string) => {
      let result = feasibleById.get(id)
      if (result === undefined) {
        result = expectedFeasible(id, progress)
        feasibleById.set(id, result)
      }
      return result
    }
    for (const item of orbTargets) {
      assert.equal(feasibleOrb(item, progress, {}), cachedExpectedFeasible(item.id), item.id)
    }
    const expected = [...data.campaignPolicy.schoolOrder, ...data.campaignPolicy.afterOrbOrder]
      .flatMap((flag) => orbTargets.filter((item) => item.flag === flag))
      .filter((item) => item.flag !== undefined && !progress.includes(plannerClearKey(item.flag)))
      .filter((item) => cachedExpectedFeasible(item.id))
      .slice(0, 3)
    if (!expected.length && planner.needsWish(progress) && cachedExpectedFeasible(data.campaignPolicy.wish))
      expected.push(data.targets.find((t) => t.id === data.campaignPolicy.wish)!)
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

test("feasibleOrb rejects clear-blocked orbs without invoking run('all') while plan() and resume() still report full blockers", () => {
  const withoutAll = createPathPlanner(data, 'normal', {
    onRunMode(mode) {
      if (mode === 'all') throw new Error('unexpected run(all)')
    },
  })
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

test('nextOrbs and recommendations only suggest Fuko wish when feasible and never as a self-pivot', () => {
  const { nextOrbs, recommendations } = createRecommendations(data, planner)
  const schoolClears = data.campaignPolicy.schoolOrder.map(plannerClearKey)
  const afterWithoutWish = [7, 8, 11, 14].map(plannerClearKey)

  const zeroOrbAfter = setOrbCount([...schoolClears, ...afterWithoutWish], 0)
  assert.deepEqual(nextOrbs(zeroOrbAfter, {}), [])
  const zeroOrbAdvice = recommendations(zeroOrbAfter, {}, countOrbs(zeroOrbAfter))
  assert.equal(zeroOrbAdvice.mode, 'orbs')
  assert.equal(zeroOrbAdvice.reconcile, false)
  assert.deepEqual(zeroOrbAdvice.items, [])

  for (const orbs of [7, 8]) {
    const missingFuko = setOrbCount([...schoolClears.filter((key) => key !== 'clear:2'), ...afterWithoutWish], orbs)
    assert.deepEqual(nextOrbs(missingFuko, {}), [])
  }

  const feasibleWish = setOrbCount([...schoolClears, ...afterWithoutWish], 12)
  assert.deepEqual(
    nextOrbs(feasibleWish, {}).map((item) => item.id),
    ['nagisa_1330'],
  )
  assert.deepEqual(nextOrbs(feasibleWish, {}, 'nagisa_1330'), [])
})
