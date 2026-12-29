import assert from 'node:assert/strict'
import { test } from 'vitest'
import {
  applySaveImport,
  countOrbs,
  describeSave,
  isFreshSave,
  orbKeys,
  plannerClearKey,
  saveChanges,
  setOrbCount,
} from '@clannad/core/save'
import { createRecommendations } from '../../packages/web/src/planner-recommendations.ts'
import {
  getSteamAchievement,
  isAchievementUnlocked,
  projectSaveReview,
  toggleGoal,
} from '../../packages/web/src/steam-achievements.ts'
import { planner, unlocked } from './planner-fixture.ts'
import { data } from './planner-snapshot.ts'

const { isCompleted, recommendations, nextOrbs } = createRecommendations(data, planner)
const suggest = (progress: string[]) => recommendations(progress, {}, countOrbs(progress))
const visible = (id: string, progress: string[]) => isAchievementUnlocked(getSteamAchievement(id)!, progress)
function report(fields: Record<number, number>, engine: 'siglus' | 'reallive' = 'siglus') {
  return describeSave({ kind: 'global', engine, G: Object.assign(new Array<number>(1011).fill(0), fields) })
}

test('wish actions advance the twelve-orb plan and share only the spend', () => {
  const twelve = setOrbCount([...unlocked, ...[7, 8, 11, 14].map(plannerClearKey)], 12)
  const variants = ['nagisa_1330', 'nagisa_1360'].map((id) => data.targets.find((t) => t.id === id)!)
  assert.equal(suggest(twelve).items[0].id, variants[0].id)
  const observed = report({ 0: 11, 32: 1 }).import
  const imported = applySaveImport([], observed)
  for (const variant of variants) {
    const other = variants.find((v) => v !== variant)!
    const done = toggleGoal(twelve, variant.id)
    assert.ok(isCompleted(variant, done) && !isCompleted(other, done))
    assert.ok(done.includes('clear:32'))
    assert.equal(countOrbs(done), 11)
    assert.equal(suggest(done).items[0].kind, 'orb')
    const both = toggleGoal(done, other.id)
    assert.equal(countOrbs(both), 11)
    assert.deepEqual(toggleGoal(both, other.id), done)
    assert.deepEqual(toggleGoal(done, variant.id), twelve)
    assert.ok(!isCompleted(variant, imported))
    assert.deepEqual(toggleGoal(toggleGoal(imported, variant.id), variant.id), imported)
    assert.deepEqual(toggleGoal(applySaveImport(done, observed), variant.id), imported)
  }
})

const schoolClears = Object.fromEntries(data.campaignPolicy.schoolOrder.map((flag) => [flag, 1]))

test('stale School Life answers require a new archive after spending the wish', () => {
  for (const flag of [0, 1]) {
    const save = report({
      ...schoolClears,
      0: 12,
      7: 1,
      11: 1,
      14: 1,
      33: 1,
      10: 1,
      32: 1,
      55: flag,
      56: 0,
      1007: 2,
    }).import
    const progress = applySaveImport([], save)
    const school = save.schoolHistory
    assert.ok(school)
    const advice = recommendations(progress, school, countOrbs(progress))
    assert.equal(advice.mode, 'orbs')
    assert.deepEqual(
      advice.items.map((t) => t.id),
      ['nagisa_2010'],
    )
    assert.equal(nextOrbs(progress, school, 'after_story_1740')[0]?.id, 'nagisa_2010')
  }
})

test('reachable title states share replay eligibility but differ in Steam True Ending evidence', () => {
  const full = { ...schoolClears, 0: 13, 43: 1, 1007: 2 }
  for (const bit of [0, 1]) {
    const progress = applySaveImport(
      [],
      report({ ...full, 44: bit, 45: bit, 116: bit, 123: 13 + bit, 1007: 2 + bit }).import,
    )
    assert.equal(suggest(progress).mode, bit ? 'explore' : 'true')
    if (!bit) assert.equal(suggest(progress).items[0].id, 'after_story_1740')
    assert.ok(progress.includes('clear:43'))
    assert.equal(visible('ACH_TRUE_END', progress), Boolean(bit))
  }
  const real = report({ ...full, 116: 1 }, 'reallive').import
  const replay = applySaveImport([], real)
  assert.equal(visible('ACH_TRUE_END', replay), false)
  const manual = toggleGoal(replay, 'ACH_TRUE_END')
  assert.equal(suggest(replay).mode, 'true')
  assert.equal(suggest(applySaveImport(manual, real)).mode, 'explore')
  assert.ok(visible('ACH_TRUE_END', applySaveImport(manual, real)))
  assert.deepEqual(toggleGoal(manual, 'ACH_TRUE_END'), replay)
})

test('a blank file with retained sources needs reconciliation and discloses inferred achievements', () => {
  const file = report({})
  const first = 'ach:ACH_FIRST_LIGHT'
  const current = setOrbCount([...new Set([...unlocked, ...orbKeys, 'clear:32', first])], 13)
  const changes = saveChanges(current, undefined, file.import)
  const project = (...keys: string[]) => projectSaveReview(current, undefined, file.import, changes, new Set(keys))
  const { next, inferred } = project(first)
  assert.ok(isFreshSave(file))
  assert.equal(countOrbs(next), 0)
  assert.ok(next.includes('clear:32') && next.includes('clear:3') && !next.includes(first))
  assert.ok(inferred.has(first) && visible('ACH_FIRST_LIGHT', next))
  const advice = suggest(next)
  assert.ok(advice.mode === 'orbs' && advice.reconcile)
  const cleared = project(...changes.map((change) => change.key))
  assert.ok(!cleared.inferred.has(first) && !visible('ACH_FIRST_LIGHT', cleared.next))
})
