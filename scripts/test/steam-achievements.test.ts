import assert from 'node:assert/strict'
import { test } from 'vitest'
import {
  STEAM_ACHIEVEMENTS,
  achievementKey,
  achievementTargetKey,
  isAchievementUnlocked,
  presentAchievement,
  unlockedAchievementCount,
} from '../../packages/web/src/steam-achievements.ts'
import { orbKeys } from '@clannad/core/save'
import { steamCatalogSchema } from '../planner/validate-fields.ts'
import { guide } from './guide-fixture.ts'
import { data } from './planner-snapshot.ts'

test('Steam catalog rejects broken order, duplicate names, invalid fields and missing translations', () => {
  assert.ok(steamCatalogSchema.safeParse(STEAM_ACHIEVEMENTS).success)
  for (const patch of [
    { flag: 102 },
    { id: 'ACH_FUKO' },
    { targetId: 'wrong' },
    { ja: { title: '', description: 'x' } },
  ]) {
    assert.equal(
      steamCatalogSchema.safeParse([{ ...STEAM_ACHIEVEMENTS[0], ...patch }, ...STEAM_ACHIEVEMENTS.slice(1)]).success,
      false,
    )
  }
})

test('Steam progress and localized titles agree with the graph without loading it on the home page', () => {
  assert.deepEqual(orbKeys, new Set(data.targets.filter((t) => t.kind === 'orb').map((t) => 'clear:' + t.flag)))
  const all: string[] = []
  for (const a of STEAM_ACHIEVEMENTS) {
    if (a.kind === 'all-achievements') continue
    if (a.kind === 'target') {
      const t = data.targets.find((item) => item.id === a.targetId)!
      const key = achievementTargetKey(a)
      if (key.startsWith('clear:')) {
        const source = data.clears[Number(key.slice(6))]
        assert.equal(source.split('_')[0], t.id.split('_')[0])
        assert.ok(isAchievementUnlocked(a, [key]))
      } else
        assert.equal(
          key,
          t.kind === 'achievement' || t.id === 'after_story_1740' ? achievementKey(a.id) : (t.eventKey ?? t.id),
        )
      all.push(key)
    } else all.push(achievementKey(a.id))
  }
  assert.equal(unlockedAchievementCount(all), 22)
  const marks = STEAM_ACHIEVEMENTS.filter((a) => a.kind !== 'all-achievements').map((a) => achievementKey(a.id))
  for (const key of marks) assert.equal(unlockedAchievementCount(marks.filter((k) => k !== key)), 20)
  for (const lang of ['zh-CN', 'en', 'ja'] as const) {
    for (const a of STEAM_ACHIEVEMENTS) {
      const view = presentAchievement(a, lang, [])
      assert.equal(view.title, guide.catalogs[lang === 'zh-CN' ? 'zh' : lang].achievements[a.id].title)
      assert.equal(view.description, guide.catalogs[lang === 'zh-CN' ? 'zh' : lang].achievements[a.id].description)
    }
  }
})

test('visiting cards alone does not unlock gamebook or Jet Saito achievements', () => {
  const book = STEAM_ACHIEVEMENTS.find((a) => a.id === 'ACH_GAMEBOOK')!
  assert.equal(isAchievementUnlocked(book, ['apr20_0360', 'apr20_0690', 'apr20_0780']), false)
  assert.equal(isAchievementUnlocked(book, ['ach:ACH_GAMEBOOK']), true)
  const jet = STEAM_ACHIEVEMENTS.find((a) => a.id === 'ACH_JET_SAITOU')!
  assert.equal(isAchievementUnlocked(jet, ['apr22_0870']), false)
  assert.equal(isAchievementUnlocked(jet, ['ach:ACH_JET_SAITOU']), true)
})

test('Steam unlocks distinguish spent Light Orbs, held totals and shared Fuko clears', () => {
  const unlocked = (id: string, ...keys: string[]) =>
    isAchievementUnlocked(
      STEAM_ACHIEVEMENTS.find((a) => a.id === id)!,
      keys,
    )
  for (const key of ['clear:2', 'fuuko_1700', 'fuuko_1860', 'fuuko_1870']) assert.ok(unlocked('ACH_FUKO', key))
  assert.ok(unlocked('ACH_FIRST_LIGHT', 'clear:3', 'clear:32'))
  assert.ok(!unlocked('ACH_FIRST_LIGHT', 'clear:1'))
  assert.ok(!unlocked('ACH_ALL_LIGHTS', ...orbKeys))
  const slots = Array.from({ length: 13 }, (_, i) => 'orb:' + (i + 1))
  assert.ok(!unlocked('ACH_ALL_LIGHTS', ...slots.slice(1)))
  assert.ok(unlocked('ACH_ALL_LIGHTS', ...slots))
})
