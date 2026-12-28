import assert from 'node:assert/strict'
import { test } from 'vitest'
import { readGuideJson } from '../planner/guide-loader.ts'
import { guide, rejectGuide } from './guide-fixture.ts'

test('safe tag slots follow source ownership across locales', () => {
  const file = 'locales/ja/sections/nagisa.json'
  const chunk = readGuideJson(file) as { values: Record<string, string> }
  const a = 'node.nagisa_1330.safeTag'
  const b = 'node.nagisa_1360.safeTag'
  const original = chunk.values[a]
  chunk.values[a] = chunk.values[b]
  rejectGuide(file, chunk, /Inconsistent safeTag slot/)
  chunk.values[a] = original + '{extra}'
  rejectGuide(file, chunk, /safeTag/)
})

test('orb tags resolve the whole comparison from the localized bound template', () => {
  for (const [id, slot, count] of [
    ['after_story_0590', 'minimum', 11],
    ['after_story_1740', 'exact', 13],
  ] as const) {
    assert.deepEqual(guide.safeTags['node.' + id + '.safeTag'], { slot, count })
    for (const lang of ['zh', 'en', 'ja']) {
      const pattern = guide.chunkValues(lang, 'core')['safeTag.' + slot]
      assert.equal(guide.buildNodeIndex(lang)[id].endingMeta?.safeTag, pattern.replace('{count}', String(count)))
    }
  }
})
