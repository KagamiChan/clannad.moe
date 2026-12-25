import assert from 'node:assert/strict'
import { test } from 'vitest'
import { buildOptionAttribution } from '@clannad/core/option-events'
import type { NeutralSection } from '@clannad/core/types'
import { localizeSection } from '../../packages/web/src/localize-guide.ts'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { generateSearchIndexes } from '../web/generate-search.ts'
import { guide } from './guide-fixture.ts'

test('permuting event marks and their bit vectors preserves attribution and all search documents', () => {
  const reversed = loadGuide((file) => {
    const raw = readGuideJson(file)
    if (file === 'manifest.json') (raw as typeof guide.manifest).assets!.eventMarks!.reverse()
    if (file.startsWith('sections/'))
      for (const { comment } of (raw as NeutralSection).nodes) {
        if (!comment) continue
        comment.events?.reverse()
        for (const group of comment.optionGroups) group.events.reverse()
      }
    return raw
  })
  const marks = (source: typeof guide) => {
    const id = 'public/apr-15'
    const section = localizeSection(source.sections.get(id)!, source.chunkValues('en', 'sections/' + id))
    return buildOptionAttribution(section, source.manifest.assets!.eventMarks!).eventMarksByNode
  }
  assert.deepEqual(marks(reversed).get('apr15_0040'), ['Basketball'])
  assert.deepEqual(marks(reversed), marks(guide))
  assert.deepEqual(generateSearchIndexes(reversed), generateSearchIndexes(guide))
})
