import assert from 'node:assert/strict'
import { test } from 'vitest'
import { formatEndingSpec } from '@clannad/core/ending-spec'
import { choiceParents } from '@clannad/core/menu-table'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { buildNodeIndex, guide, menuTable, readLocale, sections } from './guide-fixture.ts'

test('every endingMeta node formats to non-empty localized text with valid ref segments across zh, en, and ja', () => {
  const parents = choiceParents(menuTable)
  const conditionParents = new Map<string, string>()
  for (const section of sections) {
    const byId = new Map(section.nodes.map((node) => [node.id, node]))
    for (const edge of section.edges) {
      if (byId.get(edge.from)?.kind === 'condition') conditionParents.set(edge.to, edge.from)
    }
  }

  const endings = sections.flatMap((section) =>
    section.nodes.filter((node) => node.endingMeta).map((node) => ({ sectionId: section.sectionId, node })),
  )
  assert.equal(endings.length, 51)

  for (const lang of searchLocales) {
    const index = buildNodeIndex(lang)
    const core = readLocale(lang, 'core.json').values
    const nodeIndex = new Map(
      Object.entries(index).map(([id, entry]) => [
        id,
        { sectionId: entry.sectionId, text: entry.text, parentId: parents.get(id) ?? conditionParents.get(id) },
      ]),
    )
    for (const { node } of endings) {
      const formatted = formatEndingSpec(node.endingMeta!.endingSpec, lang, nodeIndex, core)
      assert.ok(formatted.text.trim().length > 0, `Blank ${lang} ending summary for ${node.id}`)
      assert.ok(
        !formatted.text.includes('{0}'),
        `Unreplaced placeholder in ${lang} summary for ${node.id}: ${formatted.text}`,
      )
      assert.ok(
        formatted.segments.some((segment) => segment.kind === 'ref'),
        `Expected at least one structured link segment in ${lang} summary for ${node.id}`,
      )
      for (const segment of formatted.segments) {
        if (segment.kind === 'ref' && segment.ref.kind === 'node') {
          assert.ok(
            index[segment.ref.nodeId],
            `Unknown node ref ${segment.ref.nodeId} in ${lang} summary for ${node.id}`,
          )
        }
      }
    }
  }
})

test('after_story_1740 replayBranch renders both first-clear and replay choices with interactive node refs', () => {
  const afterStory = guide.sections.get('after-story')!
  const trueEnd = afterStory.nodes.find((n) => n.id === 'after_story_1740')!
  assert.ok(trueEnd.endingMeta)
  for (const lang of searchLocales) {
    const index = buildNodeIndex(lang)
    const entry = index['after_story_1740']
    assert.ok(entry?.endingMeta)
    assert.ok(entry.endingMeta.guideNote.length > 0)
    const nodeRefs = (entry.endingMeta.guideNoteSegments ?? [])
      .filter((s) => s.kind === 'ref' && s.ref.kind === 'node')
      .map((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? s.ref.nodeId : ''))
    assert.ok(nodeRefs.includes('after_story_1730'), `${lang} missing after_story_1730 ref`)
    assert.ok(nodeRefs.includes('after_story_1690'), `${lang} missing after_story_1690 ref`)
    assert.ok(nodeRefs.includes('after_story_1700'), `${lang} missing after_story_1700 ref`)
    assert.ok(nodeRefs.includes('after_story_1860'), `${lang} missing after_story_1860 ref`)
  }
})
