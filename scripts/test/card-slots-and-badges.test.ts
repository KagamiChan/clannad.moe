import assert from 'node:assert/strict'
import { test } from 'vitest'
import { cardSlots } from '../../packages/web/src/card-slots.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { sections } from './guide-fixture.ts'
import { getSharedPresentationFixture } from './presentation-fixture.ts'

test('card notes match owned drawer content throughout the localized guide', async () => {
  const fixture = await getSharedPresentationFixture()
  for (const key of searchLocales) {
    const { lang, steamMenus, ui } = await fixture.getLocaleData(key)
    const notes = new Set<string>()
    let visible = 0
    let attributedOnly = 0
    for (const { sectionId } of sections) {
      const { section, attribution } = await fixture.getChapter(key, sectionId)
      for (const node of section.nodes) {
        if (node.visibility === 'hidden') continue
        visible++
        const facts = await fixture.getNodeFacts(key, sectionId, node.id)
        const slots = cardSlots(section, node, attribution, {
          lang,
          steamMenus,
          ui: (k) => ui[k],
          event: String,
          count: String,
          sectionTitle: String,
        })
        const owned = Boolean(
          facts.readingNotes.length || facts.hasCommentNoteBody || facts.caution || facts.scriptNote,
        )
        assert.equal(facts.hasOwnedDetailNote, owned, node.id)
        const pills = slots.actions.filter((a) => a.kind === 'note')
        assert.equal(pills.length, Number(owned), key + ':' + node.id)
        if (pills.length) notes.add(node.id)
        if (facts.model.semanticKind === 'choice-option' && facts.attributed.length && !owned) {
          attributedOnly++
          assert.ok(
            slots.badges.some((b) => b.kind === 'event'),
            node.id,
          )
        }
      }
    }
    assert.equal(visible, 1933)
    assert.equal(attributedOnly, 45)
    for (const id of [
      'nagisa_1640',
      'nagisa_1650',
      'apr24_0800',
      'apr26_0160',
      'kotomi_0630',
      'fuuko_0150',
      'fuuko_1690',
      'fuuko_1710',
    ])
      assert.ok(notes.has(id), id)
    for (const id of [
      'apr24_0250',
      'apr24_0260',
      'fuuko_0820',
      'apr17_0140',
      'apr15_0040',
      'tomoyo_0080',
      'after_story_0770',
    ])
      assert.ok(!notes.has(id), id)
  }
})
