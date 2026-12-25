import { isDrawnEdge } from '@clannad/core/menu-table'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { displayKinds } from '../../packages/web/src/presentation.ts'
import { sections } from './guide-fixture.ts'
import { count, esc, getSharedPresentationFixture, sliceHtml, sliceMd } from './presentation-fixture.ts'

test('drawer headers stay distinct and chapter exports preserve branches, skip paths and caution placement', async () => {
  const key = 'en'
  const fixture = await getSharedPresentationFixture()
  const { lang, sep, ui } = await fixture.getLocaleData(key)

  for (const { sectionId } of sections) {
    const [{ section, content, cards }, full, output] = await Promise.all([
      fixture.getChapter(key, sectionId),
      fixture.getReadingHtml(key, sectionId),
      fixture.getMarkdownHttp(key, sectionId),
    ])
    const cardHeaders = new Set<string>()
    const kinds = displayKinds(section)

    for (const entry of content.nodes) {
      const { id } = entry
      const node = cards.get(id)!
      const facts = await fixture.getNodeFacts(key, sectionId, id)
      const html = sliceHtml(full, id)
      const drawer = await fixture.getDrawerHtml(key, sectionId, id)
      const exported = sliceMd(output, id)

      const header = drawer.split('</header>')[0]
      const headerText = header.replace(/<[^>]+>/g, '')
      const badgesText = header.split('</h2>')[1].replace(/<[^>]+>/g, '')
      const drawerTitle = header.match(/<h2[^>]*>(.*?)<\/h2>/s)![1]
      const badge = node.skipBadge && ui[node.skipBadge]
      if (badge) {
        assert.ok(!drawerTitle.endsWith(sep + badge), id)
        assert.equal(count(badgesText, badge), 1, id)
      }
      if (node.endingMeta?.safeTag) assert.equal(count(headerText, esc(node.endingMeta.safeTag)), 1, id)
      const qualified = badge ? drawerTitle + sep + badge : drawerTitle
      const htmlTitle = html.match(/<h2[^>]*>(.*?)<\/h2>/s)![1]
      assert.equal(qualified, htmlTitle, id)
      const displayKind = kinds.get(id)!
      if (displayKind !== 'condition_branch') {
        const normalized = displayKind + ':' + qualified.replace(/[?？](?= · |・|$)/, '')
        assert.ok(!cardHeaders.has(normalized), lang + ' ' + id + ' ' + normalized)
        cardHeaders.add(normalized)
      }
      if (node.kind === 'condition') {
        const outgoing = section.edges.filter((edge) => edge.from === id && isDrawnEdge(edge))
        if (outgoing.length) {
          const heading = '**' + ui.ui_chapter_branches + '**'
          assert.equal(count(exported, heading), 1, id)
          const list = exported.split(heading)[1].trimStart().split('\n\n')[0]
          for (const { to } of outgoing) assert.equal(count(list, '#' + to + ')'), 1, id + ' → ' + to)
        }
      }

      if (drawer.includes('data-note-tier="info"')) {
        const infoStart = drawer.indexOf('data-note-tier="info"')
        const openEnd = drawer.indexOf('>', infoStart)
        let depth = 1
        let infoEnd = -1
        const divTag = /<\/?div\b[^>]*>/g
        divTag.lastIndex = openEnd + 1
        for (let match = divTag.exec(drawer); match; match = divTag.exec(drawer)) {
          if (match[0].startsWith('</')) depth--
          else if (!match[0].endsWith('/>')) depth++
          if (depth === 0) {
            infoEnd = match.index
            break
          }
        }
        assert.ok(infoEnd > openEnd, id + ' info card closing tag found')
        const infoInner = drawer.slice(openEnd + 1, infoEnd)
        assert.ok(!infoInner.includes('data-detail-card'), id + ' must not nest detail cards inside info card')
        assert.ok(!infoInner.includes('data-caution'), id + ' must not nest caution card inside info card')
      }

      if (facts.model.semanticKind === 'condition' && facts.caution && facts.continuations.length > 0) {
        assert.deepEqual(
          drawer.match(/data-condition-basis|data-caution|data-condition-outcomes/g),
          ['data-condition-basis', 'data-caution', 'data-condition-outcomes'],
          id,
        )
      }
      if (facts.borrowed?.hasCaution) {
        const disclosureIdx = drawer.indexOf('data-parent-menu-notes=')
        assert.ok(disclosureIdx > -1, id)
        const detailsTag = drawer.slice(
          drawer.lastIndexOf('<details', disclosureIdx),
          drawer.indexOf('>', disclosureIdx) + 1,
        )
        assert.ok(!/\bopen\b/.test(detailsTag), id + ' parent menu caution must remain collapsed')
        assert.ok(drawer.slice(disclosureIdx).split('</summary>')[0].includes(ui.ui_caution), id)
      }

      const skipHeading = '**' + ui.ui_skip_heading + '**'
      assert.equal(html.includes('data-group="skip"'), Boolean(badge), `${key} ${id} reading skip group`)
      assert.equal(exported.includes(skipHeading), Boolean(badge), `${key} ${id} markdown skip heading`)
      if (badge) {
        const rows =
          exported
            .split(skipHeading)[1]
            ?.split('\n**')[0]
            .split('\n')
            .filter((line) => line.startsWith('- ')) ?? []
        const labels = rows.map((row) => row.replace(/\]\([^)]+\)/g, ']'))
        assert.ok(
          rows.length > 0 &&
            new Set(labels).size === rows.length &&
            rows.every((row) => [...row.matchAll(/\]\((https:[^)]+)\)/g)].length === 2),
          `${key} ${id} skip paths`,
        )
      }
    }
  }
})
