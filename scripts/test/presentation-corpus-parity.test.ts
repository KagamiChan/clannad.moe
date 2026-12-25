import { isDrawnEdge } from '@clannad/core/menu-table'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { menusForNode } from '../../packages/web/src/localize-guide.ts'
import { isReplay } from '../../packages/web/src/node-schema.ts'
import { displayKinds } from '../../packages/web/src/presentation.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { sections } from './guide-fixture.ts'
import { count, esc, getSharedPresentationFixture, repeatedDate, sliceHtml, sliceMd } from './presentation-fixture.ts'

for (const key of searchLocales) {
  test(`drawer, reading, and Markdown agree on titles, headers, menus, branches, and notes (${key})`, async () => {
    const fixture = await getSharedPresentationFixture()
    const { lang, sep, ui, steamMenus } = await fixture.getLocaleData(key)

    for (const { sectionId } of sections) {
      const [{ section, content, byId, cards }, full, output] = await Promise.all([
        fixture.getChapter(key, sectionId),
        fixture.getReadingHtml(key, sectionId),
        fixture.getMarkdownHttp(key, sectionId),
      ])
      assert.doesNotMatch(output, /^\s*(?:[-*]\s+)?[•●▪]\s+/m)
      assert.doesNotMatch(full, /(?:<li[^>]*>|\n)\s*[•●▪]\s+/)
      assert.doesNotMatch(full.replace(/<[^>]+>/g, ''), repeatedDate)
      assert.doesNotMatch(output, repeatedDate)
      const markdownTitles = new Map(
        [...output.matchAll(/^## (.+) <a id="([^"]+)"><\/a>$/gm)].map(([, title, id]) => [
          id,
          title.replace(/\\(.)/g, '$1'),
        ]),
      )
      const cardHeaders = new Set<string>()
      const kinds = displayKinds(section)

      for (const entry of content.nodes) {
        const { id, groups } = entry
        const node = cards.get(id)!
        const parent = cards.get(section.edges.find((edge) => edge.to === id)?.from ?? '')
        const facts = await fixture.getNodeFacts(key, sectionId, id)
        const html = sliceHtml(full, id)
        const drawer = await fixture.getDrawerHtml(key, sectionId, id)
        const exported = sliceMd(output, id)

        if (['apr18_0290', 'apr21_0590', 'apr22_0530', 'apr22_0850', 'apr23_0900', 'apr23_0930'].includes(id)) {
          const live = menusForNode(node, steamMenus.menus)
          assert.equal(live.length, ['apr18_0290', 'apr22_0850'].includes(id) ? 3 : 2, id)
          assert.ok(
            live.every((menu) => menu.variantNote),
            id,
          )
          assert.equal(new Set(live.map((menu) => menu.variantNote)).size, live.length, id)
        }
        if (key === 'en' && id === 'apr23_0930') {
          const live = menusForNode(node, steamMenus.menus)
          assert.deepEqual(live.map((m) => m.scriptMenuId).sort(), ['0423:795', '6423:1113'])
          assert.equal(new Set(live.map((m) => m.prompt)).size, 2)
        }
        if (id === 'fuuko_1690' || id === 'fuuko_1710') {
          assert.equal(count(exported, ui.ui_historical_menu_title), 1)
          assert.equal(groups.filter((g) => g.label === ui.ui_historical_menu_title).length, 1)
        }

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
        const mdTitle = markdownTitles.get(id)!
        assert.equal(mdTitle, entry.title, id)
        const displayKind = kinds.get(id)!
        if (displayKind !== 'condition_branch') {
          const normalized = displayKind + ':' + qualified.replace(/[?？](?= · |・|$)/, '')
          assert.ok(!cardHeaders.has(normalized), lang + ' ' + id + ' ' + normalized)
          cardHeaders.add(normalized)
        }
        assert.doesNotMatch(drawer.replace(/<[^>]+>/g, ''), repeatedDate)

        if (id === 'apr18_0310' || id === 'apr22_0540') {
          const alternatives = menusForNode(parent!, steamMenus.menus).filter((m) =>
            m.choices.some((c) => c.nodeId === id),
          )
          assert.ok(alternatives.length > 1)
          const drawerText = drawer.replace(/<[^>]+>/g, '')
          for (const menu of alternatives) {
            assert.ok(menu.variantNote)
            assert.equal(count(drawerText, menu.variantNote.replaceAll("'", '&#x27;')), 1, id)
          }
        }

        const replay = Boolean(isReplay(node))
        assert.equal(count(header, 'data-return-to-menu=""'), Number(replay), id)
        assert.equal(count(html, 'data-return-to-menu=""'), Number(replay), id)
        if (replay) {
          assert.ok(header.includes(ui.ui_chapter_return + '</span>'), id)
          assert.ok(html.includes(ui.ui_chapter_return + '</span>'), id)
        }
        assert.ok(!exported.trimStart().split('\n')[0].includes(ui.ui_chapter_return), id)

        const title = node.comment?.title
        if (title && title !== node.text) {
          const heading = ui.ui_note_label + sep + title
          if (facts.noteHeading) {
            assert.ok(html.includes(heading + '</h3>'), id)
            assert.ok(exported.includes('### ' + heading + '\n'), id)
          } else {
            assert.ok(!html.includes(heading + '</h3>'), id + ' must not emit orphan heading in reading')
            assert.ok(!exported.includes('### ' + heading + '\n'), id + ' must not emit orphan heading in markdown')
          }
          if (drawer.includes('data-note=')) assert.ok(drawer.includes(heading + '</h3>'), id)
        }

        const menus = menusForNode(node, steamMenus.menus)
        const plainMarkdown = exported.replace(/\[([^\]]+)\]\([^)]+\)/g, '$1')
        const emTexts = [...html.matchAll(/<em>([\s\S]*?)<\/em>/g)].map((m) => m[1].replace(/<[^>]+>/g, ''))
        for (const menu of menus) {
          if (!menu.note || !menu.prompt) continue
          assert.ok(plainMarkdown.includes('\n\n*' + menu.note.replaceAll('\n', '  \n') + '*\n\n'), id)
          assert.ok(emTexts.includes(menu.note.replaceAll("'", '&#x27;')), id)
        }

        if (node.kind === 'condition') {
          const outgoing = section.edges.filter((edge) => edge.from === id && isDrawnEdge(edge))
          if (outgoing.length) {
            const heading = '**' + ui.ui_chapter_branches + '**'
            assert.equal(count(exported, heading), 1, id)
            const list = exported.split(heading)[1].trimStart().split('\n\n')[0]
            for (const { to } of outgoing) assert.equal(count(list, '#' + to + ')'), 1, id + ' → ' + to)
            for (const menu of menus) {
              const sorted = [...menu.choices].sort((a, b) => a.index - b.index).map((choice) => choice.nodeId)
              if (outgoing.every(({ to }) => sorted.includes(to))) continue
              const label = menu.role === 'live-choice' ? ui.ui_game_menu_title : ui.ui_historical_menu_title
              for (const { to } of outgoing) {
                const pos = sorted.indexOf(to)
                if (pos < 0) continue
                const prefix = label + sep + (pos + 1) + sep
                const line = list.split('\n').find((row) => row.endsWith('#' + to + ')'))
                assert.ok(line?.startsWith('- ' + prefix + '[' + byId.get(to)!.title + ']('), id + ' → ' + to)
              }
            }
          }
        }

        if (facts.explanation) {
          const summary = facts.explanation.summary
          assert.ok(summary.endsWith(key === 'en' ? ':' : '：'), id)
          assert.ok(exported.includes(summary + '\n\n- '), id)
          for (const surface of [drawer, html]) assert.ok(surface.includes(summary), id)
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
        if (['apr14_0080', 'misae_0020', 'nagisa_2010'].includes(id)) {
          assert.ok(drawer.includes('data-note-tier="info"'), id)
          assert.ok(drawer.includes('data-note-tier="emphasis"') && drawer.includes('data-caution'), id)
        }
        if (
          ['apr14_0090', 'apr14_0100', 'apr15_0090', 'apr15_0100', 'misae_0030', 'misae_0040', 'misae_0050'].includes(
            id,
          )
        ) {
          assert.equal(facts.borrowed?.hasDisclosure, true, id)
          assert.equal(facts.borrowed?.hasCaution, true, id)
          const disclosureIdx = drawer.indexOf('data-parent-menu-notes=')
          assert.ok(disclosureIdx > -1, id)
          const detailsTag = drawer.slice(
            drawer.lastIndexOf('<details', disclosureIdx),
            drawer.indexOf('>', disclosureIdx) + 1,
          )
          assert.ok(!/\bopen\b/.test(detailsTag), id + ' parent menu caution must remain collapsed')
          assert.ok(drawer.slice(disclosureIdx).split('</summary>')[0].includes(ui.ui_caution), id)
        }

        const skipLabel = node.includesSkipped
          ? ui.ui_includes_skipped
          : node.skippedOnly || node.routeBadges.some((b) => b.effect === 'untrigger')
            ? ui.ui_untrigger
            : undefined
        for (const headingTitle of [htmlTitle, mdTitle]) {
          for (const label of [ui.ui_includes_skipped, ui.ui_untrigger]) {
            assert.equal(headingTitle.trimEnd().endsWith(sep + label), skipLabel === label, `${key} ${id} skip badge`)
          }
        }
        const skipHeading = '**' + ui.ui_skip_heading + '**'
        assert.equal(html.includes('data-group="skip"'), Boolean(skipLabel), `${key} ${id} reading skip group`)
        assert.equal(exported.includes(skipHeading), Boolean(skipLabel), `${key} ${id} markdown skip heading`)
        if (skipLabel) {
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
        if (id === 'apr15_0120' || id === 'apr15_0130') {
          assert.equal(facts.borrowed?.hasCaution, false, id)
          assert.ok(!drawer.split('data-parent-menu-notes=')[1].split('</summary>')[0].includes(ui.ui_caution), id)
        }
      }
    }
  })
}
