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

test('conditions preserve branch identity, order and skip badges in each locale', async () => {
  const fixture = await getSharedPresentationFixture()
  for (const key of ['en', 'ja', 'zh'] as const) {
    const { ui, sep } = await fixture.getLocaleData(key)
    let merged = 0,
      skipped = 0,
      inverted = 0,
      mergedSkipped = 0
    const absentOnly: string[] = []
    for (const { sectionId } of sections) {
      const { section, cards, byId } = await fixture.getChapter(key, sectionId)
      for (const { id, kind } of section.nodes) {
        if (kind !== 'condition') continue
        const { menus, continuations } = await fixture.getNodeFacts(key, sectionId, id)
        const targets = section.edges
          .filter((edge) => edge.from === id && isDrawnEdge(edge))
          .map((edge) => cards.get(edge.to)!)
        if (!targets.length) {
          assert.ok(!(await fixture.getDrawerHtml(key, sectionId, id)).includes('data-condition-outcomes'), id)
          continue
        }
        const choices = menus.length === 1 ? [...menus[0].choices].sort((a, b) => a.index - b.index) : []
        const choiceOrder = new Map(choices.map((choice) => [choice.nodeId, choice.index]))
        const rankOf = (target: (typeof targets)[number]) =>
          choiceOrder.get(target.id) ?? (target.choiceRef ? choiceOrder.get(target.choiceRef.nodeId) : undefined)
        const matchedIndices: number[] = []
        for (let i = 0; i < targets.length; i++) {
          if (rankOf(targets[i]) !== undefined) matchedIndices.push(i)
        }
        const ordered = [...targets]
        if (matchedIndices.length >= 2) {
          const sortedMatched = matchedIndices.map((i) => targets[i]).sort((a, b) => rankOf(a)! - rankOf(b)!)
          matchedIndices.forEach((slot, i) => {
            ordered[slot] = sortedMatched[i]
          })
        }
        if (ordered.some((target, i) => target !== targets[i])) inverted++
        assert.deepEqual(
          continuations.map((t) => [t.nodeId, t.skipBadge]),
          ordered.map((t) => [t.id, t.skipBadge]),
          id,
        )
        const direct =
          !menus[0]?.variants?.length &&
          choices.length === targets.length &&
          targets.every((t) => choices.filter((c) => c.nodeId === t.id).length === 1)
        const expected = direct ? choices.map((c) => c.nodeId!) : ordered.map((t) => t.id)
        const drawer = await fixture.getDrawerHtml(key, sectionId, id)
        assert.equal(drawer.includes('data-condition-outcomes'), !direct, id)
        const rows = direct
          ? drawer.match(/<li [^>]*class="menu-choice [\s\S]*?<\/li>/g)
          : drawer.split('data-condition-outcomes')[1].match(/<button [\s\S]*?<\/button>/g)
        assert.deepEqual(
          rows?.map((row) => row.match(/data-target="([^"]+)"/)?.[1]),
          expected,
          id,
        )
        const group = byId.get(id)!.groups.find((g) => (direct ? g.itemsLabel : g.label) === ui.ui_chapter_branches)!
        assert.deepEqual(
          group.items.map((item) => item.parts.find((p) => p.target)?.target?.nodeId),
          expected,
          id,
        )
        if (direct) {
          merged++
          assert.match(drawer.match(/<details [^>]*class="game-menu historical[^>]*>/)![0], /\bopen\b/, id)
        }
        if (targets.some((t) => t.skipBadge)) {
          skipped++
          if (direct) mergedSkipped++
        }
        if (targets.some((t) => t.skipBadge === 'ui_untrigger')) absentOnly.push(id)
        expected.forEach((target, i) => {
          for (const badge of ['ui_includes_skipped', 'ui_untrigger'] as const) {
            const present = cards.get(target)!.skipBadge === badge
            assert.equal(rows![i].includes('title="' + esc(ui[badge]) + '"'), present, id + ' ' + target)
            if (direct)
              assert.equal(
                group.items[i].parts.some((p) => p.text === sep + ui[badge]),
                present,
                id,
              )
          }
        })
        if (drawer.includes('data-caution')) {
          const branch = drawer.indexOf(direct ? 'game-menu historical' : 'data-condition-outcomes')
          assert.ok(
            drawer.indexOf('data-condition-basis') < drawer.indexOf('data-caution') &&
              drawer.indexOf('data-caution') < branch,
            id,
          )
        }
      }
    }
    assert.deepEqual(
      { merged, skipped, inverted, mergedSkipped },
      { merged: 92, skipped: 119, inverted: 80, mergedSkipped: 59 },
      key,
    )
    assert.deepEqual(absentOnly.sort(), ['after_story_1140', 'gunfight_0360', 'gunfight_0430', 'sunohara_0180'])
    assert.deepEqual(
      (await fixture.getNodeFacts(key, 'after-story', 'after_story_1140')).continuations.map((t) => t.nodeId),
      ['after_story_1150', 'after_story_1160', 'after_story_1170'],
      `${key} after_story_1140`,
    )
    assert.deepEqual(
      (await fixture.getNodeFacts(key, 'gunfight', 'gunfight_0360')).continuations.map((t) => t.nodeId),
      ['gunfight_0370', 'gunfight_0390', 'gunfight_0380'],
      `${key} gunfight_0360`,
    )
    assert.deepEqual(
      (await fixture.getNodeFacts(key, 'sunohara', 'sunohara_0180')).continuations.map((t) => t.nodeId),
      ['sunohara_0200', 'sunohara_0190'],
      `${key} sunohara_0180`,
    )
  }
})
