import { isDrawnEdge } from '@clannad/core/menu-table'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { renderChapterMarkdown } from '../../packages/web/src/chapter-markdown.ts'
import type { ChapterContent } from '../../packages/web/src/chapter-types.ts'
import { contractHiddenNodes } from '../../packages/web/src/layout.ts'
import { menusForNode } from '../../packages/web/src/localize-guide.ts'
import { nodeFacts, presentChapter } from '../../packages/web/src/presentation.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { buildNodeIndex, eventMarks, guide, sections } from './guide-fixture.ts'
import { count, esc, sliceHtml, sliceMd, getSharedPresentationFixture } from './presentation-fixture.ts'

test('title collisions preserve chapter identities, links, and drawer source targets', async () => {
  const fixture = await getSharedPresentationFixture()
  const { lang, steamMenus } = await fixture.getLocaleData('en')
  const index = new Map(
    Object.entries(buildNodeIndex('en')).map(([id, target]) => [id, { ...target, text: 'Collision' }]),
  )
  const identities = (chapter: ChapterContent) =>
    chapter.nodes.map((entry) => ({
      id: entry.id,
      notes: entry.notes.map((n) => n.id),
      groups: entry.groups
        .filter((g) => !(g.kind === 'commentNote' && !g.note && !g.noteParts?.length && !g.items.length))
        .map((g) => [
          g.kind,
          g.kind === 'source' && g.label,
          g.items.map((item) => [item.id, item.parts.flatMap((p) => p.target ?? [])]),
        ]),
    }))
  const links = (text: string) => [...text.matchAll(/\]\((https:[^)]+)\)/g)].map((match) => match[1])
  const hrefs = (html: string) => html.match(/href="[^"]+"/g)

  for (const { sectionId } of sections) {
    const [{ section, content }, full, output] = await Promise.all([
      fixture.getChapter('en', sectionId),
      fixture.getReadingHtml('en', sectionId),
      fixture.getMarkdownHttp('en', sectionId),
    ])
    const copy = structuredClone(section)
    for (const node of copy.nodes) node.text = 'Collision'
    const { reading: order, attribution: events } = presentChapter(copy, eventMarks)
    const changed = fixture.mods.buildChapter(copy, order, events, lang, steamMenus, index)
    const edges = contractHiddenNodes(copy).edges.filter(isDrawnEdge)
    assert.deepEqual(identities(changed), identities(content), sectionId)
    assert.deepEqual(links(renderChapterMarkdown(changed, edges)), links(output))
    assert.deepEqual(
      hrefs(renderSurface(fixture.mods.ChapterReading, { chapter: changed, lang, sectionId, open: true })),
      hrefs(full),
    )
    for (const node of copy.nodes) {
      const source = changed.nodes.find((entry) => entry.id === node.id)?.groups.find((g) => g.kind === 'source')
      if (!source) continue
      const drawer = renderSurface(fixture.mods.NodeDetailPanel, {
        data: copy,
        node,
        attribution: events,
        nodeIndex: index,
        lang,
        steamMenus,
        chapterHeading: copy.title,
      })
      assert.ok(
        drawer.includes('data-target="' + source.items[0].parts[0].target!.nodeId + '"') &&
          drawer.includes(source.label),
        node.id,
      )
    }
  }
})

test('sunohara, apr-24, nagisa targets and sliced SSR drawers match full nodeIndex', async () => {
  const fixture = await getSharedPresentationFixture()

  for (const key of searchLocales) {
    const { ui } = await fixture.getUi(key)
    const targets = (byId: Map<string, ChapterContent['nodes'][number]>, id: string, label: string) =>
      byId
        .get(id)!
        .groups.find((g) => g.label === label)!
        .items.flatMap((item) => item.parts.flatMap((part) => part.target?.nodeId ?? []))

    const sunohara = await fixture.getChapter(key, 'sunohara')
    for (const [a, b] of [
      ['sunohara_0280', 'sunohara_0290'],
      ['sunohara_0380', 'sunohara_0390'],
    ]) {
      assert.notEqual(sunohara.byId.get(a)!.title, sunohara.byId.get(b)!.title)
      const answers = (id: string, label: string) =>
        targets(sunohara.byId, id, label).map((to) => guide.nodeIndex.get(to)!.node.choiceRef!.nodeId)
      assert.deepEqual(answers(a, ui.ui_historical_menu_title), answers(b, ui.ui_chapter_branches))
    }

    const nagisa = await fixture.getChapter(key, 'nagisa')
    const second = nagisa.byId.get('nagisa_1660')!.groups.find((g) => g.kind === 'case')!.items[1]
    const linkIds = second.parts.map((part) => part.target?.nodeId)
    assert.ok(linkIds.includes('nagisa_1100') && !linkIds.includes('nagisa_0980'))
  }

  const { lang, nodeIndex } = await fixture.getLocaleData('en')
  for (const { sectionId } of sections) {
    const { section, content, attribution, cards } = await fixture.getChapter('en', sectionId)
    for (const entry of content.nodes) {
      const node = cards.get(entry.id)!
      const drawer = await fixture.getDrawerHtml('en', sectionId, entry.id)
      const slicedMenus = await fixture.mods.loadSteamMenus(node, lang)
      const slicedIndex = fixture.mods.sliceNodeIndex(section, node, slicedMenus, nodeIndex)
      assert.ok(Object.keys(slicedIndex).length < 50, entry.id + ' nodeIndex slice stayed small')
      const slicedDrawer = renderSurface(fixture.mods.NodeDetailPanel, {
        data: section,
        node,
        attribution,
        nodeIndex: new Map(Object.entries(slicedIndex)),
        lang,
        steamMenus: slicedMenus,
        chapterHeading: section.title,
      })
      assert.equal(slicedDrawer, drawer, entry.id + ' sliced SSR drawer matches full index')
    }
  }
})

test('loadSteamMenus, nodeFacts, and ChoiceOptionDetail group sibling menus and track parentLiveMenuCount', async () => {
  const fixture = await getSharedPresentationFixture()
  const { lang, nodeIndex, steamMenus } = await fixture.getLocaleData('en')

  const getNode = async (sectionId: string, nodeId: string) => {
    const chapter = await fixture.getChapter('en', sectionId)
    const node = chapter.cards.get(nodeId)!
    const facts = nodeFacts(chapter.section, node, lang, {
      attribution: chapter.attribution,
      steamMenus,
      nodeIndex,
      skipExplanation: fixture.mods.skipExplanation,
    })
    const drawer = await fixture.getDrawerHtml('en', sectionId, nodeId)
    const siblingCard =
      drawer.split('data-sibling-options=')[1]?.split('</section>')[0]?.split('<details data-parent-menu-notes')[0] ??
      ''
    return { chapter, node, facts, drawer, siblingCard }
  }

  // 1. Exclusive option apr22_0560 ("Tomoyo"): SSR loadSteamMenus includes all live menus of apr22_0530,
  // and ChoiceOptionDetail displays the 5422:406 variantNote inline above the 3-choice sibling list.
  const tomoyo = await getNode('public/apr-22', 'apr22_0560')
  const slicedTomoyoMenus = await fixture.mods.loadSteamMenus(tomoyo.node, lang)
  const parentLiveIds = slicedTomoyoMenus.menus
    .filter((menu) => menu.role === 'live-choice' && menu.parentId === 'apr22_0530')
    .map((menu) => menu.scriptMenuId)
    .sort()
  assert.deepEqual(parentLiveIds, ['5422:406', '5422:816'])
  assert.equal(tomoyo.facts.parentLiveMenuCount, 2)
  assert.equal(tomoyo.facts.siblingMenuGroups.length, 1)
  assert.equal(tomoyo.facts.siblingMenuGroups[0].scopePriority, 'primary')
  assert.equal(tomoyo.facts.siblingMenuGroups[0].choices.length, 3)
  assert.equal(tomoyo.facts.siblingMenuGroups[0].variantNotes.length, 1)
  assert.equal(count(tomoyo.siblingCard, '<ol '), 1)
  assert.equal(count(tomoyo.siblingCard, '<h4 '), 1)
  assert.equal(count(tomoyo.siblingCard, 'data-sibling-scopes='), 0)
  assert.ok(tomoyo.siblingCard.indexOf('<h4 ') < tomoyo.siblingCard.indexOf('<ol '))
  const tomoyoHeading = tomoyo.siblingCard.split('<h4 ')[1].split('</h4>')[0]
  for (const seg of tomoyo.facts.siblingMenuGroups[0].variantNotes[0].segments ?? []) {
    if (seg.kind === 'ref' && seg.ref.kind === 'node') {
      assert.ok(tomoyoHeading.includes('node=' + seg.ref.nodeId), `apr22_0560 missing ref ${seg.ref.nodeId}`)
    }
  }

  // 2. Prompt-only options render one sibling <ol> list with all distinct variantNotes in a disclosure.
  const promptOnlyCases = [
    ['public/apr-21', 'apr21_0610', 2],
    ['public/apr-22', 'apr22_0860', 3],
  ] as const
  for (const [sectionId, nodeId, expectedScopes] of promptOnlyCases) {
    const item = await getNode(sectionId, nodeId)
    assert.equal(item.facts.parentLiveMenuCount, expectedScopes, nodeId)
    assert.equal(item.facts.siblingMenuGroups.length, 1, nodeId)
    const group = item.facts.siblingMenuGroups[0]
    assert.equal(group.scopePriority, 'secondary', nodeId)
    assert.equal(group.variantNotes.length, expectedScopes, nodeId)
    assert.equal(count(item.siblingCard, '<ol '), 1, nodeId)
    assert.equal(count(item.siblingCard, '<h4 '), 0, nodeId)
    assert.equal(count(item.siblingCard, 'data-sibling-scopes='), 1, nodeId)
    const disclosure = item.siblingCard.split('data-sibling-scopes=')[1].split('</details>')[0]
    assert.equal(count(disclosure, '<li>'), expectedScopes, nodeId)
    for (const note of group.variantNotes) {
      for (const seg of note.segments ?? []) {
        if (seg.kind === 'ref' && seg.ref.kind === 'node') {
          assert.ok(disclosure.includes('node=' + seg.ref.nodeId), `${nodeId} missing ref ${seg.ref.nodeId}`)
        }
      }
    }
  }

  // 3. Variable-choice counterexamples apr22_0540 ("Kyou") and apr22_0550 ("Ryou") keep 2 separate sibling lists.
  for (const nodeId of ['apr22_0540', 'apr22_0550']) {
    const item = await getNode('public/apr-22', nodeId)
    assert.equal(item.facts.parentLiveMenuCount, 2, nodeId)
    assert.equal(item.facts.siblingMenuGroups.length, 2, nodeId)
    assert.deepEqual(
      item.facts.siblingMenuGroups.map((g) => g.choices.length),
      [3, 2],
      nodeId,
    )
    assert.deepEqual(
      item.facts.siblingMenuGroups.map((g) => g.scopePriority),
      ['primary', 'primary'],
      nodeId,
    )
    assert.equal(count(item.siblingCard, '<ol '), 2, nodeId)
    assert.equal(count(item.siblingCard, '<h4 '), 2, nodeId)
    assert.equal(count(item.siblingCard, 'data-sibling-scopes='), 0, nodeId)
  }

  // 4. Branch-scoped single-menu counterexamples suppress variantNote.
  for (const [sectionId, parentId] of [
    ['public/apr-22', 'apr22_0370'],
    ['public/apr-22', 'apr22_0600'],
    ['nagisa', 'nagisa_1630'],
  ] as const) {
    const chapter = await fixture.getChapter('en', sectionId)
    const parentMenus = menusForNode(chapter.cards.get(parentId)!, steamMenus.menus)
    assert.equal(parentMenus.length, 1, parentId)
    for (const choice of parentMenus[0].choices) {
      if (!choice.nodeId) continue
      const item = await getNode(sectionId, choice.nodeId)
      assert.equal(item.facts.parentLiveMenuCount, 1, choice.nodeId)
      assert.equal(item.facts.siblingMenuGroups.length, 1, choice.nodeId)
      assert.equal(item.facts.siblingMenuGroups[0].scopePriority, 'none', choice.nodeId)
      assert.equal(count(item.siblingCard, '<h4 '), 0, choice.nodeId)
      assert.equal(count(item.siblingCard, 'data-sibling-scopes='), 0, choice.nodeId)
    }
  }
})

test('sibling rows retain live menu outcomes, extra answers, navigation and partner variants', async () => {
  const fixture = await getSharedPresentationFixture()
  for (const key of searchLocales) {
    const { ui, lang, steamMenus, nodeIndex } = await fixture.getLocaleData(key)
    for (const parent of [
      'fuuko_0190',
      'fuuko_0490',
      'fuuko_0660',
      'nagisa_0300',
      'nagisa_1630',
      'kotomi_0060',
      'apr17_0420',
    ]) {
      const sectionId = guide.owners.get(parent)!
      const chapter = await fixture.getChapter(key, sectionId)
      const [menu] = (await fixture.getNodeFacts(key, sectionId, parent)).menus
      const reading = chapter.byId
        .get(parent)!
        .groups.find((group) => group.ordered && group.items.length === menu.choices.length)!
      if (parent === 'fuuko_0190') {
        assert.deepEqual(
          menu.choices.map((choice) => choice.outcome?.kind),
          ['conditional-retry', 'conditional-retry', 'retry', 'retry', 'exit'],
        )
        assert.ok(menu.choices[4].extra)
      }
      for (const nodeId of guide.menuTable.bindings.find(
        (b) => b.parentId === parent && b.scriptMenuId === menu.scriptMenuId,
      )!.choiceNodes) {
        if (!nodeId) continue
        const { siblingMenuGroups } = await fixture.getNodeFacts(key, sectionId, nodeId)
        assert.equal(siblingMenuGroups.length, 1, nodeId)
        const [group] = siblingMenuGroups
        assert.equal(group.scopePriority, 'none', nodeId)
        assert.deepEqual(group.choices, menu.choices)
        assert.deepEqual(group.variants, menu.variants)
        const drawer = renderSurface(fixture.mods.NodeDetailPanel, {
          data: chapter.section,
          node: chapter.cards.get(nodeId),
          attribution: chapter.attribution,
          lang,
          nodeIndex,
          steamMenus,
          plan: { choices: [{ menu: parent, choice: nodeId, kind: 'critical' }] },
        })
        const card = drawer.split('data-sibling-options=')[1].split('data-parent-menu-notes=')[0]
        assert.doesNotMatch(card, /menu-prompt|menu-note|data-sibling-scopes|<h4 /)
        const rows = card.split('<ol class="menu-choices')[1].split('</ol>')[0].split('<li ').slice(1)
        assert.equal(rows.length, menu.choices.length)
        menu.choices.forEach((choice, i) => {
          const row = rows[i]
          assert.equal(row.includes('aria-current="true"'), choice.nodeId === nodeId)
          assert.equal(row.includes('data-plan-answer='), choice.nodeId === nodeId)
          assert.equal(row.includes('<button'), !!choice.nodeId && choice.nodeId !== nodeId)
          const parts = reading.items[i].parts.map((p) => p.text).join('')
          for (const text of [choice.extra && ui.ui_choice_extra, choice.outcome?.text]) {
            if (!text) continue
            assert.ok(row.includes(esc(text)) && parts.includes(text), nodeId)
          }
        })
        if (parent === 'nagisa_1630') {
          const [main, variants] = card.split('<details class="menu-variants')
          assert.equal(menu.variants!.length, 5)
          for (const v of menu.variants!) assert.ok((v.active ? main : variants).includes(esc(v.partner)))
        }
      }
    }
  }
})

test('choice warnings follow their declared owner across drawers, reading and Markdown', async () => {
  const fixture = await getSharedPresentationFixture()
  for (const key of searchLocales) {
    for (const parent of ['nagisa_1630', 'apr20_0120', 'apr24_0780', 'apr26_0110']) {
      const sectionId = guide.owners.get(parent)!
      const chapter = await fixture.getChapter(key, sectionId)
      const menu = chapter.cards.get(parent)!
      const markdown = await fixture.getMarkdownHttp(key, sectionId)
      const html = await fixture.getReadingHtml(key, sectionId)
      for (const ex of menu.endingExclusions!) {
        const id = ex.choiceId!
        const target = ex.excludedTargets[0].nodeId
        const facts = await fixture.getNodeFacts(key, sectionId, id)
        assert.ok(menu.asideChoiceIds?.includes(id))
        assert.ok(!chapter.cards.get(id)!.endingExclusions)
        assert.deepEqual(
          facts.borrowed?.asideNotes.map((n) => n.text) ?? [],
          menu.asideNotes!.filter((_, i) => !menu.asideChoiceIds?.[i]),
        )
        const warning = chapter.byId.get(id)!.notes.filter((n) => n.parts?.some((p) => p.target?.nodeId === target))
        assert.equal(warning.length, 1, id)
        assert.ok(!warning[0].parts!.some((p) => p.target?.nodeId === id))
        const drawer = await fixture.getDrawerHtml(key, sectionId, id)
        const drawerOwn = drawer.split('data-parent-menu-notes=')[0]
        const readingSlice = sliceHtml(html, id)
        const mdSlice = sliceMd(markdown, id)
        assert.equal(count(drawerOwn, 'node=' + target + '"'), 1, id)
        assert.equal(count(readingSlice, '#' + target + '"'), 1, id)
        assert.equal(count(mdSlice, '#' + target + ')'), 1, id)
        for (const reach of ex.reachableTargets) {
          assert.ok(count(drawerOwn, 'node=' + reach.nodeId + '"') >= 1, `${id} reachable ${reach.nodeId}`)
          assert.ok(count(readingSlice, '#' + reach.nodeId + '"') >= 1, `${id} reachable ${reach.nodeId}`)
          assert.ok(count(mdSlice, '#' + reach.nodeId + ')') >= 1, `${id} reachable ${reach.nodeId}`)
        }
      }
    }

    // In-chapter Nagisa options (nagisa_1640, nagisa_1650) use route-free optionReachable without raw koumura or route links.
    const nagisaChapter = await fixture.getChapter(key, 'nagisa')
    const nagisaHtml = await fixture.getReadingHtml(key, 'nagisa')
    const nagisaMd = await fixture.getMarkdownHttp(key, 'nagisa')
    const expectedNagisaCopy: Record<(typeof searchLocales)[number], Record<'nagisa_1640' | 'nagisa_1650', string>> = {
      en: {
        nagisa_1640:
          'Nagisa’s Good Ending is out of reach, but you can still reach Nagisa’s Bad Ending 1, Koumura’s Good Ending.',
        nagisa_1650: 'Koumura’s Good Ending is out of reach, but you can still reach Nagisa’s Good Ending.',
      },
      ja: {
        nagisa_1640: '渚グッドエンドには到達できないが、渚バッドエンド 1・幸村グッドエンドには進める。',
        nagisa_1650: '幸村グッドエンドには到達できないが、渚グッドエンドには進める。',
      },
      zh: {
        nagisa_1640: '无法达成渚 Good Ending，仍可走向渚 Bad Ending 1、幸村 Good Ending。',
        nagisa_1650: '无法达成幸村 Good Ending，仍可走向渚 Good Ending。',
      },
    }
    for (const [id, excludedId, reachableIds] of [
      ['nagisa_1640', 'nagisa_2010', ['nagisa_1700', 'nagisa_1710']],
      ['nagisa_1650', 'nagisa_1710', ['nagisa_2010']],
    ] as const) {
      const facts = await fixture.getNodeFacts(key, 'nagisa', id)
      const aside = facts.asideNotes.find((n) =>
        n.segments?.some((s) => s.kind === 'ref' && s.ref.kind === 'node' && s.ref.nodeId === excludedId),
      )
      assert.ok(aside, `${key} ${id} missing ending exclusion aside`)
      assert.equal(aside.text, expectedNagisaCopy[key][id], `${key} ${id} unexpected exclusion text`)
      assert.ok(
        !aside.segments!.some((s) => s.kind === 'ref' && s.ref.kind === 'route'),
        `${key} ${id} must not emit a route ref`,
      )
      for (const reachId of reachableIds) {
        assert.ok(
          aside.segments!.some((s) => s.kind === 'ref' && s.ref.kind === 'node' && s.ref.nodeId === reachId),
          `${key} ${id} missing reachable ref ${reachId}`,
        )
      }
      const drawerOwn = (await fixture.getDrawerHtml(key, 'nagisa', id)).split('data-parent-menu-notes=')[0]
      const readingSlice = sliceHtml(nagisaHtml, id)
      const mdSlice = sliceMd(nagisaMd, id)
      for (const surface of [aside.text, drawerOwn, readingSlice, mdSlice]) {
        assert.ok(!surface.includes('koumura'), `${key} ${id} leaked raw koumura`)
      }
      const readingNote = nagisaChapter.byId
        .get(id)!
        .notes.find((n) => n.parts?.some((p) => p.target?.nodeId === excludedId))
      assert.ok(readingNote, `${key} ${id} missing reading note`)
      assert.equal(readingNote.text, aside.text)
    }

    // All 5 School-Life option exclusions preserve hint.endingExclusion.option with clickable route links.
    for (const [sectionId, id, expectedRouteId, excludedId, reachableIds] of [
      ['public/apr-20', 'apr20_0170', 'kappei', 'kappei_0270', ['kappei_0250', 'kappei_0260']],
      ['public/apr-20', 'apr20_0190', 'kappei', 'kappei_0270', ['kappei_0250', 'kappei_0260']],
      ['public/apr-20', 'apr20_0230', 'kappei', 'kappei_0270', ['kappei_0250', 'kappei_0260']],
      ['public/apr-24', 'apr24_0800', 'fuuko', 'fuuko_1700', ['fuuko_1870']],
      ['public/apr-26', 'apr26_0160', 'fuuko', 'fuuko_1700', ['fuuko_1870']],
    ] as const) {
      const facts = await fixture.getNodeFacts(key, sectionId, id)
      const aside = facts.asideNotes.find((n) =>
        n.segments?.some((s) => s.kind === 'ref' && s.ref.kind === 'node' && s.ref.nodeId === excludedId),
      )
      assert.ok(aside, `${key} ${id} missing School-Life ending exclusion aside`)
      assert.ok(
        aside.segments!.some((s) => s.kind === 'ref' && s.ref.kind === 'route' && s.ref.routeId === expectedRouteId),
        `${key} ${id} missing route ref ${expectedRouteId}`,
      )
      for (const reachId of reachableIds) {
        assert.ok(
          aside.segments!.some((s) => s.kind === 'ref' && s.ref.kind === 'node' && s.ref.nodeId === reachId),
          `${key} ${id} missing reachable ref ${reachId}`,
        )
      }
      const drawerOwn = (await fixture.getDrawerHtml(key, sectionId, id)).split('data-parent-menu-notes=')[0]
      const readingSlice = sliceHtml(await fixture.getReadingHtml(key, sectionId), id)
      const mdSlice = sliceMd(await fixture.getMarkdownHttp(key, sectionId), id)
      assert.ok(drawerOwn.includes('/' + expectedRouteId), `${key} ${id} drawer missing route link`)
      assert.ok(readingSlice.includes('/' + expectedRouteId), `${key} ${id} reading missing route link`)
      assert.ok(mdSlice.includes('/' + expectedRouteId), `${key} ${id} markdown missing route link`)
    }
    const condition = (await fixture.getChapter(key, 'public/apr-22')).cards.get('apr22_0820')!
    assert.ok(condition.comment?.caution)
    assert.deepEqual(condition.asideNotes, [])
    const earlier = await fixture.getNodeFacts(key, 'public/apr-21', 'apr21_0070')
    assert.ok(
      !earlier.asideNotes.some((n) =>
        n.segments?.some((s) => s.kind === 'ref' && s.ref.kind === 'node' && s.ref.nodeId === 'kappei_0270'),
      ),
    )
    const parent = (await fixture.getChapter(key, 'gunfight')).cards.get('gunfight_0300')!
    assert.ok(!parent.comment)
    const [aside] = parent.asideNotes!
    for (const id of ['gunfight_0310', 'gunfight_0320']) {
      const drawer = await fixture.getDrawerHtml(key, 'gunfight', id)
      assert.ok(drawer.split('data-parent-menu-notes=')[1].includes(esc(aside)))
    }
    const html = await fixture.getReadingHtml(key, 'gunfight')
    const md = await fixture.getMarkdownHttp(key, 'gunfight')
    assert.equal(count(html, esc(aside)), 1)
    assert.ok(sliceHtml(html, parent.id).includes(esc(aside)))
    assert.equal(count(md, aside), 1)
    assert.ok(sliceMd(md, parent.id).includes(aside))
  }
})
