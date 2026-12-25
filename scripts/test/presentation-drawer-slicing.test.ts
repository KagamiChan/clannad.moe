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
import { count, getSharedPresentationFixture } from './presentation-fixture.ts'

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

    const apr24 = await fixture.getChapter(key, 'public/apr-24')
    assert.notEqual(apr24.byId.get('apr24_0230')!.title, apr24.byId.get('apr24_0620')!.title)

    const nagisa = await fixture.getChapter(key, 'nagisa')
    const recruits = ['0520', '0600', '0670', '0780', '0860', '0930'].map((n) => 'nagisa_' + n)
    for (const id of ['nagisa_0980', 'nagisa_1100', 'nagisa_1420'])
      assert.deepEqual(targets(nagisa.byId, id, ui.ui_require).sort(), recruits)
    const second = nagisa.byId.get('nagisa_1660')!.groups.find((g) => g.kind === 'case')!.items[1]
    const linkIds = second.parts.map((part) => part.target?.nodeId)
    assert.ok(linkIds.includes('nagisa_1100') && !linkIds.includes('nagisa_0980'))
    assert.deepEqual(targets(nagisa.byId, 'nagisa_0540', ui.ui_require), ['nagisa_0330', 'nagisa_0360', 'nagisa_0550'])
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

  // 2. All 8 prompt-only options render one sibling <ol> list with all distinct variantNotes in a disclosure.
  const promptOnlyCases = [
    ['public/apr-21', 'apr21_0610', 2],
    ['public/apr-21', 'apr21_0640', 2],
    ['public/apr-22', 'apr22_0860', 3],
    ['public/apr-22', 'apr22_0870', 3],
    ['public/apr-23', 'apr23_0910', 2],
    ['public/apr-23', 'apr23_0920', 2],
    ['public/apr-23', 'apr23_0940', 2],
    ['public/apr-23', 'apr23_0950', 2],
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
