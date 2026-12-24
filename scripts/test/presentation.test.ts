import { resolveConditionBasis } from '@clannad/core/condition-formula'
import { isReplay, visualKind } from '../../packages/web/src/node-schema.ts'
import { auditGeometry, crossing } from '../web/geometry.ts'
import { buildOptionAttribution, hasRemainingCommentBody } from '@clannad/core/option-events'
import { presentationServer, renderSurface } from '../../packages/web/presentation-test.ts'
import {
  attachRetryOutcomes,
  chapterTitles,
  displayKinds,
  historyLabel,
  presentChapter,
  nodeFacts,
  projectNodeSemantics,
  retryRuleFor,
  sourceKind,
} from '../../packages/web/src/presentation.ts'
import { renderChapterMarkdown } from '../../packages/web/src/chapter-markdown.ts'
import {
  languageFromPrefix,
  localeParenPair,
  localeParens,
  localeSentenceJoin,
  localeSeparator,
  localeSlash,
} from '@clannad/core/language'
import { resultContext } from '../../packages/web/src/search-match.ts'
import type { ChapterContent } from '../../packages/web/src/chapter-types.ts'
import { cardSlots, shortEventLabel } from '../../packages/web/src/card-slots.ts'
import { computeLayout, prepareLayout, measureCardHeight, MIN_CARD_W } from '../../packages/web/src/layout.ts'
import {
  deduplicateVisibleMenus,
  liveChoiceNodes,
  localizeMenus,
  localizeSection,
  menuHasVisibleDetails,
  menusForNode,
  type SteamMenu,
} from '../../packages/web/src/localize-guide.ts'
import { boundMenus, isDrawnEdge, uncardedExit } from '@clannad/core/menu-table'
import type { NeutralSection, Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { afterAll, beforeAll, onTestFinished, test } from 'vitest'
import { parseSelectTemplate, qualifyCommentLinks, selectSegmentText } from '../../packages/web/src/comment-template.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import {
  guide,
  eventMarks,
  menuTable,
  buildNodeIndex,
  readLocale,
  liveChoices,
  sections,
  commentContext,
} from './guide-fixture.ts'

let sharedServer: Awaited<ReturnType<typeof presentationServer>>

beforeAll(async () => {
  sharedServer = await presentationServer()
})

afterAll(async () => {
  await sharedServer?.close()
})

test('route entries qualify dates and chapter transitions distinguish destinations', () => {
  const bareDate = /^(?:\d{1,2}月\d{1,2}日|[A-Za-z]+ \d{1,2})$/
  for (const lang of searchLocales) {
    const index = buildNodeIndex(lang)
    for (const { sectionId, nodes } of sections) {
      const destinations = new Map<string, string>()
      for (const node of nodes) {
        if (node.dateRole !== 'entry') continue
        const title = index[node.id].text
        if (!sectionId.startsWith('public/')) assert.doesNotMatch(title, bareDate, lang + ' ' + node.id)
        destinations.set(title, sectionId)
      }
      for (const { kind, target } of nodes.flatMap((node) => node.jumps)) {
        if (kind !== 'transition') continue
        const label = index[target.nodeId].text
        const previous = destinations.get(label)
        if (previous) assert.equal(previous, target.sectionId, lang + ' ' + sectionId + ' · ' + label)
        destinations.set(label, target.sectionId)
      }
    }
  }
})

test('reading links qualify ambiguous labels unless adjacent text names the section', () => {
  const refs = ['a', 'b', 'c'].map((sectionId) => ({
    kind: 'node' as const,
    sectionId,
    nodeId: sectionId + '_0010',
  }))
  const segments = parseSelectTemplate('April 20: {0}, {1}, {2} on April 22.', refs, () => 'Stay')
  const titles = new Map([
    ['a', 'April 20'],
    ['b', 'April 21'],
    ['c', 'April 22'],
  ])
  const reading = qualifyCommentLinks(segments, (id) => titles.get(id)!)
  assert.equal(selectSegmentText(reading), 'April 20: Stay, April 21 · Stay, Stay on April 22.')
  assert.equal(selectSegmentText(segments), 'April 20: Stay, Stay, Stay on April 22.')
  const sameSection = parseSelectTemplate('{0} or {0}', refs, () => 'Stay')
  assert.deepEqual(
    qualifyCommentLinks(sameSection, (id) => titles.get(id)!),
    sameSection,
  )
})

test('short dates qualify only the matching day of an ambiguous pair', () => {
  const refs = [23, 24].map((day) => ({
    kind: 'node' as const,
    sectionId: 'public/apr-' + day,
    nodeId: 'day' + day,
  }))
  for (const date of ['24日', '24日の', '4/24', 'Apr 24', 'April 24', '24th']) {
    const segments = parseSelectTemplate('{0} or ' + date + ' {1}', refs, () => 'X')
    const parts = qualifyCommentLinks(segments, (id) => '4月' + id.slice(-2) + '日')
    assert.deepEqual(
      parts.filter((p) => p.kind === 'ref').map((p) => p.text),
      ['4月23日 · X', 'X'],
    )
  }
})

test('planner exit labels match every uncarded live menu exit in each locale', () => {
  const exits = boundMenus(menuTable)
    .filter((menu) => menu.role === 'live-choice')
    .flatMap((menu) => menu.choices.filter((choice) => !choice.nodeId && choice.outcome?.kind === 'exit'))
  assert.ok(exits.length)
  for (const key of searchLocales) {
    const lang = languageFromPrefix(key)!
    const ui = JSON.parse(fs.readFileSync('packages/web/messages/' + lang + '.json', 'utf8'))
    const { values } = readLocale(key, 'menus.json')
    for (const exit of exits) {
      assert.ok(exit.textId && values[exit.textId])
      assert.equal(ui.ui_plan_menu_exit, values[exit.textId], lang)
    }
  }
})

test('hidden physical menus cannot contribute live choices', () => {
  const binding = menuTable.bindings.find((menu) => menu.role === 'live-choice')!
  const { scriptMenuId } = binding
  const table = {
    ...menuTable,
    bindings: [binding],
    menus: {
      [scriptMenuId]: { ...menuTable.menus[scriptMenuId] },
    },
  }
  assert.ok(liveChoiceNodes(table).size > 0)
  table.menus[scriptMenuId].visibility = 'hidden'
  assert.equal(liveChoiceNodes(table).size, 0)
})

test('uncarded exits use the unique unbound successor and reject ambiguity', () => {
  const menu = boundMenus(menuTable).find((menu) => menu.parentId === 'fuuko_0190')!
  const edges = guide.sections.get('fuuko')!.edges
  assert.equal(guide.exits[menu.parentId], 'fuuko_0220')
  assert.throws(() => uncardedExit(menu, [...edges, { ...edges[0], from: menu.parentId, to: 'other' }]), /unbound exit/)
  const renamed = { ...menu, parentId: 'different' }
  assert.equal(uncardedExit(renamed, [{ ...edges[0], from: renamed.parentId, to: 'next' }]), 'next')
})

test('a standalone single-choice path renders only the linked choice text', async () => {
  // The drawer normally moves single-choice events to the option card before rendering CommentBody.
  const server = sharedServer
  const { loadUi } = await server.ssrLoadModule('/src/i18n.ts')
  const { loadChapter } = await server.ssrLoadModule('/src/chapter-content.ts')
  const { CommentBody } = await server.ssrLoadModule('/src/comment-body.tsx')
  await loadUi('en')
  const { section }: { section: Section } = await loadChapter('nagisa', 'en')
  const comment = section.nodes.find((node) => node.id === 'nagisa_0020')!.comment!
  const html = renderSurface(CommentBody, { comment, lang: 'en' })
  const link = html.match(/<a [^>]*>(.*?)<\/a>/s)?.[1]
  assert.ok(link)
  assert.match(link, /<svg [^>]*aria-hidden="true"/)
  assert.equal(link.replace(/<[^>]+>/g, ''), comment.optionGroups[0].choices[0].text)
})

test('drawer, cached reading and full Markdown agree on node facts in every locale', async () => {
  const server = sharedServer
  const { chapterMarkdown } = await server.ssrLoadModule('/src/chapter-http.server.ts')
  const { loadChapter, getCachedChapter, buildChapter } = await server.ssrLoadModule('/src/chapter-content.ts')
  const { loadNodeIndex, loadMenuTable, loadSteamMenus, sliceNodeIndex } = await server.ssrLoadModule('/src/data.ts')
  const { skipExplanation } = await server.ssrLoadModule('/src/skip-explanation.ts')
  const { FlowchartNodeCard } = await server.ssrLoadModule('/src/flowchart-node-card.tsx')
  const { NodeDetailPanel } = await server.ssrLoadModule('/src/node-detail-panel.tsx')
  const { ChapterReading } = await server.ssrLoadModule('/src/chapter-reading.tsx')
  const { loadUi } = await server.ssrLoadModule('/src/i18n.ts')
  const { saveImportNote } = await server.ssrLoadModule('/src/progress-panel.tsx')
  const choices = liveChoiceNodes(menuTable)
  for (const { node } of guide.nodeIndex.values()) {
    const live = liveChoices.has(node.id) || choices.has(node.id)
    assert.equal(
      sourceKind(node, live),
      node.kind === 'quit' ? 'ui_source_ending' : live ? 'ui_condition_source' : 'ui_source_event',
      node.id,
    )
  }
  const liveMenus = menuTable.bindings.filter((binding) => binding.role === 'live-choice')
  const count = (text: string, token: string) => text.split(token).length - 1
  const repeated = /(\d{2})日の?\s*\[?4月\1日(?: · |・)|April (\d+)\s*\[?April \2 · /i
  for (const key of searchLocales) {
    const lang = languageFromPrefix(key)!
    const sep = localeSeparator(lang)
    const ui = JSON.parse(fs.readFileSync('packages/web/messages/' + lang + '.json', 'utf8'))
    await loadUi(lang)
    const nodeIndex = await loadNodeIndex(lang)
    const saveNote = saveImportNote({ lang })
    assert.equal(saveNote, ui.ui_save_import_merge_note)
    assert.doesNotMatch(saveNote, /global\.sav|save999\.sav/)
    assert.doesNotMatch(ui.ui_save_en, /Japanese|日本語|日文/u)
    assert.match(ui.ui_save_japanese_pc, /PC/u)
    const steamMenus = await loadMenuTable(lang)
    let optionHints = 0
    for (const { sectionId } of sections) {
      const { section, content }: { section: Section; content: ChapterContent } = await loadChapter(sectionId, lang)
      const attribution = buildOptionAttribution(section, eventMarks)
      const reading = (chapter = content) =>
        renderSurface(ChapterReading, {
          chapter,
          lang,
          sectionId,
          open: true,
        })
      const full = reading()
      assert.equal(getCachedChapter(sectionId, lang), content)
      const response: Response = await chapterMarkdown(key, sectionId)
      assert.equal(response.status, 200)
      const output = await response.text()
      assert.doesNotMatch(output, /^\s*(?:[-*]\s+)?[•●▪]\s+/m)
      assert.doesNotMatch(full, /(?:<li[^>]*>|\n)\s*[•●▪]\s+/)
      const markdown = renderChapterMarkdown(content, [])
      assert.doesNotMatch(full.replace(/<[^>]+>/g, ''), repeated)
      assert.doesNotMatch(markdown, repeated)
      // Rebuild the chapter with colliding titles, including every external target.
      if (key === 'en') {
        const copy = structuredClone(section)
        for (const node of copy.nodes) node.text = 'Collision'
        const index = new Map(
          Object.entries(buildNodeIndex(key)).map(([id, target]) => [id, { ...target, text: 'Collision' }]),
        )
        const { reading: order, attribution: events } = presentChapter(copy, eventMarks)
        const changed: ChapterContent = buildChapter(copy, order, events, lang, steamMenus, index)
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
        assert.deepEqual(identities(changed), identities(content), sectionId)
        const links = (text: string) => [...text.matchAll(/\]\((https:[^)]+)\)/g)].map((match) => match[1])
        assert.deepEqual(links(renderChapterMarkdown(changed, [])), links(markdown))
        const hrefs = (html: string) => html.match(/href="[^"]+"/g)
        assert.deepEqual(hrefs(reading(changed)), hrefs(full))
        for (const node of copy.nodes) {
          const source = changed.nodes
            .find((entry) => entry.id === node.id)
            ?.groups.find((group) => group.kind === 'source')
          if (!source) continue
          const drawer = renderSurface(NodeDetailPanel, {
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
      const byId = new Map(content.nodes.map((entry) => [entry.id, entry]))
      const targets = (id: string, label: string) =>
        byId
          .get(id)!
          .groups.find((g) => g.label === label)!
          .items.flatMap((item) => item.parts.flatMap((part) => part.target?.nodeId ?? []))
      if (sectionId === 'sunohara') {
        for (const [a, b] of [
          ['sunohara_0280', 'sunohara_0290'],
          ['sunohara_0380', 'sunohara_0390'],
        ]) {
          assert.notEqual(byId.get(a)!.title, byId.get(b)!.title)
          const answers = (id: string, label: string) =>
            targets(id, label).map((to) => guide.nodeIndex.get(to)!.node.choiceRef!.nodeId)
          assert.deepEqual(answers(a, ui.ui_historical_menu_title), answers(b, ui.ui_chapter_branches))
        }
      }
      if (sectionId === 'public/apr-24') assert.notEqual(byId.get('apr24_0230')!.title, byId.get('apr24_0620')!.title)
      if (sectionId === 'nagisa') {
        const recruits = ['0520', '0600', '0670', '0780', '0860', '0930'].map((n) => 'nagisa_' + n)
        for (const id of ['nagisa_0980', 'nagisa_1100', 'nagisa_1420'])
          assert.deepEqual(targets(id, ui.ui_require).sort(), recruits)
        const second = byId.get('nagisa_1660')!.groups.find((g) => g.kind === 'case')!.items[1]
        const links = second.parts.map((part) => part.target?.nodeId)
        assert.ok(links.includes('nagisa_1100') && !links.includes('nagisa_0980'))
        assert.deepEqual(targets('nagisa_0540', ui.ui_require), ['nagisa_0330', 'nagisa_0360', 'nagisa_0550'])
      }
      const cards = new Map(section.nodes.map((node) => [node.id, node]))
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
        const raw = guide.nodeIndex.get(id)!.node
        const parent = cards.get(section.edges.find((edge) => edge.to === id)?.from ?? '')
        const formula = parent?.conditionFormula
        const context = node.skipBadge && formula?.kind === 'any' && formula.contextChoice
        const fallback = context && liveMenus.find((menu) => menu.choiceNodes.includes(context))?.parentId
        const skip = fallback ? { sectionId: guide.owners.get(fallback)!, nodeId: fallback } : undefined
        const expected =
          raw.choiceRef ?? raw.conditionRef ?? (parent?.kind === 'condition' ? parent.conditionRef : undefined) ?? skip
        const facts = nodeFacts(section, node, lang, { attribution, steamMenus, nodeIndex, skipExplanation })
        const rows = groups.flatMap((group) => group.items)
        const source = groups.filter((group) => group.kind === 'source')
        assert.equal(source.length, Number(!!expected), id)
        const card = markdown.split('<a id="' + id + '"></a>')[1].split('\n## ')[0]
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
          assert.equal(count(card, ui.ui_historical_menu_title), 1)
          assert.equal(groups.filter((g) => g.label === ui.ui_historical_menu_title).length, 1)
        }
        const html = full.split('<li id="' + id + '"')[1].split('<li id="')[0]
        const drawer = renderSurface(NodeDetailPanel, {
          data: section,
          node,
          attribution,
          nodeIndex,
          lang,
          steamMenus,
          chapterHeading: section.title,
        })
        if (key === 'en') {
          if (id === 'nagisa_2010') {
            assert.deepEqual(drawer.match(/ending-note-box|data-caution/g), ['ending-note-box', 'data-caution'])
          }
          if (id === 'misae_0020') {
            const note = drawer.slice(drawer.indexOf('data-note='))
            // The outcome list and supporting rules must both precede the caution.
            assert.deepEqual(note.match(/<\/ol>|data-caution/g), ['</ol>', '</ol>', 'data-caution'])
          }
          const slicedMenus = await loadSteamMenus(node, lang)
          const slicedIndex = sliceNodeIndex(section, node, slicedMenus, nodeIndex)
          assert.ok(Object.keys(slicedIndex).length < 50, id + ' nodeIndex slice stayed small')
          const slicedDrawer = renderSurface(NodeDetailPanel, {
            data: section,
            node,
            attribution,
            nodeIndex: new Map(Object.entries(slicedIndex)),
            lang,
            steamMenus: slicedMenus,
            chapterHeading: section.title,
          })
          assert.equal(slicedDrawer, drawer, id + ' sliced SSR drawer matches full index')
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
        if (node.endingMeta?.safeTag) {
          const escapedTag = node.endingMeta.safeTag
            .replaceAll('&', '&amp;')
            .replaceAll("'", '&#x27;')
            .replaceAll('"', '&quot;')
          assert.equal(count(headerText, escapedTag), 1, id)
        }
        const qualified = badge ? drawerTitle + sep + badge : drawerTitle
        assert.equal(qualified, html.match(/<h2[^>]*>(.*?)<\/h2>/s)![1], id)
        assert.equal(markdownTitles.get(id), entry.title, id)
        const displayKind = kinds.get(id)!
        if (displayKind !== 'condition_branch') {
          const normalized = displayKind + ':' + qualified.replace(/[?？](?= · |・|$)/, '')
          assert.ok(!cardHeaders.has(normalized), lang + ' ' + id + ' ' + normalized)
          cardHeaders.add(normalized)
        }
        assert.doesNotMatch(drawer.replace(/<[^>]+>/g, ''), repeated)
        if (id === 'apr18_0310' || id === 'apr22_0540') {
          const alternatives = menusForNode(parent!, steamMenus.menus).filter((menu) =>
            menu.choices.some((choice) => choice.nodeId === id),
          )
          assert.ok(alternatives.length > 1)
          const drawerText = drawer.replace(/<[^>]+>/g, '')
          for (const menu of alternatives) {
            assert.ok(menu.variantNote)
            assert.equal(count(drawerText, menu.variantNote.replaceAll("'", '&#x27;')), 1, id)
          }
        }
        const exported = output.split('<a id="' + id + '"></a>')[1].split('\n## ')[0]
        const replay = Boolean(isReplay(node))
        assert.equal(count(header, 'data-return-to-menu=""'), Number(replay), id)
        assert.equal(count(html, 'data-return-to-menu=""'), Number(replay), id)
        if (replay) {
          assert.ok(header.includes(ui.ui_chapter_return + '</span>'), id)
          assert.ok(html.includes(ui.ui_chapter_return + '</span>'), id)
        }
        const metadataLine = exported.trimStart().split('\n')[0]
        assert.ok(!metadataLine.includes(ui.ui_chapter_return), id)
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
              const choices = [...menu.choices].sort((a, b) => a.index - b.index).map((choice) => choice.nodeId)
              if (outgoing.every(({ to }) => choices.includes(to))) continue
              const label = menu.role === 'live-choice' ? ui.ui_game_menu_title : ui.ui_historical_menu_title
              for (const { to } of outgoing) {
                const position = choices.indexOf(to)
                if (position < 0) continue
                const prefix = label + sep + (position + 1) + sep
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
        if (id === 'apr15_0320') {
          assert.ok(drawer.includes('data-note-tier="info"'), id)
          assert.ok(!drawer.includes('data-caution'), id)
          assert.ok(drawer.includes('/guide/nagisa'), id)
          assert.ok(!exported.includes('**' + ui.ui_caution + '**'), id)
          const noteGroup = groups.find((g) => g.kind === 'commentNote')
          assert.equal(noteGroup?.items.length, 2, id)
          const noteLines = [
            exported.split('### ' + ui.ui_note_label + sep + title + '\n\n')[1].split('\n\n')[0],
            ...exported
              .split('### ' + ui.ui_note_label + sep + title + '\n\n')[1]
              .split('\n\n')[1]
              .trim()
              .split('\n'),
          ]
          assert.deepEqual(
            noteLines.map((line) => count(line, '](')),
            [0, 1, 0],
          )
        }
        if (id === 'apr15_0080') {
          assert.equal(facts.hasCommentNoteBody, false, id)
          assert.equal(facts.noteHeading, undefined, id)
          assert.ok(!groups.some((g) => g.kind === 'commentNote'), id)
          assert.ok(html.includes(ui.ui_caution) && exported.includes('**' + ui.ui_caution + '**'), id)
        }
        if (id === 'nagisa_0290' || id === 'nagisa_0300') {
          assert.equal(facts.hasCommentNoteBody, true, id)
          assert.ok(facts.noteHeading, id)
          assert.ok(drawer.includes('data-note='), id)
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
          const summaryBlock = drawer.slice(disclosureIdx).split('</summary>')[0]
          assert.ok(summaryBlock.includes(ui.ui_caution), id)
        }
        if (id === 'apr15_0120' || id === 'apr15_0130') {
          assert.equal(facts.borrowed?.hasCaution, false, id)
          const summaryBlock = drawer.split('data-parent-menu-notes=')[1].split('</summary>')[0]
          assert.ok(!summaryBlock.includes(ui.ui_caution), id)
        }
        if (
          [
            'misae_0020',
            'nagisa_2010',
            'gunfight_0770',
            'gunfight_0780',
            'gunfight_0810',
            'gunfight_0830',
            'apr14_0080',
            'apr15_0080',
            'apr22_0820',
            'apr23_0500',
            'after_story_0550',
            'after_story_0640',
            'after_story_1250',
            'nagisa_1330',
            'nagisa_1360',
          ].includes(id)
        ) {
          assert.ok(drawer.includes('data-note-tier="emphasis"') && drawer.includes('data-caution'), id)
        }
        if (expected) {
          const target = guide.nodeIndex.get(expected.nodeId)!.node
          const label =
            target.kind === 'quit'
              ? ui.ui_source_ending
              : liveChoices.has(target.id) || choices.has(target.id)
                ? ui.ui_condition_source
                : ui.ui_source_event
          assert.deepEqual(facts.source?.target, expected)
          assert.equal(source[0].label, label, id)
          assert.deepEqual(
            source[0].items.map((row) => [row.id, row.parts[0].target]),
            [[facts.source!.id, expected]],
          )
          assert.ok(drawer.includes('data-target="' + target.id + '"') && drawer.includes(label), id)
          assert.ok(html.includes('#' + target.id + '"') && html.includes(label), id)
          assert.ok(
            card.includes('/guide-markdown/' + expected.sectionId + '#' + target.id + ')') && card.includes(label),
            id,
          )
        }
        if (raw.skippedOnly) {
          assert.equal(source[0].items[0].parts[0].target?.nodeId, parent!.conditionRef?.nodeId)
          const slots = cardSlots(section, node, attribution)
          const chart = renderSurface(FlowchartNodeCard, { slots, lang, kind: visualKind(facts.model, node) })
          for (const surface of [chart, drawer]) assert.ok(surface.includes(ui.ui_untrigger), id)
          assert.ok(entry.title.includes(ui.ui_untrigger), id)
          for (const surface of [drawer, html, card]) assert.ok(surface.includes(ui.ui_skip_heading), id)
        }
        for (const jump of raw.jumps) {
          if (jump.kind !== 'retry') continue
          const to = jump.target.nodeId
          const asideLinks = entry.notes.reduce(
            (sum, note) => sum + (note.parts?.filter((part) => part.target?.nodeId === to).length ?? 0),
            0,
          )
          const parentLinks = entry.parentLink?.parts.filter((part) => part.target?.nodeId === to).length ?? 0
          assert.equal(count(html, '#' + to + '"'), 1 + asideLinks + parentLinks, id)
          assert.equal(count(card, '#' + to + ')'), 1 + asideLinks + parentLinks, id)
          assert.equal(count(drawer, 'data-retry-target="' + to + '"'), 1, id)
          for (const edge of section.edges.filter((e) => e.from === id && isDrawnEdge(e))) {
            assert.ok(drawer.includes('data-target="' + edge.to + '"'), id + ' → ' + edge.to)
          }
        }
        if (node.returnsToReducedMenu) {
          const destinations = [parent!.id, ...section.edges.filter((e) => e.from === id).map((e) => e.to)]
          const returns = groups.find((g) => g.items.some((item) => item.id === facts.reduced!.id))!
          assert.deepEqual(
            returns.items.map((row) => row.parts.at(-1)?.target?.nodeId),
            destinations,
          )
          for (const to of destinations) {
            assert.ok(
              drawer.includes('data-target="' + to + '"') &&
                html.includes('#' + to + '"') &&
                card.includes('#' + to + ')'),
            )
          }
        }
        const hint = Number(!!raw.comment?.selectId)
        if (raw.kind === 'option') optionHints += hint
        assert.equal(count(html, ui.ui_choice_hint), hint, id)
        assert.equal(count(card, '**' + ui.ui_choice_hint + '**'), hint, id)
        const borrowed =
          raw.kind === 'option' &&
          parent &&
          liveChoices.has(parent.id) &&
          guide.nodeIndex.get(parent.id)!.node.comment?.selectId
        assert.equal(count(drawer, ui.ui_choice_hint), hint + Number(!!borrowed), id)
        if (facts.model.semanticKind === 'choice-option') {
          const hasReplayOutcomes = Boolean(
            facts.parentRetry || facts.reduced || facts.jumps.some((jump) => jump.kind !== 'transition'),
          )
          assert.equal(drawer.includes('data-option-direct-outcome='), hasReplayOutcomes, id)
          if (hasReplayOutcomes) {
            const directIdx = drawer.indexOf('data-option-direct-outcome=')
            const sourceIdx = drawer.indexOf('data-source-context=')
            if (sourceIdx >= 0) assert.ok(directIdx > sourceIdx, `${id}: direct outcome after parent link`)
            const asideIdx = drawer.lastIndexOf('detail-aside')
            if (asideIdx >= 0) assert.ok(directIdx > asideIdx, `${id}: direct outcome after aside notes`)
            for (const marker of ['data-option-downstream=', 'data-sibling-options=', 'data-parent-menu-notes=']) {
              const markerIdx = drawer.indexOf(marker)
              if (markerIdx >= 0) assert.ok(directIdx < markerIdx, `${id}: direct outcome before ${marker}`)
            }
          }
          const parentNotes = facts.borrowed
          assert.equal(drawer.includes('data-parent-menu-notes='), Boolean(parentNotes?.hasDisclosure), id)
          if (parentNotes) {
            assert.equal(parentNotes.owner, 'parent-menu', id)
            for (const item of parentNotes.optionPaths) {
              assert.equal(item.owner, 'option', id)
              assert.equal(item.scope, 'starts-here', id)
              assert.equal(item.priority, 'primary', id)
            }
            for (const item of parentNotes.otherMenuPaths) {
              assert.equal(item.owner, 'sibling-path', id)
              assert.equal(item.priority, 'secondary', id)
            }
            if (parentNotes.optionPaths.length > 0) {
              assert.ok(drawer.includes('data-option-downstream='), id)
              const downstreamBlock = drawer
                .split('data-option-downstream=')[1]
                .split(/data-detail-card|data-parent-menu-notes/)[0]
              for (const item of parentNotes.optionPaths) {
                const firstRef = item.group.choices[0]?.ref?.nodeId
                if (firstRef) assert.ok(downstreamBlock.includes('node=' + firstRef), id)
              }
            }
            if (parentNotes.otherMenuPaths.length > 0) {
              const disclosureBlock = drawer.split('data-parent-menu-notes=')[1].split('</details>')[0]
              for (const item of parentNotes.otherMenuPaths) {
                const firstRef = item.group.choices[0]?.ref?.nodeId
                if (firstRef) assert.ok(disclosureBlock.includes('node=' + firstRef), id)
              }
            }
            if (parentNotes.hasCaution) {
              const disclosureBlock = drawer.split('data-parent-menu-notes=')[1].split('</details>')[0]
              const summaryBlock = disclosureBlock.split('</summary>')[0]
              assert.ok(summaryBlock.includes(ui.ui_caution), id)
              assert.ok(disclosureBlock.includes(ui.ui_caution), id)
            } else if (['misae_0020', 'apr14_0080', 'apr15_0080'].includes(parentNotes.node.id)) {
              assert.fail(`expected parent menu caution badge on ${id} from ${parentNotes.node.id}`)
            }
          }
        } else {
          assert.ok(
            !drawer.includes('data-option-direct-outcome='),
            `${id}: non-choice-option omits direct outcome card`,
          )
        }
        assert.deepEqual(
          entry.notes.filter((n) => !n.id.endsWith(':guideNote')).map((n) => n.text),
          node.asideNotes ?? [],
          id,
        )
        const commentNoteGroup = groups.find((g) => g.kind === 'commentNote')
        if (node.comment?.summary) {
          assert.ok(
            commentNoteGroup &&
              (commentNoteGroup.note || commentNoteGroup.noteParts?.length || commentNoteGroup.items.length > 0),
            id + ' missing comment.summary in commentNote group',
          )
        }
        assert.equal(groups.filter((g) => g.kind === 'caution').length, Number(!!node.comment?.caution), id)
        assert.deepEqual(
          groups.filter((g) => g.kind === 'select').flatMap((g) => g.items.map((i) => i.id).filter(Boolean)),
          facts.hint ? [facts.hint.id] : [],
        )
        for (const rule of facts.rules ?? []) {
          assert.equal(rows.filter((row) => row.id === rule.id).length, 1)
          if (node.formulaRules) assert.notEqual(rule.kind, 'exclude')
        }
        if (node.formulaRules) {
          assert.ok(!groups.some((g) => g.kind === 'exclude') && !card.includes('**' + ui.ui_exclude + '**'))
          for (const rule of facts.rules!) {
            assert.equal(count(drawer, 'data-rule="' + rule.id + '"'), 1, id)
            for (const segment of rule.segments) {
              if (segment.kind !== 'ref' || segment.ref.kind !== 'node') continue
              const to = segment.ref.nodeId
              assert.ok(
                html.includes('#' + to + '"') && card.includes('#' + to + ')') && drawer.includes('node=' + to),
                id,
              )
            }
          }
        }
        const meta = guide.buildNodeIndex(key)[id].endingMeta!
        assert.equal(facts.notes.length, Number(!!meta), id)
        for (const note of facts.notes) {
          assert.equal(note.text, meta.guideNote)
          assert.equal(entry.notes.filter((n) => n.id === note.id).length, 1)
          if (note.segments?.length) {
            assert.ok(!/\{\d+\}/.test(note.text), id)
            for (const segment of note.segments) {
              if (segment.kind !== 'ref' || segment.ref.kind !== 'node') continue
              const to = segment.ref.nodeId
              assert.ok(
                html.includes('#' + to + '"') && card.includes('#' + to + ')') && drawer.includes('node=' + to),
                id,
              )
            }
          } else {
            const escaped = note.text.replaceAll('&', '&amp;').replaceAll("'", '&#x27;').replaceAll('"', '&quot;')
            assert.equal(count(drawer, escaped), 1, id)
            assert.equal(count(html, escaped), 1, id)
            assert.equal(count(card.replace(/\\([_*])/g, '$1'), note.text), 1, id)
          }
        }
      }
    }
    assert.equal(optionHints, 6)
  }
})

test('localized exits fall back only for missing destinations and variants follow choice indices', () => {
  const choices = [0, 1].map((index) => ({
    index,
    serial: String(index),
    textId: 'option',
    outcome: { kind: 'exit' as const, textId: 'exit' },
  }))
  const {
    menus: [menu],
  } = localizeMenus(
    {
      menus: {
        m: {
          scene: 'scene',
          menuLine: 1,
          choices,
          variants: [
            { id: 'v', partnerId: 'partner', partnerNodeId: 'player', active: true, choices: [...choices].reverse() },
          ],
        },
      },
      bindings: [{ scriptMenuId: 'm', parentId: 'menu', role: 'live-choice', choiceNodes: [null, 'bound'] }],
      nodes: {},
    },
    { option: 'Leave', exit: 'Next day', partner: 'Partner' },
    undefined,
    { menu: 'next' },
    {},
    'en',
  )
  assert.deepEqual(
    menu.choices.map((c) => c.nodeId),
    ['next', 'bound'],
  )
  assert.deepEqual(
    menu.variants![0].choices.map((c) => c.nodeId),
    ['bound', undefined],
  )
})

test('conditions borrow a live menu as history only when no own menu is visible', () => {
  const node = {
    id: 'check',
    kind: 'condition',
    text: '',
    routeBadges: [],
    jumps: [],
    conditionRef: { sectionId: 'earlier', nodeId: 'source' },
  }
  const live: SteamMenu = {
    scriptMenuId: 'm',
    parentId: 'source',
    role: 'live-choice',
    choices: [{ index: 0, text: 'Go' }],
  }
  const own = { ...live, parentId: node.id, role: 'historical-choice' }
  assert.deepEqual(menusForNode(node, [live, { ...own, choices: [] }]), [{ ...live, role: 'historical-choice' }])
  assert.deepEqual(menusForNode(node, [live, own]), [own])
  assert.equal(live.role, 'live-choice')
})

test('bound menus preserve localized prompts and conditions show the matching choice history', () => {
  const bindings = boundMenus(menuTable)
  const contents = ({ prompt, choices }: SteamMenu) => ({
    prompt,
    choices: choices.map(({ text, nodeId }) => ({ text, nodeId })),
  })
  for (const lang of searchLocales) {
    const context = commentContext(lang)
    const { values } = readLocale(lang, 'menus.json')
    const { menus } = localizeMenus(menuTable, values, context.nodeIndex, guide.exits, context.core, lang)
    function checkPrompt(prompt: string | undefined, promptId: string | undefined, source: string) {
      assert.equal(prompt, promptId ? values[promptId] : undefined, source)
      if (promptId) {
        assert.ok(prompt && prompt.trim(), source)
        assert.doesNotMatch(prompt, /[\r\n�]/, source)
      }
    }
    assert.equal(menus.length, bindings.length, lang)
    for (const menu of menus) {
      const source = lang + '/' + menu.parentId + ' ' + menu.scriptMenuId
      const script = menuTable.menus[menu.scriptMenuId]
      checkPrompt(menu.prompt, bindings[menus.indexOf(menu)].promptId, source)
      for (const variant of script.variants ?? []) {
        const localized = menu.variants?.find((item) => item.id === variant.id)
        assert.ok(localized, source + ' ' + variant.id)
        checkPrompt(localized.prompt, variant.promptId, source + ' ' + variant.id)
      }
      assert.ok(menu.choices.length, source)
      for (const choice of menu.choices) assert.ok(choice.text.trim(), source + ' choice ' + choice.index)
    }
    const visible = menus.filter(menuHasVisibleDetails)
    for (const section of sections) {
      const copy = readLocale(lang, 'sections/' + section.sectionId + '.json')
      for (const node of localizeSection(section, copy.values, context).nodes) {
        if (node.kind !== 'condition') continue
        const own = visible.filter((menu) => menu.parentId === node.id)
        const source = visible.filter(
          (menu) => menu.parentId === node.conditionRef?.nodeId && menu.role === 'live-choice',
        )
        const expected = deduplicateVisibleMenus(
          own.length ? own : source.map((menu) => ({ ...menu, role: 'historical-choice' })),
        ).map(contents)
        const history = menusForNode(node, menus)
        const label = lang + '/' + node.id
        if (own.length || source.length) assert.ok(history.length, label)
        for (const menu of history) assert.notEqual(menu.role, 'live-choice', label)
        assert.deepEqual(history.map(contents), expected, label)
      }
    }
  }
})

test('menu deduplication ignores source metadata and preserves every visible difference', () => {
  const choice = { index: 0, text: 'Go', nodeId: 'a' }
  const other = { index: 1, text: 'Stay', nodeId: 'b' }
  const variant = { id: 'v', partnerNodeId: 'player', active: false, partner: 'A', choices: [choice, other] }
  const menu: SteamMenu = {
    scriptMenuId: 'first',
    parentId: 'parent',
    role: 'live-choice',
    choices: [choice, other],
    variants: [variant],
  }
  const duplicate = {
    ...menu,
    scriptMenuId: 'second',
    note: '',
    choices: [other, choice],
    variants: [{ ...variant, id: 'other', choices: [other, choice] }],
  }
  const kept = deduplicateVisibleMenus([menu, duplicate])
  assert.equal(kept.length, 1)
  assert.equal(kept[0], menu)
  const distinct: SteamMenu[] = [
    menu,
    { ...menu, role: 'historical' },
    { ...menu, prompt: 'Where?' },
    { ...menu, note: 'Note' },
    { ...menu, variantNote: 'Variant' },
    { ...menu, choices: [{ ...choice, index: 2 }, other] },
    { ...menu, choices: [{ ...choice, text: 'Leave' }, other] },
    { ...menu, choices: [{ ...choice, nodeId: 'c' }, other] },
    { ...menu, choices: [{ ...choice, extra: true }, other] },
    { ...menu, choices: [{ ...choice, outcome: { kind: 'retry', text: 'Again' } }, other] },
    { ...menu, choices: [{ ...choice, outcome: { kind: 'conditional-retry', text: 'Again' } }, other] },
    { ...menu, choices: [{ ...choice, outcome: { kind: 'retry', text: 'Repeat' } }, other] },
    { ...menu, variants: [{ ...variant, active: true }] },
    { ...menu, variants: [{ ...variant, prompt: 'Why?' }] },
    { ...menu, variants: [{ ...variant, partner: 'B' }] },
    { ...menu, variants: [{ ...variant, choices: [{ ...choice, nodeId: 'c' }, other] }] },
  ]
  assert.deepEqual(deduplicateVisibleMenus(distinct), distinct)
})

function assertExplicitDecisions(section: NeutralSection) {
  const decisions = new Set(section.nodes.filter((node) => node.kind === 'condition').map((node) => node.id))
  const seen = new Set<string>()
  for (const edge of section.edges) {
    if (!isDrawnEdge(edge) || decisions.has(edge.from) || liveChoices.has(edge.from)) continue
    assert.ok(!seen.has(edge.from), `${edge.from} needs a condition or live choice before splitting`)
    seen.add(edge.from)
  }
}

test('only conditions and live choices can split the drawn flow', () => {
  for (const section of sections) assertExplicitDecisions(section)
})

test('a restored second wire from a date card is rejected', () => {
  const section: NeutralSection = structuredClone(guide.sections.get('public/apr-23')!)
  section.edges.push({ id: 'apr23_0010--apr23_0080', from: 'apr23_0010', to: 'apr23_0080', source: 'restored' })
  assert.throws(() => assertExplicitDecisions(section), /apr23_0010 needs a condition/)
})

test('geometry rejects escaped or overlapping slots, detached endpoints and unrelated wires', () => {
  const badge = { kind: 'badge' as const, x: 1, y: 1, width: 8, height: 5 }
  const card = { id: 'a', x: 0, y: 0, width: 20, height: 10, slots: [badge] }
  const target = { ...card, id: 'b', y: 40 }
  const wire = {
    id: 'ab',
    from: 'a',
    to: 'b',
    points: [
      { x: 10, y: 10 },
      { x: 10, y: 40 },
    ],
  }
  const other = { ...card, id: 'c', y: 15 }
  const kinds = (cards: Parameters<typeof auditGeometry>[1], edges = [wire]) =>
    auditGeometry('test', cards, edges).issues.map((issue) => issue.kind)
  assert.deepEqual(kinds([card, target]), [])
  assert.deepEqual(kinds([{ ...card, slots: [badge, { ...badge, kind: 'pill', x: 7, width: 14 }] }, target]), [
    'slot-bounds',
    'slot-overlap',
  ])
  assert.deepEqual(kinds([card, other, target]), ['edge-through-card'])
  assert.deepEqual(kinds([card, { ...target, y: 41 }]), ['endpoint'])
  const second = { ...wire, id: 'cd', from: 'c', to: 'd' }
  const errors = kinds([card, target, other, { ...target, id: 'd' }], [wire, second])
  assert.ok(errors.includes('false-merge'))
  assert.ok(errors.includes('card-overlap'))
  const across = {
    ...second,
    points: [
      { x: 0, y: 20 },
      { x: 20, y: 20 },
    ],
  }
  assert.ok(kinds([card, target, other, { ...target, id: 'd' }], [wire, across]).includes('crossing-count'))
})

test('crossed ports are rejected even for wires sharing a source or target', () => {
  const h = { edge: 'a', from: 'start', to: 'end', orient: 'h' as const, fixed: 5, lo: 0, hi: 10 }
  const v = { ...h, edge: 'b', from: 'other', to: 'next', orient: 'v' as const }
  assert.equal(crossing(h, v), 'crossing')
  assert.equal(crossing(h, { ...v, from: h.from }), 'port-crossing')
  assert.equal(crossing(h, { ...v, to: h.to }), 'port-crossing')
  assert.equal(crossing(h, { ...v, fixed: h.lo }), 'crossing')
  assert.equal(crossing(h, { ...v, fixed: h.lo, lo: h.fixed }), undefined)
})

test('condition results retain branch styling unless they award a Light Orb', () => {
  const file = 'sections/public/apr-14.json'
  const neutral = guide.sections.get(file.slice('sections/'.length, -5))!
  const { values } = readLocale('zh', file)
  const section = localizeSection(neutral, values, { choices: liveChoiceNodes(menuTable) })
  const kinds = displayKinds(section)
  for (const id of ['apr14_0060', 'apr14_0070']) assert.equal(kinds.get(id), 'condition_branch')
  section.nodes.find((node) => node.id === 'apr14_0060')!.optionStyle = 'orb'
  assert.equal(displayKinds(section).get('apr14_0060'), 'orb')
})

test('card measurement reserves wrapping space for title icons', () => {
  const section: NeutralSection = guide.sections.get('tomoyo')!
  const choices = liveChoiceNodes(menuTable)
  const { values } = readLocale('zh', 'sections/tomoyo.json')
  const localized = localizeSection(section, values, { choices, liveMenuIds: [...liveChoices] })
  const { nodes } = localized
  const kinds = displayKinds(localized)
  for (const id of ['tomoyo_0760', 'tomoyo_0720']) {
    const node = nodes.find((node) => node.id === id)!
    assert.equal(kinds.get(id), 'event')
    const content = cardSlots(localized, node, buildOptionAttribution(localized, eventMarks))
    assert.equal(content.hasIcon, true)
  }
  const card = { title: '字'.repeat(13), badges: [], actions: [] }
  assert.equal(measureCardHeight(card), 39)
  assert.ok(measureCardHeight({ ...card, hasIcon: true }) > measureCardHeight(card))
})

test('orb spending is an automatic event and never an award or a player choice', () => {
  const section: NeutralSection = guide.sections.get('nagisa')!
  const { values } = readLocale('zh', 'sections/nagisa.json')
  const { nodes } = localizeSection(section, values, { choices: liveChoiceNodes(menuTable) })
  for (const id of ['nagisa_1330', 'nagisa_1360']) {
    assert.equal(nodes.find((node) => node.id === id)?.optionStyle, 'event')
  }
})

test('chapter reading keeps menus together, respects joins and includes every note once', () => {
  for (const neutral of sections) {
    const file = neutral.sectionId + '.json'
    const { values } = readLocale('zh', 'sections/' + file)
    const { section, reading, attribution } = presentChapter(localizeSection(neutral, values), eventMarks)
    const { nodes } = computeLayout(section, { attribution })
    const notes = section.nodes.filter(
      (n) => nodes[n.id] && hasRemainingCommentBody(n, attribution.pathGroupsByParent.get(n.id) ?? []),
    )
    const ordered = reading.filter((n) => hasRemainingCommentBody(n, attribution.pathGroupsByParent.get(n.id) ?? []))
    assert.deepEqual(ordered.map((n) => n.id).sort(), notes.map((n) => n.id).sort(), file)
    const ids = reading.map((node) => node.id)
    assert.deepEqual([...ids].sort(), Object.keys(nodes).sort(), file)
    for (const { from, to } of section.edges.filter(isDrawnEdge)) {
      if (nodes[from] && nodes[to]) assert.ok(ids.indexOf(from) < ids.indexOf(to), from + ' before ' + to)
    }
    for (const id of ids.filter((id) => liveChoices.has(id))) {
      const options = section.edges
        .filter((e) => e.from === id && isDrawnEdge(e))
        .map((e) => e.to)
        .filter((to) => nodes[to] && section.nodes.find((n) => n.id === to)?.kind === 'option')
        .sort((a, b) => nodes[a].x - nodes[b].x)
      const start = ids.indexOf(id) + 1
      assert.deepEqual(ids.slice(start, start + options.length), options, id)
    }
  }
})

test('single-choice events move to children without leaving paths or empty notes', () => {
  for (const [day, parent, child] of [
    ['19', 'apr19_0120', 'apr19_0150'],
    ['24', 'apr24_0780', 'apr24_0790'],
  ]) {
    const file = 'sections/public/apr-' + day + '.json'
    const neutral = guide.sections.get(file.slice('sections/'.length, -5))!
    const { values } = readLocale('zh', file)
    const { reading, attribution } = presentChapter(localizeSection(neutral, values), eventMarks)
    assert.equal(attribution.pathGroupsByParent.has(parent), false)
    assert.ok(attribution.eventMarksByNode.get(child)?.length)
    assert.equal(
      attribution.attributedGroupsByNode.get(child)?.[0].eventNote,
      values['node.' + parent + '.comment.optionNote.0'],
    )
    assert.equal(
      hasRemainingCommentBody(
        reading.find((n) => n.id === parent)!,
        [],
      ),
      day === '24',
    )
  }
})

function chapterLayout(name: string) {
  const file = 'sections/' + name + '.json'
  const neutral: NeutralSection = guide.sections.get(file.slice('sections/'.length, -5))!
  const { values } = readLocale('zh', file)
  const { section, attribution } = presentChapter(localizeSection(neutral, values), eventMarks)
  return computeLayout(section, { attribution })
}

test('reusing chart order preserves all card and edge coordinates across save marker and width changes', () => {
  const { values } = readLocale('zh', 'sections/fuuko.json')
  const { section, attribution } = presentChapter(localizeSection(guide.sections.get('fuuko')!, values), eventMarks)
  const place = prepareLayout(section)
  const initial = place({ attribution })
  const menu = 'fuuko_1450'
  const cardHeights = new Map(Object.values(initial.nodes).map((node) => [node.id, node.height]))
  const original = cardHeights.get(menu)!
  cardHeights.set(menu, original + 27)
  for (const cardWidth of [undefined, MIN_CARD_W, undefined]) {
    const options = { attribution, cardWidth, cardHeights }
    const updated = place(options)
    assert.deepEqual(updated, computeLayout(section, options))
    const outgoing = updated.edges.find((edge) => edge.from === menu)!
    assert.equal(outgoing.points[0].y, updated.nodes[menu].y + original + 27)
  }
  cardHeights.set(menu, original)
  assert.deepEqual(place({ attribution, cardHeights }), initial)
})

test('compact card ports stay inside both endpoints even at wide joins', () => {
  for (const section of sections) {
    const { values } = readLocale('zh', 'sections/' + section.sectionId + '.json')
    const localized = localizeSection(section, values)
    const { nodes, edges } = computeLayout(localized, {
      cardWidth: MIN_CARD_W,
      attribution: buildOptionAttribution(localized, eventMarks),
    })
    for (const { id, from, to, points } of edges) {
      const start = points[0].x - nodes[from].x
      const end = points.at(-1)!.x - nodes[to].x
      assert.ok(start >= 2 && start <= MIN_CARD_W - 2, id)
      assert.ok(end >= 2 && end <= MIN_CARD_W - 2, id)
    }
  }
})

test('After Story merges stay between their parents when they fork again', () => {
  const { nodes, edges } = chapterLayout('after-story')
  for (const id of ['after_story_1330', 'after_story_1770', 'after_story_1831']) {
    const parents = edges.filter((e) => e.to === id).map((e) => nodes[e.from].x)
    assert.ok(nodes[id].x >= Math.min(...parents) && nodes[id].x <= Math.max(...parents), id)
  }
})

test('Fuko singleton rows without bypasses share a vertical spine', () => {
  const { nodes, edges, layers } = chapterLayout('fuuko')
  const cuts = layers.filter(
    ({ layer, ids }) =>
      ids.length === 1 && !edges.some((e) => nodes[e.from].layer < layer && nodes[e.to].layer > layer),
  )
  assert.ok(cuts.length > 1)
  assert.equal(new Set(cuts.map(({ ids }) => nodes[ids[0]].x)).size, 1)
})

test('layout contracts a hidden chain and preserves visible branches', () => {
  const ids = ['start', 'hidden1', 'hidden2', 'left', 'right']
  const section: Section = {
    sectionId: 'test',
    route: 'test',
    title: '',
    subtitle: '',
    subgraphs: [],
    nodes: ids.map((id) => ({
      id,
      kind: 'option',
      text: id,
      jumps: [],
      routeBadges: [],
      visibility: id.startsWith('hidden') ? 'hidden' : undefined,
    })),
    edges: [
      ['start', 'hidden1'],
      ['hidden1', 'hidden2'],
      ['hidden2', 'left'],
      ['hidden1', 'right'],
      ['start', 'right'],
    ].map(([from, to]) => ({
      id: from + '--' + to,
      from,
      to,
      source: 'direct',
    })),
  }
  const layout = computeLayout(section, { attribution: buildOptionAttribution(section, []) })
  assert.deepEqual(Object.keys(layout.nodes).sort(), ['left', 'right', 'start'])
  assert.deepEqual(layout.edges.map((edge) => edge.id).sort(), ['start--left', 'start--right'])
})

test('Markdown pairs local answers with their fork in each language', async () => {
  const server = sharedServer
  const { chapterMarkdown } = await server.ssrLoadModule('/src/chapter-http.server.ts')
  for (const [prefix, warning] of [
    ['zh', '剧透警告'],
    ['en', 'Spoiler warning'],
    ['ja', 'ネタバレ注意'],
  ] as const) {
    for (const [id, question, answer] of [
      ['fuuko_0230', 'fuuko_0180', 'fuuko_0220'],
      ['fuuko_0850', 'fuuko_0820', 'fuuko_0830'],
      ['misae_0060', 'misae_0020', 'misae_0030'],
      ['yukine_0160', 'yukine_0130', 'yukine_0140'],
    ]) {
      const sectionId = id.split('_')[0]
      const markdown = '/' + prefix + '/guide-markdown/' + sectionId
      const response: Response = await chapterMarkdown(prefix, sectionId)
      const output = await response.text()
      assert.ok(output.startsWith('# ') && output.split('\n')[2].startsWith('> ' + warning))
      const card = output.split('`' + id + '` · ')[1].split('\n## ')[0]
      for (const key of [question, answer]) assert.ok(card.includes(markdown + '#' + key + ')'))
      if (id === 'fuuko_0230') {
        assert.deepEqual(card.match(/#fuuko_\d+\) → /g)?.sort(), ['#fuuko_0180) → ', '#fuuko_0190) → '])
      }
      assert.doesNotMatch(output, /\]\([^)]*\/guide\//)
    }
  }
})

test('history and search labels use the locale separator', () => {
  const node = { kind: 'option' as const, sectionId: 's', nodeId: 'n', text: 'A' }
  const hit = { ...node, routeLabel: 'R', sectionTitle: 'S', parent: 'P' }
  assert.equal(localeSeparator('zh'), ' · ')
  for (const lang of ['ja', 'zh-CN', 'en'] as const) {
    const sep = lang === 'ja' ? '・' : ' · '
    assert.equal(localeSeparator(lang), sep)
    assert.equal(historyLabel('D', undefined, 'A', undefined, lang), 'D' + sep + 'A')
    assert.equal(resultContext(hit, lang), ['R', 'S', 'P'].join(sep))
  }
})

test('shared locale punctuation helpers match locale typography rules', () => {
  assert.equal(localeSlash('zh'), ' / ')
  assert.deepEqual(localeParenPair('zh'), ['（', '）'])
  assert.deepEqual(localeParenPair('zh', true), ['（', '）'])
  assert.equal(localeParens('zh', 'X'), '（X）')
  assert.equal(localeSentenceJoin('zh', ['A', '', undefined, 'B']), 'AB')

  for (const lang of ['ja', 'zh-CN', 'en'] as const) {
    assert.equal(localeSlash(lang), lang === 'ja' ? '／' : ' / ')
    assert.deepEqual(localeParenPair(lang), lang === 'en' ? ['(', ')'] : ['（', '）'])
    assert.deepEqual(localeParenPair(lang, true), lang === 'en' ? [' (', ')'] : ['（', '）'])
    assert.equal(localeParens(lang, 'X'), lang === 'en' ? ' (X)' : '（X）')
    assert.equal(localeSentenceJoin(lang, ['A', '', null, false, 'B']), lang === 'en' ? 'A B' : 'AB')
  }
})

test('SEO head builders use the locale separator in document and social titles', async () => {
  const server = sharedServer
  const { editorialHead, chapterHead, introHead } = await server.ssrLoadModule('/src/seo.ts')
  const { loadCore, loadUi, m, routeLabel } = await server.ssrLoadModule('/src/i18n.ts')
  const { loadChapter } = await server.ssrLoadModule('/src/chapter-content.ts')
  const titleFields = (head: { meta?: Array<Record<string, string>> }) => {
    const meta = head.meta ?? []
    return {
      title: meta.find((entry) => 'title' in entry)?.title,
      ogTitle: meta.find((entry) => entry.property === 'og:title')?.content,
      ogAlt: meta.find((entry) => entry.property === 'og:image:alt')?.content,
      twitterTitle: meta.find((entry) => entry.name === 'twitter:title')?.content,
      twitterAlt: meta.find((entry) => entry.name === 'twitter:image:alt')?.content,
    }
  }
  for (const [prefix, lang] of [
    ['ja', 'ja'],
    ['zh', 'zh-CN'],
    ['en', 'en'],
  ] as const) {
    await Promise.all([loadUi(lang), loadCore(lang)])
    const sep = lang === 'ja' ? '・' : ' · '
    const catalog = guide.catalogs[prefix]
    const homeTitle = 'CLANNAD.MOE' + sep + catalog.editorial.home.cardSubtitle
    const buyTitle = catalog.editorial.buy.title + sep + 'CLANNAD.MOE'
    const introTitle = m.ui_intro({}, { locale: lang }) + sep + 'CLANNAD.MOE'
    const chapter = await loadChapter('public/apr-14', lang)
    assert.ok(chapter)
    const chapterTitle = routeLabel(lang, chapter.section.route) + sep + chapter.section.title + sep + 'CLANNAD.MOE'
    for (const [name, head, expected] of [
      ['home', editorialHead('home')({ match: { context: { lang } } }), homeTitle],
      ['buy', editorialHead('buy')({ match: { context: { lang } } }), buyTitle],
      ['intro', introHead({ match: { context: { lang } } }), introTitle],
      ['chapter', chapterHead({ loaderData: { lang, section: chapter.section } }), chapterTitle],
    ] as const) {
      assert.deepEqual(
        titleFields(head),
        {
          title: expected,
          ogTitle: expected,
          ogAlt: expected,
          twitterTitle: expected,
          twitterAlt: expected,
        },
        lang + ' ' + name,
      )
    }
  }
})

test('chapterHead BreadcrumbList preserves localized route names without duplicating them', async () => {
  const server = sharedServer
  const { chapterHead } = await server.ssrLoadModule('/src/seo.ts')
  const { loadCore, loadUi, routeLabel } = await server.ssrLoadModule('/src/i18n.ts')
  const { loadChapter } = await server.ssrLoadModule('/src/chapter-content.ts')
  const breadcrumbsOf = (head: { scripts?: Array<{ children?: string }> }) => {
    const jsonLd = JSON.parse(head.scripts?.[0]?.children ?? '{}')
    const list = jsonLd['@graph']?.find((node: { '@type'?: string }) => node['@type'] === 'BreadcrumbList')
    assert.ok(list, 'missing BreadcrumbList')
    return list.itemListElement as Array<{ position: number; name: string; item: string }>
  }
  for (const lang of ['zh-CN', 'en', 'ja'] as const) {
    await Promise.all([loadUi(lang), loadCore(lang)])
    const sep = lang === 'ja' ? '・' : ' · '
    const load = async (sectionId: string) => {
      const chapter = await loadChapter(sectionId, lang)
      assert.ok(chapter, lang + ' ' + sectionId)
      const items = breadcrumbsOf(chapterHead({ loaderData: { lang, section: chapter.section } }))
      assert.equal(
        new Set(items.map((crumb) => crumb.item)).size,
        items.length,
        lang + ' ' + sectionId + ' unique URLs',
      )
      return { section: chapter.section, route: routeLabel(lang, chapter.section.route), items }
    }

    const apr14 = await load('public/apr-14')
    assert.equal(apr14.items.length, 3, lang + ' public/apr-14 crumb count')
    assert.equal(apr14.items[2].name, apr14.route + sep + apr14.section.title, lang + ' public/apr-14 final crumb')

    const apr15 = await load('public/apr-15')
    assert.equal(apr15.items.length, 4, lang + ' public/apr-15 crumb count')
    assert.equal(apr15.items[2].name, apr15.route, lang + ' public/apr-15 parent crumb')
    assert.equal(apr15.items[3].name, apr15.section.title, lang + ' public/apr-15 final crumb')

    const yukine = await load('yukine')
    const sunohara = await load('sunohara')
    assert.equal(yukine.items.length, 3, lang + ' yukine crumb count')
    assert.equal(sunohara.items.length, 3, lang + ' sunohara crumb count')
    assert.equal(yukine.items[2].name, yukine.route + sep + yukine.section.title, lang + ' yukine final crumb')
    assert.equal(sunohara.items[2].name, sunohara.route + sep + sunohara.section.title, lang + ' sunohara final crumb')
    assert.notEqual(yukine.items[2].name, sunohara.items[2].name, lang + ' yukine vs sunohara distinct')

    for (const id of ['fuuko', 'after-story'] as const) {
      const single = await load(id)
      assert.equal(single.items.length, 3, lang + ' ' + id + ' crumb count')
      assert.equal(single.items[2].name, single.route, lang + ' ' + id + ' avoids duplicate route name')
    }
  }
})

test('chapter Markdown headers and 404 responses are localized per locale', async () => {
  const server = sharedServer
  const { chapterMarkdown, negotiateChapter } = await server.ssrLoadModule('/src/chapter-http.server.ts')
  const englishHeaderTokens = [
    'Spoiler warning:',
    '2008 KamiKey/KeyFC guide',
    'Project content license:',
    'Separate access policy:',
    '- Locale: ',
    '- Section ID: ',
    '- Route: ',
    '- Canonical source: ',
  ]
  for (const prefix of ['zh', 'ja', 'en'] as const) {
    const lang = languageFromPrefix(prefix)!
    const catalog = guide.catalogs[prefix].markdown
    const response: Response = await chapterMarkdown(prefix, 'nagisa')
    assert.equal(response.status, 200)
    const header = (await response.text()).split('\n## ')[0]
    assert.ok(header.includes('> ' + catalog.warning), prefix + ' warning')
    assert.ok(header.includes('> ' + catalog.credit), prefix + ' credit')
    assert.ok(header.includes('> ' + catalog.llmPolicyNotice), prefix + ' llmPolicyNotice')
    assert.ok(header.includes('- ' + catalog.locale + ': `' + lang + '`'), prefix + ' locale')
    assert.ok(header.includes('- ' + catalog.sectionId + ': `nagisa`'), prefix + ' sectionId')
    assert.ok(header.includes('- ' + catalog.route + ': '), prefix + ' route')
    assert.ok(
      header.includes('- ' + catalog.canonicalSource + ': `https://clannad.moe/' + prefix + '/guide/nagisa`'),
      prefix + ' canonicalSource',
    )
    if (prefix !== 'en') {
      for (const token of englishHeaderTokens) {
        assert.ok(!header.includes(token), prefix + ' should not include English header token: ' + token)
      }
    }

    const ui = JSON.parse(fs.readFileSync('packages/web/messages/' + lang + '.json', 'utf8'))
    const direct404: Response = await chapterMarkdown(prefix, 'nonexistent-section')
    assert.equal(direct404.status, 404)
    assert.equal(direct404.headers.get('content-type'), 'text/plain; charset=utf-8')
    assert.equal(await direct404.text(), ui.ui_not_found)

    const negotiated404: Response = await negotiateChapter(
      new Request('https://clannad.moe/' + prefix + '/guide/nonexistent-section', {
        headers: { Accept: 'text/markdown' },
      }),
      { lang: prefix, route: 'nonexistent-section' },
    )
    assert.equal(negotiated404.status, 404)
    assert.equal(negotiated404.headers.get('content-type'), 'text/plain; charset=utf-8')
    assert.equal(await negotiated404.text(), ui.ui_not_found)
  }

  for (const invalidResponse of [
    await chapterMarkdown('fr', 'nagisa'),
    await negotiateChapter(
      new Request('https://clannad.moe/fr/guide/nagisa', { headers: { Accept: 'text/markdown' } }),
      { lang: 'fr', route: 'nagisa' },
    ),
  ]) {
    assert.equal(invalidResponse.status, 404)
    assert.equal(invalidResponse.headers.get('content-type'), 'text/plain; charset=utf-8')
    assert.equal(await invalidResponse.text(), 'Chapter not found')
  }

  assert.equal(
    negotiateChapter(new Request('https://clannad.moe/zh/guide/nagisa', { headers: { Accept: 'text/html' } }), {
      lang: 'zh',
      route: 'nagisa',
    }),
    undefined,
  )
})

test('chapter Markdown keeps variants nested and retries attached to their choice', () => {
  const chapter: ChapterContent = {
    lang: 'en',
    title: 'Example [April 20]',
    route: 'Common Route',
    sectionId: 'example',
    nodes: [
      {
        id: 'example_0010',
        title: 'Decide',
        kind: 'Choice',
        cardKind: 'selection',
        semanticKind: 'choice-menu',
        isOption: false,
        notes: [{ id: 'example', text: 'Returns only when the condition is met.' }],
        groups: [
          {
            label: 'Game choices',
            ordered: true,
            items: [
              {
                parts: [
                  { text: 'Take a chance' },
                  { text: ' — Conditional retry', target: { sectionId: 'example', nodeId: 'example_0010' } },
                ],
              },
              { parts: [{ text: 'Leave' }] },
            ],
          },
          {
            label: 'Other teammate variants',
            items: [
              {
                parts: [{ text: 'Teammate A' }],
                groups: [{ label: '', ordered: true, items: [{ parts: [{ text: 'Pass to A & B' }] }] }],
              },
            ],
          },
        ],
      },
    ],
  }
  const markdown = renderChapterMarkdown(chapter, [])
  assert.equal(markdown, renderChapterMarkdown(structuredClone(chapter), []))
  assert.ok(markdown.startsWith('# Example \\[April 20\\]\n'))
  assert.ok(
    markdown.includes(
      '1. Take a chance[ — Conditional retry](https://clannad.moe/en/guide-markdown/example#example_0010)\n2. Leave\n',
    ),
  )
  assert.ok(markdown.includes('- Teammate A\n  1. Pass to A &amp; B\n'))
})

test('brand dango mark and favicon stay lineless, flat, and geometrically synced', () => {
  const favicon = fs.readFileSync('packages/web/public/favicon.svg', 'utf8')
  const brand = fs.readFileSync('packages/web/src/brand.tsx', 'utf8')
  const dangoBlock = brand.slice(brand.indexOf('export function DangoSvg'))
  for (const [name, src] of [
    ['favicon.svg', favicon],
    ['DangoSvg', dangoBlock],
  ]) {
    assert.doesNotMatch(src, /\bstroke\b|stroke-/i, `${name} must stay lineless`)
    assert.doesNotMatch(src, /Gradient|clipPath/i, `${name} must stay flat without gradients or clip paths`)
  }
  const paths = (src: string) => [...src.matchAll(/\bd="([^"]+)"/g)].map((match) => match[1])
  const ellipses = (src: string) =>
    [...src.matchAll(/<ellipse\s+cx="([^"]+)"\s+cy="([^"]+)"\s+rx="([^"]+)"\s+ry="([^"]+)"/g)].map((m) => m.slice(1, 5))
  assert.deepEqual(paths(favicon), paths(dangoBlock))
  assert.equal(paths(favicon).length, 4)
  assert.deepEqual(ellipses(favicon), ellipses(dangoBlock))
  assert.equal(ellipses(favicon).length, 2)
  const sakura = brand.match(/sakura:\s*\{([^}]+)\}/)?.[1] ?? ''
  const sakuraHexes = [...sakura.matchAll(/#[0-9a-f]{6}/gi)].map((m) => m[0].toLowerCase())
  const faviconDangoHexes = [...favicon.slice(favicon.indexOf('<g ')).matchAll(/fill="(#[0-9a-f]{6})"/gi)].map((m) =>
    m[1].toLowerCase(),
  )
  assert.equal(sakuraHexes.length, 4)
  assert.deepEqual([...new Set(faviconDangoHexes)], sakuraHexes)
})

test('SSR guide loader includes chapter content and slices the node index only for deep links', async () => {
  const server = sharedServer
  const { loadGuideRoute } = await server.ssrLoadModule('/src/routes/$lang/guide/-guide-page.tsx')

  const chapterOnly = await loadGuideRoute('en', 'nagisa', undefined, '')
  assert.ok(chapterOnly.content && chapterOnly.content.nodes.length > 0)
  assert.equal(chapterOnly.nodeIndex, null)

  const deepLink = await loadGuideRoute('en', 'nagisa', undefined, 'nagisa_0010')
  assert.ok(deepLink.content && deepLink.content.nodes.length > 0)
  assert.ok(deepLink.nodeIndex)
  const sliceKeys = Object.keys(deepLink.nodeIndex)
  assert.ok(sliceKeys.includes('nagisa_0010'))
  assert.ok(sliceKeys.length < 50)
})

test('client loadGuideRoute skips presentChapter and reuses cached chapters while SSR populates content', async () => {
  const calls = { presentChapter: 0, computeLayout: 0 }
  const instrumented = { presentation: false, layout: false, clientEnv: false }
  const key = '__clannadLoaderTestCalls'
  ;(globalThis as Record<string, unknown>)[key] = calls
  onTestFinished(() => {
    delete (globalThis as Record<string, unknown>)[key]
  })
  const instrumentPlugin = {
    name: 'test-instrument-presentation',
    transform(code: string, id: string) {
      if (id.endsWith('/packages/web/src/presentation.ts')) {
        const needle = 'const attribution = buildOptionAttribution(section, eventMarks)'
        assert.ok(code.includes(needle))
        instrumented.presentation = true
        return code.replace(needle, `globalThis.${key}.presentChapter++;\n  ${needle}`)
      }
      if (id.endsWith('/packages/web/src/layout.ts')) {
        const needle = 'return prepareLayout(input)(options)'
        assert.ok(code.includes(needle))
        instrumented.layout = true
        return code.replace(needle, `globalThis.${key}.computeLayout++;\n  ${needle}`)
      }
      return null
    },
  }
  const clientEnvPlugin = {
    name: 'test-client-ssr-false',
    enforce: 'pre' as const,
    transform(code: string, id: string) {
      if (id.endsWith('/packages/web/src/routes/$lang/guide/-guide-page.tsx')) {
        assert.ok(code.includes('import.meta.env.SSR'))
        instrumented.clientEnv = true
        return code.replaceAll('import.meta.env.SSR', 'false')
      }
      return null
    },
  }

  const clientServer = await presentationServer([clientEnvPlugin, instrumentPlugin])
  onTestFinished(() => clientServer.close())
  const { loadGuideRoute: loadClientGuideRoute } = await clientServer.ssrLoadModule(
    '/src/routes/$lang/guide/-guide-page.tsx',
  )
  const {
    cacheChapter,
    getCachedChapter,
    loadChapter: loadClientChapter,
  } = await clientServer.ssrLoadModule('/src/chapter-content.ts')
  const { isNotFound } = await clientServer.ssrLoadModule('@tanstack/react-router')

  const uncached = await loadClientGuideRoute('en', 'fuuko', undefined, '')
  assert.equal(instrumented.clientEnv, true)
  assert.equal(instrumented.presentation, true)
  assert.equal(instrumented.layout, true)
  assert.equal(uncached.section.sectionId, 'fuuko')
  assert.equal(uncached.content, null)
  assert.equal(getCachedChapter('fuuko', 'en'), undefined)
  assert.equal(calls.presentChapter, 0, 'client loadGuideRoute must not call presentChapter')
  assert.equal(calls.computeLayout, 0, 'client loadGuideRoute must not call computeLayout')

  // Cached ready entry is reused without invoking presentChapter.
  const sentinelSection = { ...uncached.section }
  const sentinelContent: ChapterContent = {
    lang: 'en',
    sectionId: 'fuuko',
    title: uncached.section.title,
    route: uncached.section.route,
    nodes: [],
  }
  cacheChapter(sentinelSection, sentinelContent)
  const fromCache = await loadClientGuideRoute('en', 'fuuko', undefined, '')
  assert.equal(fromCache.section, sentinelSection)
  assert.equal(fromCache.content, sentinelContent)
  assert.equal(calls.presentChapter, 0)
  assert.equal(calls.computeLayout, 0)

  // Missing chapter still throws TanStack Router notFound().
  await assert.rejects(() => loadClientGuideRoute('en', 'nonexistent-route', undefined, ''), isNotFound)

  // On-demand reading mode loadChapter still computes presentation and caches content.
  const loaded = await loadClientChapter('nagisa', 'en')
  assert.ok(loaded?.content.nodes.length)
  assert.equal(calls.presentChapter, 1)
  assert.equal(calls.computeLayout, 1)

  // SSR loadGuideRoute still invokes loadChapter and populates both section and content.
  const ssrServer = await presentationServer([instrumentPlugin])
  onTestFinished(() => ssrServer.close())
  const { loadGuideRoute: loadSsrGuideRoute } = await ssrServer.ssrLoadModule('/src/routes/$lang/guide/-guide-page.tsx')
  calls.presentChapter = 0
  calls.computeLayout = 0
  const ssrResult = await loadSsrGuideRoute('en', 'fuuko', undefined, '')
  assert.equal(ssrResult.section.sectionId, 'fuuko')
  assert.ok(ssrResult.content && ssrResult.content.nodes.length > 0)
  assert.equal(calls.presentChapter, 1)
  assert.equal(calls.computeLayout, 1)
})

test('shortEventLabel, cardSlots, and EventBadge shorten compound event labels across locales', async () => {
  const expectedShort = {
    zh: { Spell: '有纪宁的咒语', Baseball: '枪战游戏' },
    en: { Spell: 'Yukine’s spells', Baseball: 'Gunfight' },
    ja: { Spell: '有紀寧のおまじない', Baseball: '銃撃戦ゲーム' },
  } as const
  const singleMarks = ['64HIT', 'Basketball', 'FakeGF', 'Master', 'Impression', 'Graduation'] as const
  const node: Section['nodes'][number] = {
    id: 'test_0010',
    kind: 'option',
    text: 'Choice',
    jumps: [],
    routeBadges: [],
  }
  const section: Section = {
    sectionId: 'test',
    route: 'test',
    title: '',
    subtitle: '',
    subgraphs: [],
    nodes: [node],
    edges: [],
  }
  const attribution = (marks: string[]) => ({
    eventMarksByNode: new Map([[node.id, marks]]),
    attributedGroupsByNode: new Map(),
    pathGroupsByParent: new Map(),
  })

  for (const key of searchLocales) {
    const { values } = readLocale(key, 'core.json')
    const event = (mark: string) => values['event.' + mark + '.label']
    const compoundSlots = cardSlots(section, node, attribution(['Spell', 'Baseball']), {
      save: false,
      ui: () => '',
      event,
      count: String,
      sectionTitle: (id) => id,
    })
    assert.deepEqual(
      compoundSlots.badges,
      (['Spell', 'Baseball'] as const).map((mark) => ({
        kind: 'event',
        mark,
        fullLabel: event(mark),
        label: expectedShort[key][mark],
      })),
      key,
    )
    for (const mark of ['Spell', 'Baseball'] as const) {
      assert.equal(shortEventLabel(event(mark)), expectedShort[key][mark], `${key} ${mark}`)
    }
    for (const mark of singleMarks) {
      const fullLabel = event(mark)
      assert.equal(shortEventLabel(fullLabel), fullLabel, `${key} ${mark}`)
      const singleSlots = cardSlots(section, node, attribution([mark]), {
        save: false,
        ui: () => '',
        event,
        count: String,
        sectionTitle: (id) => id,
      })
      assert.deepEqual(singleSlots.badges, [{ kind: 'event', mark, fullLabel, label: fullLabel }], `${key} ${mark}`)
    }
  }

  const server = sharedServer
  const { loadCore, loadUi } = await server.ssrLoadModule('/src/i18n.ts')
  const { EventBadge } = await server.ssrLoadModule('/src/flowchart-node-card.tsx')
  for (const key of searchLocales) {
    const lang = languageFromPrefix(key)!
    await Promise.all([loadUi(lang), loadCore(lang)])
    const { values } = readLocale(key, 'core.json')
    for (const mark of ['Spell', 'Baseball'] as const) {
      const fullLabel = values['event.' + mark + '.label']
      const shortLabel = expectedShort[key][mark]
      const defaultHtml = renderSurface(EventBadge, { lang, mark })
      assert.ok(defaultHtml.includes(`title="${fullLabel}"`), `${key} ${mark} default title`)
      assert.ok(defaultHtml.includes(`aria-label="${fullLabel}"`), `${key} ${mark} default aria-label`)
      assert.ok(defaultHtml.includes(`<span>${shortLabel}</span>`), `${key} ${mark} default span`)

      const fullHtml = renderSurface(EventBadge, { lang, mark, full: true })
      assert.ok(fullHtml.includes(`title="${fullLabel}"`), `${key} ${mark} full title`)
      assert.ok(fullHtml.includes(`aria-label="${fullLabel}"`), `${key} ${mark} full aria-label`)
      assert.ok(fullHtml.includes(`<span>${fullLabel}</span>`), `${key} ${mark} full span`)
    }
  }
})

test('chapterTitles skips condition branches, falls back on duplicate safeTag, and propagates parent qualifiers', () => {
  const baseNode = (id: string, kind: Section['nodes'][number]['kind'], text: string) => ({
    id,
    kind,
    text,
    routeBadges: [],
    jumps: [],
  })
  const section: Section = {
    sectionId: 'test',
    title: 'Test',
    subtitle: '',
    route: 'Test',
    subgraphs: [],
    liveMenuIds: ['m1', 'm2'],
    nodes: [
      baseNode('cond1', 'condition', 'Check A'),
      baseNode('cond2', 'condition', 'Check B'),
      baseNode('yes1', 'selection', 'Yes'),
      baseNode('yes2', 'selection', 'Yes'),
      baseNode('m1', 'selection', 'Botan menu'),
      baseNode('m2', 'selection', 'Botan menu'),
      baseNode('c1', 'option', 'Throw Botan'),
      baseNode('c2', 'option', 'Throw Botan'),
      baseNode('after1', 'condition', 'Tomoyo branch'),
      baseNode('after2', 'condition', 'Fuko branch'),
      baseNode('d1', 'date', 'April 28'),
      baseNode('d2', 'date', 'April 29'),
      {
        ...baseNode('e1', 'quit', 'Bad Ending'),
        endingMeta: { safeTag: 'Shared tag', guideNote: 'Note 1' },
      },
      {
        ...baseNode('e2', 'quit', 'Bad Ending'),
        endingMeta: { safeTag: 'Shared tag', guideNote: 'Note 2' },
      },
    ],
    edges: [
      { id: '1', from: 'cond1', to: 'yes1', source: 'guidebook' },
      { id: '2', from: 'cond2', to: 'yes2', source: 'guidebook' },
      { id: '3', from: 'm1', to: 'c1', source: 'guidebook' },
      { id: '4', from: 'm2', to: 'c2', source: 'guidebook' },
      { id: '5', from: 'c1', to: 'after1', source: 'guidebook' },
      { id: '6', from: 'c2', to: 'after2', source: 'guidebook' },
      { id: '7', from: 'd1', to: 'e1', source: 'guidebook' },
      { id: '8', from: 'd2', to: 'e2', source: 'guidebook' },
    ],
  }
  const table = {
    nodes: {},
    menus: [
      {
        scriptMenuId: 's1',
        parentId: 'm1',
        role: 'live-choice' as const,
        choices: [{ index: 0, text: 'Throw Botan', nodeId: 'c1' }],
      },
      {
        scriptMenuId: 's2',
        parentId: 'm2',
        role: 'live-choice' as const,
        choices: [{ index: 0, text: 'Throw Botan', nodeId: 'c2' }],
      },
    ],
  }
  const { qualify } = chapterTitles(section, table, (date) => `Next branch on ${date}`)
  assert.equal(qualify('yes1', 'Yes'), 'Yes')
  assert.equal(qualify('yes2', 'Yes'), 'Yes')
  assert.equal(qualify('m1', 'Botan menu'), 'Botan menu · Tomoyo branch')
  assert.equal(qualify('m2', 'Botan menu'), 'Botan menu · Fuko branch')
  assert.equal(qualify('c1', 'Throw Botan'), 'Throw Botan · Botan menu · Tomoyo branch')
  assert.equal(qualify('c2', 'Throw Botan'), 'Throw Botan · Botan menu · Fuko branch')
  assert.equal(qualify('e1', 'Bad Ending'), 'Bad Ending · Next branch on April 28')
  assert.equal(qualify('e2', 'Bad Ending'), 'Bad Ending · Next branch on April 29')
})

test('English count messages use singular and plural MF2 forms', async () => {
  const server = sharedServer
  const { loadUi, m } = await server.ssrLoadModule('/src/i18n.ts')
  await loadUi('en')
  const locale = { locale: 'en' as const }

  assert.equal(m.ui_plan_need_orbs_max({ count: 1, held: 2 }, locale), 'Requires at most 1 Light Orb (currently 2)')
  assert.equal(m.ui_plan_need_orbs_max({ count: 2, held: 3 }, locale), 'Requires at most 2 Light Orbs (currently 3)')
  assert.equal(m.ui_save_scanned({ count: 1 }, locale), 'Scanned 1 .sav file')
  assert.equal(m.ui_save_scanned({ count: 2 }, locale), 'Scanned 2 .sav files')
  assert.equal(m.ui_save_targets({ count: 1 }, locale), 'Synced 1 ending and event record')
  assert.equal(m.ui_save_targets({ count: 2 }, locale), 'Synced 2 ending and event records')
  assert.equal(m.ui_event_count({ count: 1 }, locale), '+1 event')
  assert.equal(m.ui_event_count({ count: 2 }, locale), '+2 events')
})

test('savePointsForGuide localizes event requirement keys and falls back when absent', async () => {
  const server = sharedServer
  const i18nMod = await server.moduleGraph.getModuleByUrl('/src/i18n.ts')
  if (i18nMod) server.moduleGraph.invalidateModule(i18nMod)
  const { loadUi, loadCore } = await server.ssrLoadModule('/src/i18n.ts')
  const { loadPlannerDomain } = await server.ssrLoadModule('/src/planner-domain.ts')
  const { pathPlanner, plannerData, savePointsForGuide } = await loadPlannerDomain()

  const saveMenu = plannerData.savePoints[0].menu
  const origRequirements = pathPlanner.requirements
  onTestFinished(() => {
    pathPlanner.requirements = origRequirements
  })
  pathPlanner.requirements = (progress: string[], school?: unknown) => {
    const base = origRequirements(progress, school)
    const missing = new Map(base.missing)
    const existing = (missing.get(saveMenu) ?? []) as unknown[]
    missing.set(saveMenu, [
      ...existing,
      ...(['Master', '64HIT', 'UnknownEvent'] as const).map((key) => ({
        kind: 'progress' as const,
        matches: true,
        requirement: { kind: 'event' as const, key },
      })),
    ])
    return { ...base, missing }
  }

  for (const key of searchLocales) {
    const lang = languageFromPrefix(key)!
    const ui = JSON.parse(fs.readFileSync('packages/web/messages/' + lang + '.json', 'utf8'))
    const core = readLocale(key, 'core.json').values
    const index = new Map(Object.entries(buildNodeIndex(key)))

    await loadUi(lang)
    // Before core.json is loaded, event keys fall back safely to their raw key.
    const beforeMissing = savePointsForGuide(new Set(), index, lang).get(saveMenu)!.missing
    for (const eventKey of ['Master', '64HIT', 'UnknownEvent']) {
      const raw = ui.ui_plan_event_need.replace('{event}', eventKey)
      assert.ok(beforeMissing.includes(raw), `${lang} fallback before loadCore should include ${raw}`)
    }

    await loadCore(lang)
    const afterMissing = savePointsForGuide(new Set(), index, lang).get(saveMenu)!.missing
    for (const eventKey of ['Master', '64HIT']) {
      const label = core['event.' + eventKey + '.label']
      assert.ok(label, `missing core label for ${lang} ${eventKey}`)
      const expected = ui.ui_plan_event_need.replace('{event}', label)
      const raw = ui.ui_plan_event_need.replace('{event}', eventKey)
      assert.ok(afterMissing.includes(expected), `${lang} should include localized ${expected}`)
      assert.ok(!afterMissing.includes(raw), `${lang} should not leak raw ${raw}`)
    }
    // Unknown event keys fall back to the raw key even after core.json is loaded.
    const unknownFallback = ui.ui_plan_event_need.replace('{event}', 'UnknownEvent')
    assert.ok(afterMissing.includes(unknownFallback), `${lang} should fall back for absent key`)
  }
})

test('clearRequirementLabel and savePointsForGuide format multi-ending clears across locales', async () => {
  const server = sharedServer
  const { loadUi } = await server.ssrLoadModule('/src/i18n.ts')
  const { loadPlannerDomain } = await server.ssrLoadModule('/src/planner-domain.ts')
  const { clearLabelTarget, clearRequirementLabel, pathPlanner, plannerData, plannerTargets, savePointsForGuide } =
    await loadPlannerDomain()

  const saveMenu = plannerData.savePoints[0].menu
  const origRequirements = pathPlanner.requirements
  onTestFinished(() => {
    pathPlanner.requirements = origRequirements
  })
  pathPlanner.requirements = (progress: string[], school?: unknown) => {
    const base = origRequirements(progress, school)
    const missing = new Map(base.missing)
    const existing = (missing.get(saveMenu) ?? []) as unknown[]
    missing.set(saveMenu, [
      ...existing,
      { kind: 'clear' as const, flag: 2, matches: true },
      { kind: 'clear' as const, flag: 2, matches: false },
    ])
    return { ...base, missing }
  }

  const compositeTarget = plannerTargets.find((target: { routes?: unknown }) => Boolean(target.routes))
  assert.ok(compositeTarget)
  const compositeFlag = compositeTarget.routes[0].find(
    (gate: { kind: string; matches?: boolean }) => gate.kind === 'clear' && gate.matches,
  )?.flag
  assert.equal(typeof compositeFlag, 'number')
  const compositeOverride = clearLabelTarget(compositeFlag, compositeTarget)

  const expectedByLocale: Record<string, string> = {
    en: 'Fuko’s True Ending, Fuko’s Good Ending 1, or Fuko’s Good Ending 2',
    zh: '风子 True Ending、风子 Good Ending 1或风子 Good Ending 2',
    ja: '風子トゥルーエンド、風子グッドエンド 1、または風子グッドエンド 2',
  }

  for (const key of searchLocales) {
    const lang = languageFromPrefix(key)!
    const ui = JSON.parse(fs.readFileSync('packages/web/messages/' + lang + '.json', 'utf8'))
    const index = new Map(Object.entries(buildNodeIndex(key)))
    const title = (id: string) => index.get(id)!.text

    await loadUi(lang)
    const expected = expectedByLocale[key]
    for (const wishId of ['nagisa_1330', 'nagisa_1360']) {
      const wishTarget = plannerTargets.find((target: { id: string }) => target.id === wishId)
      assert.ok(wishTarget)
      assert.equal(clearRequirementLabel(2, lang, title, wishTarget), expected)
    }

    // Single-ending clear flags render their single title unchanged.
    assert.equal(clearRequirementLabel(1, lang, title), title('nagisa_2010'))

    // Composite route targets preserve clearLabelTarget condition overrides.
    assert.equal(clearRequirementLabel(compositeFlag, lang, title, compositeTarget), title(compositeOverride))

    // savePointsForGuide renders the same multi-ending label for both positive and negated clear gates.
    const missing = savePointsForGuide(new Set(), index, lang).get(saveMenu)!.missing
    assert.ok(missing.includes(expected), `${lang} save-point missing should include ${expected}`)
    const absent = ui.ui_plan_clear_absent.replace('{target}', expected)
    assert.ok(missing.includes(absent), `${lang} save-point missing should include ${absent}`)
  }
})

test('canonical retry rules project from jumps onto parentRetry and menus without aside duplication', () => {
  const retryNode: Parameters<typeof retryRuleFor>[0] = {
    id: 'opt_1',
    kind: 'option',
    text: 'Option 1',
    routeBadges: [],
    jumps: [
      {
        kind: 'retry',
        target: { sectionId: 'test', nodeId: 'menu_1' },
        internal: true,
        retry: { kind: 'conditional-retry', text: 'Rule A' },
      },
    ],
  }
  const plainRetryNode: Parameters<typeof retryRuleFor>[0] = {
    id: 'opt_2',
    kind: 'option',
    text: 'Option 2',
    asideNotes: ['Level note'],
    routeBadges: [],
    jumps: [{ kind: 'retry', target: { sectionId: 'test', nodeId: 'menu_1' }, internal: true }],
  }
  assert.deepEqual(retryRuleFor(retryNode), {
    parentId: 'menu_1',
    kind: 'conditional-retry',
    trigger: 'Rule A',
  })
  assert.equal(retryRuleFor(plainRetryNode), undefined)

  const menu: SteamMenu = {
    scriptMenuId: 'm1',
    parentId: 'menu_1',
    role: 'live-choice',
    choices: [
      { index: 0, text: 'Option 1', nodeId: 'opt_1' },
      { index: 1, text: 'Option 2', nodeId: 'opt_2' },
      { index: 2, text: 'Exit', nodeId: null, outcome: { kind: 'exit', text: 'Leave' } },
    ],
  }
  const [projected] = attachRetryOutcomes([menu], [retryNode, plainRetryNode])
  assert.deepEqual(projected.choices[0].outcome, { kind: 'conditional-retry', text: 'Rule A' })
  assert.equal(projected.choices[1].outcome, undefined)
  assert.deepEqual(projected.choices[2].outcome, { kind: 'exit', text: 'Leave' })
})

test('unified semantic projection preserves parity across detail, chapter reading, and Markdown', async () => {
  const server = sharedServer
  const { loadChapter, getCachedChapter, buildChapter } = await server.ssrLoadModule('/src/chapter-content.ts')
  const { chapterMarkdown } = await server.ssrLoadModule('/src/chapter-http.server.ts')
  const { loadPlannerDomain } = await server.ssrLoadModule('/src/planner-domain.ts')
  const { loadNodeIndex, loadMenuTable } = await server.ssrLoadModule('/src/data.ts')
  const { ChapterReading } = await server.ssrLoadModule('/src/chapter-reading.tsx')
  const { loadUi } = await server.ssrLoadModule('/src/i18n.ts')
  await loadUi('en')
  const ui = JSON.parse(fs.readFileSync('packages/web/messages/en.json', 'utf8'))
  const domain = await loadPlannerDomain()
  const [nodeIndex, steamMenus] = await Promise.all([loadNodeIndex('en'), loadMenuTable('en')])
  const emptySavePoints = domain.savePointsForGuide(new Set(), nodeIndex, 'en')

  let endingCount = 0
  let savePointCount = 0
  let basisOnlyCount = 0
  let ruledConditionCount = 0
  let conditionBranchParentCount = 0
  let choiceOptionParentCount = 0
  let contextualEventParentCount = 0
  let multiStepMenuCount = 0
  let multiStepGroupCount = 0

  for (const { sectionId } of sections) {
    const { section, content }: { section: Section; content: ChapterContent } = await loadChapter(sectionId, 'en')
    const html = renderSurface(ChapterReading, { chapter: content, lang: 'en', sectionId, open: true })
    const htmlWithSavePoints = renderSurface(ChapterReading, {
      chapter: content,
      savePoints: emptySavePoints,
      lang: 'en',
      sectionId,
      open: true,
    })
    const { reading: order, attribution: events } = presentChapter(section, eventMarks)
    const contentWithSavePoints: ChapterContent = buildChapter(
      section,
      order,
      events,
      'en',
      steamMenus,
      nodeIndex,
      emptySavePoints,
    )
    const markdownWithSavePoints = renderChapterMarkdown(contentWithSavePoints, [])
    const response: Response = await chapterMarkdown('en', sectionId)
    const markdown = await response.text()
    const rawNodes = new Map(section.nodes.map((node) => [node.id, node]))

    // Every chapter reading node renders CardKindPill instead of Badge variant="sky".
    assert.ok(!html.includes('bg-[var(--accent-sky-soft)] text-[var(--accent-sky-deep)]'), sectionId)
    assert.ok(!html.includes(ui.ui_plan_start_here), sectionId + ' must not render planFromHere in ChapterReading')
    assert.ok(!markdown.includes(ui.ui_plan_start_here), sectionId + ' must not render planFromHere in Markdown')
    // Save points default off: static loadChapter, default ChapterReading, and static Markdown omit save points.
    assert.ok(!html.includes('data-group="savePoint"'), sectionId + ' default ChapterReading must omit save points')
    assert.ok(
      !markdown.includes('**' + ui.ui_save_heading + '**'),
      sectionId + ' static Markdown must omit save points',
    )

    for (const entry of content.nodes) {
      const node = rawNodes.get(entry.id)!
      const nodeHtml = html.split('<li id="' + entry.id + '"')[1].split('<li id="')[0]
      const nodeHtmlWithSave = htmlWithSavePoints.split('<li id="' + entry.id + '"')[1].split('<li id="')[0]
      const nodeMd = markdown.split('<a id="' + entry.id + '"></a>')[1].split('\n## ')[0]
      const nodeMdWithSave = markdownWithSavePoints.split('<a id="' + entry.id + '"></a>')[1].split('\n## ')[0]
      const entryWithSave = contentWithSavePoints.nodes.find((n) => n.id === entry.id)!
      assert.ok(nodeHtml.includes(`data-card-kind="${entry.cardKind}"`), entry.id)
      assert.ok(nodeHtml.includes(`data-semantic-kind="${entry.semanticKind}"`), entry.id)
      assert.ok(!entry.groups.some((group) => group.kind === 'savePoint'), entry.id + ' static content omits savePoint')

      if (entry.semanticKind === 'ending') {
        endingCount++
        const safeTag = node.endingMeta?.safeTag
        assert.ok(safeTag, entry.id + ' missing safeTag')
        const escapedTag = safeTag.replaceAll('&', '&amp;').replaceAll("'", '&#x27;').replaceAll('"', '&quot;')
        assert.equal(nodeHtml.split(escapedTag).length - 1, 1, entry.id + ' safeTag once in reading')
        const headerBlock = nodeMd.split('\n\n')[1]
        const titleAlreadyHasTag = entry.title.includes(safeTag)
        assert.equal(Boolean(entry.safeTag), !titleAlreadyHasTag, entry.id)
        if (titleAlreadyHasTag) {
          assert.ok(!headerBlock.includes(safeTag), entry.id + ' must not duplicate qualified title safeTag')
        } else {
          assert.ok(headerBlock.includes(safeTag), entry.id + ' safeTag in markdown header')
        }
      }

      if (entryWithSave.groups.some((group) => group.kind === 'savePoint')) {
        savePointCount++
        assert.ok(nodeHtmlWithSave.includes('data-group="savePoint"'), entry.id)
        assert.ok(nodeMdWithSave.includes('**' + ui.ui_save_heading + '**'), entry.id)
      }

      if (entry.semanticKind === 'condition') {
        const hasRules = Boolean(node.formulaRules?.length || node.comment?.rules?.length)
        const hasHint = Boolean(node.comment?.selectSegments.length)
        const hasCaution = Boolean(node.comment?.caution)
        const hasProg = Boolean(node.progressRequirement)
        const counterFlags = new Set(guide.saves.clears.filter((c) => c.kind === 'counter').map((c) => c.flag))
        const basis = resolveConditionBasis(node, counterFlags)
        if (basis && basis !== 'retired' && !hasRules && !hasHint && !hasProg) {
          basisOnlyCount++
          const basisIdx = entry.groups.findIndex((g) => g.kind === 'basis')
          const branchIdx = entry.groups.findIndex(
            (g) => g.label === ui.ui_chapter_branches || g.itemsLabel === ui.ui_chapter_branches,
          )
          assert.ok(basisIdx >= 0, entry.id + ' missing conditionBasis group')
          if (branchIdx >= 0) assert.ok(basisIdx < branchIdx, entry.id + ' basis must precede branches')
        }
        if (hasRules || hasHint || hasCaution) {
          const branchIdx = entry.groups.findIndex(
            (g) => g.label === ui.ui_chapter_branches || g.itemsLabel === ui.ui_chapter_branches,
          )
          if (branchIdx >= 0) {
            ruledConditionCount++
            for (const kind of ['require', 'exclude', 'case', 'checklist', 'outcome', 'select', 'caution'] as const) {
              const idx = entry.groups.findIndex((g) => g.kind === kind)
              if (idx >= 0) assert.ok(idx < branchIdx, `${entry.id} ${kind} must precede branches`)
            }
          }
        }
      }

      if (entry.semanticKind === 'condition-branch') {
        conditionBranchParentCount++
        assert.ok(entry.parentLink, entry.id + ' missing parentLink')
        assert.ok(nodeHtml.includes('data-parent-link=""'), entry.id)
      }
      if (entry.semanticKind === 'choice-option') {
        choiceOptionParentCount++
        assert.ok(entry.parentLink, entry.id + ' missing parentLink')
        assert.ok(nodeHtml.includes('data-parent-link=""'), entry.id)
        // Counterexample 1: never borrow parent-menu comments onto choice-option in linear reading/markdown.
        assert.ok(!nodeHtml.includes(ui.ui_parent_menu_notes), entry.id)
        assert.ok(!nodeHtml.includes(ui.ui_parent_menu_other_paths), entry.id)
      }
      if (entry.semanticKind === 'event' && entry.parentLink) {
        contextualEventParentCount++
        assert.ok(nodeHtml.includes('data-parent-link=""'), entry.id)
      }

      const multiGroups = (node.comment?.optionGroups ?? []).filter((g) => g.choices.length > 1)
      if (multiGroups.length > 0) {
        multiStepMenuCount++
        multiStepGroupCount += multiGroups.length
        const pathGroups = entry.groups.filter((g) => g.label === ui.ui_choice_path)
        assert.equal(pathGroups.length, multiGroups.length, entry.id)
        for (const pathGroup of pathGroups) {
          assert.ok(
            pathGroup.items[0].groups?.some((child) => child.label === ui.ui_affected_events),
            entry.id + ' must nest Affected events inside Choice path',
          )
        }
      }

      // Corpus-wide invariant: commentNote never emits an orphan heading and never precedes gameplay blocks.
      const commentNoteIdx = entry.groups.findIndex((g) => g.kind === 'commentNote')
      if (commentNoteIdx >= 0) {
        const cn = entry.groups[commentNoteIdx]
        const hasSummary = Boolean(cn.note || cn.noteParts?.length || cn.items.length > 0)
        const afterGroups = entry.groups.slice(commentNoteIdx + 1)
        if (cn.label && !hasSummary) {
          assert.ok(
            afterGroups.some(
              (g) =>
                g.label === ui.ui_choice_path ||
                g.label === ui.ui_affected_events ||
                ['require', 'exclude', 'case', 'checklist', 'outcome', 'select', 'caution'].includes(g.kind ?? ''),
            ),
            entry.id + ' must not emit orphan commentNote heading',
          )
        }
        assert.ok(
          !afterGroups.some(
            (g) =>
              g.ordered ||
              g.kind === 'source' ||
              g.kind === 'basis' ||
              g.kind === 'savePoint' ||
              g.kind === 'skip' ||
              g.label === ui.ui_chapter_branches ||
              g.label === ui.ui_chapter_jumps ||
              g.label === ui.ui_routes,
          ),
          entry.id + ' must not place gameplay blocks after commentNote',
        )
        assert.ok(nodeHtml.includes('data-group="commentNote"'), entry.id + ' missing commentNote in reading')
        if (cn.label) {
          assert.ok(nodeHtml.includes('>' + cn.label + '</h3>'), entry.id + ' commentNote h3 in reading')
          assert.ok(nodeMd.includes('### ' + cn.label), entry.id + ' commentNote ### in markdown')
        }
      } else {
        assert.ok(!nodeHtml.includes('<h3 '), entry.id + ' must not emit stray h3 without commentNote')
        assert.ok(!nodeMd.includes('\n### '), entry.id + ' must not emit stray ### without commentNote')
      }
    }
  }

  assert.equal(endingCount, 49)
  assert.equal(savePointCount, 16)
  assert.equal(basisOnlyCount, 31)
  assert.ok(ruledConditionCount >= 44)
  assert.equal(conditionBranchParentCount, 473)
  assert.equal(choiceOptionParentCount, 652)
  assert.equal(contextualEventParentCount, 46)
  assert.equal(multiStepMenuCount, 9)
  assert.equal(multiStepGroupCount, 10)

  // Real-node checks: nagisa_2010, after_story_0541, after_story_0550, after_story_0660, apr15_0110
  const nagisa = await loadChapter('nagisa', 'en')
  const nagisa2010 = nagisa.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === 'nagisa_2010')!
  assert.equal(nagisa2010.positiveEnding, true)
  assert.equal(nagisa2010.safeTag, 'Festival · Yell')

  const afterStory = await loadChapter('after-story', 'en')
  const as0541 = afterStory.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === 'after_story_0541')!
  assert.equal(as0541.groups[0].kind, 'basis')
  assert.equal(as0541.groups[0].items[0].parts[0].text, ui.ui_detail_guard)
  const as0550 = afterStory.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === 'after_story_0550')!
  assert.ok(
    as0550.groups.findIndex((g: ChapterContent['nodes'][number]['groups'][number]) => g.kind === 'caution') <
      as0550.groups.findIndex(
        (g: ChapterContent['nodes'][number]['groups'][number]) =>
          g.label === ui.ui_chapter_branches || g.itemsLabel === ui.ui_chapter_branches,
      ),
  )
  const as0660 = afterStory.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === 'after_story_0660')!
  assert.equal(as0660.parentLink?.parts[0].target?.nodeId, 'after_story_0640')

  // Light Orb condition nodes surface their numeric thresholds instead of generic Counter in chapter reading and markdown.
  const afterStoryMd = renderChapterMarkdown(afterStory.content, [])
  for (const [id, expected] of [
    ['after_story_0460', ui.ui_light_orbs + ' ≥ 11'],
    ['after_story_1620', ui.ui_light_orbs + ' = 13'],
  ] as const) {
    const entry = afterStory.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === id)!
    const basisGroup = entry.groups.find((g: ChapterContent['nodes'][number]['groups'][number]) => g.kind === 'basis')!
    assert.deepEqual(
      basisGroup.items.map((row: { parts: { text: string }[] }) => row.parts.map((p) => p.text).join('')),
      [expected],
      id + ' must emit Light Orbs threshold instead of generic Counter',
    )
    const nodeMd = afterStoryMd.split('<a id="' + id + '"></a>')[1].split('\n## ')[0]
    assert.ok(nodeMd.includes('**' + ui.ui_detail_basis + '**\n\n- ' + expected), id + ' markdown orb threshold')
    assert.ok(!nodeMd.includes('- ' + ui.ui_detail_counter), id + ' markdown must not emit generic Counter')
  }

  // Event nodes with progressRequirement keep showBasisInChapter/showOrbInChapter false and emit no Condition basis group.
  for (const [sectionId, id] of [
    ['tomoyo', 'tomoyo_0520'],
    ['fuuko', 'fuuko_0850'],
  ] as const) {
    const { section, content } = await loadChapter(sectionId, 'en')
    const rawNode = section.nodes.find((n: Section['nodes'][number]) => n.id === id)!
    const { attribution } = presentChapter(section, eventMarks)
    const facts = nodeFacts(section, rawNode, 'en', {
      attribution,
      steamMenus,
      nodeIndex,
      skipExplanation: () => undefined,
    })
    const projection = projectNodeSemantics(section, rawNode, facts, { qualifiedTitle: rawNode.title })
    assert.equal(projection.conditionBasis.showBasisInChapter, false, id + ' showBasisInChapter')
    assert.equal(projection.conditionBasis.showOrbInChapter, false, id + ' showOrbInChapter')
    const entry = content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === id)!
    assert.equal(
      entry.groups.some((g: ChapterContent['nodes'][number]['groups'][number]) => g.kind === 'basis'),
      false,
      id + ' must not emit Condition basis group',
    )
    const nodeMd = renderChapterMarkdown(content, [])
      .split('<a id="' + id + '"></a>')[1]
      .split('\n## ')[0]
    assert.ok(!nodeMd.includes('**' + ui.ui_detail_basis + '**'), id + ' markdown must not emit Condition basis')
  }

  // Real-node check: apr15_0110 nests Affected events inside Choice path.
  const apr15 = await loadChapter('public/apr-15', 'en')
  const apr150110 = apr15.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === 'apr15_0110')!
  const pathGroup = apr150110.groups.find(
    (g: ChapterContent['nodes'][number]['groups'][number]) => g.label === ui.ui_choice_path,
  )!
  assert.ok(pathGroup.items[0].groups?.some((g: { label: string }) => g.label === ui.ui_affected_events))

  // Real-node commentNote ordering checks: apr18_0260, nagisa_0300, apr15_0080, apr15_0110, misae_0020, apr15_0230, apr20_0360
  const groupTags = (entry: ChapterContent['nodes'][number]) =>
    entry.groups.map((g) => g.kind ?? (g.ordered ? 'menu' : g.label))

  const apr18 = await loadChapter('public/apr-18', 'en')
  const apr180260 = apr18.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === 'apr18_0260')!
  assert.deepEqual(groupTags(apr180260), ['case', 'outcome', ui.ui_chapter_branches])

  const nagisa0300 = nagisa.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === 'nagisa_0300')!
  assert.deepEqual(groupTags(nagisa0300), ['menu', 'commentNote', ui.ui_choice_path, ui.ui_choice_path])
  assert.equal(nagisa0300.groups[1].label, ui.ui_note_label + ' · Deciding where to look')

  const apr150080 = apr15.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === 'apr15_0080')!
  assert.deepEqual(groupTags(apr150080), ['menu', 'caution'])
  assert.equal(apr150080.groups[1].label, ui.ui_caution)

  assert.deepEqual(groupTags(apr150110), ['menu', 'commentNote', ui.ui_choice_path, 'checklist', 'outcome'])
  assert.equal(apr150110.groups[1].label, ui.ui_note_label + ' · A girl alone in the courtyard')
  assert.ok(apr150110.groups[1].noteParts?.length)

  const misae = await loadChapter('misae', 'en')
  const misae0020 = misae.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === 'misae_0020')!
  assert.deepEqual(groupTags(misae0020), ['menu', 'commentNote', 'case', 'outcome', 'caution'])
  assert.equal(misae0020.groups[1].label, ui.ui_note_label + ' · Why you like Misae (1–3)')
  assert.ok(misae0020.groups[1].note)

  const apr150230 = apr15.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === 'apr15_0230')!
  assert.deepEqual(groupTags(apr150230), ['source', 'menu', ui.ui_chapter_branches, 'commentNote'])
  assert.equal(apr150230.groups[3].label, ui.ui_note_label + ' · Conditional branch')
  assert.ok(apr150230.groups[3].noteParts?.length)

  const apr20 = await loadChapter('public/apr-20', 'en')
  const apr200360 = apr20.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === 'apr20_0360')!
  assert.deepEqual(groupTags(apr200360), [ui.ui_chapter_branches, 'commentNote', 'select'])
  assert.equal(apr200360.groups[1].label, '')
  assert.ok(apr200360.groups[1].note)

  // Bulleted comment.summary preserves leading prose, inline links, and bullet items inside commentNote.
  const apr150320 = apr15.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === 'apr15_0320')!
  const apr150320Note = apr150320.groups.find(
    (g: ChapterContent['nodes'][number]['groups'][number]) => g.kind === 'commentNote',
  )!
  assert.ok(apr150320Note.noteParts?.length)
  assert.equal(apr150320Note.items.length, 2)
  assert.ok(apr150320Note.items[0].parts.some((p: { target?: unknown }) => Boolean(p.target)))

  // Counterexamples: asideNotes above Source/Branches (apr25_0020), guideNote before comment.summary & caution (nagisa_2010),
  // caution before branches with no orphan heading (after_story_0550).
  const apr25 = await loadChapter('public/apr-25', 'en')
  const apr250020 = apr25.content.nodes.find((n: ChapterContent['nodes'][number]) => n.id === 'apr25_0020')!
  assert.equal(apr250020.notes.length, 1)
  assert.ok(apr250020.notes[0].id.endsWith(':aside:0'))
  assert.deepEqual(groupTags(apr250020), ['source', 'menu', ui.ui_chapter_branches])

  assert.equal(nagisa2010.notes.length, 1)
  assert.ok(nagisa2010.notes[0].id.endsWith(':guideNote'))
  assert.deepEqual(groupTags(nagisa2010), ['commentNote', 'caution'])
  assert.ok(nagisa2010.groups[0].note)

  assert.ok(!as0550.groups.some((g: ChapterContent['nodes'][number]['groups'][number]) => g.kind === 'commentNote'))

  // Live savePoints layering updates ChapterReading without mutating or invalidating cached static chapter.
  const cachedBefore = getCachedChapter('nagisa', 'en')
  const clearedAll = new Set(
    domain.plannerTargets.flatMap((t: Parameters<typeof domain.completionKeys>[0]) => domain.completionKeys(t)),
  )
  const clearedSavePoints = domain.savePointsForGuide(clearedAll, nodeIndex, 'en')
  const htmlOff = renderSurface(ChapterReading, {
    chapter: nagisa.content,
    lang: 'en',
    sectionId: 'nagisa',
    open: true,
  })
  const htmlWithRef = renderSurface(ChapterReading, {
    chapter: nagisa.content,
    savePoints: emptySavePoints,
    lang: 'en',
    sectionId: 'nagisa',
    open: true,
  })
  const htmlWithCleared = renderSurface(ChapterReading, {
    chapter: nagisa.content,
    savePoints: clearedSavePoints,
    lang: 'en',
    sectionId: 'nagisa',
    open: true,
  })
  assert.ok(!htmlOff.includes('data-group="savePoint"'))
  assert.ok(htmlWithRef.includes('data-group="savePoint"'))
  assert.ok(!htmlWithCleared.includes('data-group="savePoint"'))
  assert.equal(getCachedChapter('nagisa', 'en'), cachedBefore)
})

test('NodeDetailHeader planner badges, ending safeTag card slots, and path-scoped optionGroups guardrail', async () => {
  const server = sharedServer
  const ui = JSON.parse(fs.readFileSync('packages/web/messages/en.json', 'utf8')) as Record<string, string>
  const [{ NodeDetailPanel }, { FlowchartNodeCard }, { loadUi }] = await Promise.all([
    server.ssrLoadModule('/src/node-detail-panel.tsx'),
    server.ssrLoadModule('/src/flowchart-node-card.tsx'),
    server.ssrLoadModule('/src/i18n.ts'),
  ])
  await loadUi('en')

  // 1. NodeDetailHeader renders inline planner status badges matching FlowchartNodeCard
  const apr16 = guide.sections.get('public/apr-16')!
  const apr16Localized = localizeSection(apr16, readLocale('en', 'sections/public/apr-16.json').values, {
    choices: liveChoiceNodes(menuTable),
    liveMenuIds: [...liveChoices],
  })
  const sampleNode = apr16Localized.nodes.find((node) => node.id === 'apr16_0430')!
  const apr16Attribution = buildOptionAttribution(apr16Localized, eventMarks)
  const baseDrawerProps = {
    data: apr16Localized,
    node: sampleNode,
    attribution: apr16Attribution,
    lang: 'en' as const,
    chapterHeading: apr16Localized.title,
    jumpToNode: () => {},
    navigateNode: () => {},
  }
  const noneHeader = renderSurface(NodeDetailPanel, baseDrawerProps).split('</header>')[0]
  for (const label of [ui.ui_plan_key_choice, ui.ui_plan_path, ui.ui_plan_trap]) {
    assert.ok(!noneHeader.includes(label), `drawer without planner should omit ${label}`)
  }
  for (const [planner, label] of [
    ['critical', ui.ui_plan_key_choice],
    ['path', ui.ui_plan_path],
    ['trap', ui.ui_plan_trap],
  ] as const) {
    const header = renderSurface(NodeDetailPanel, { ...baseDrawerProps, planner }).split('</header>')[0]
    assert.ok(header.includes(label), `drawer with planner=${planner} should include ${label}`)
    assert.ok(!header.includes('-top-2.5'), `drawer planner=${planner} badge must be inline, not corner-placed`)
  }

  // 2. Ending cardSlots include safeTag, measureCardHeight accounts for it, and FlowchartNodeCard renders it on dark surface
  const afterStory = guide.sections.get('after-story')!
  const afterLocalized = localizeSection(afterStory, readLocale('en', 'sections/after-story.json').values, {
    choices: liveChoiceNodes(menuTable),
    liveMenuIds: [...liveChoices],
  })
  const afterAttribution = buildOptionAttribution(afterLocalized, eventMarks)
  const endingNode = afterLocalized.nodes.find((node) => node.id === 'after_story_1860')!
  const safeTag = endingNode.endingMeta!.safeTag
  const slots = cardSlots(afterLocalized, endingNode, afterAttribution)
  assert.ok(slots.badges.some((badge) => badge.kind === 'safeTag' && badge.label === safeTag))
  const withoutSafeTag = { ...slots, badges: slots.badges.filter((badge) => badge.kind !== 'safeTag') }
  assert.ok(measureCardHeight(slots) > measureCardHeight(withoutSafeTag))

  const endingCardHtml = renderSurface(FlowchartNodeCard, {
    slots,
    kind: 'quit',
    lang: 'en',
    positiveEnding: true,
    planner: 'path',
    onPrimary: () => {},
  })
  assert.ok(endingCardHtml.includes(safeTag), 'FlowchartNodeCard should render ending safeTag')
  assert.ok(endingCardHtml.includes('text-[#fff8e8]'), 'ending card safeTag should use dark-surface badge styling')
  assert.ok(endingCardHtml.includes('-top-2.5'), 'FlowchartNodeCard PathBadge should preserve corner placement')

  // 3. Guardrail: path-scoped optionGroups menus keep empty header eventMarks
  const pathScopedMenus = [
    ['after-story', 'after_story_0670'],
    ['nagisa', 'nagisa_0300'],
    ['nagisa', 'nagisa_0450'],
    ['nagisa', 'nagisa_0830'],
    ['public/apr-15', 'apr15_0110'],
    ['public/apr-15', 'apr15_0170'],
    ['public/apr-17', 'apr17_0360'],
    ['public/apr-17', 'apr17_0450'],
    ['public/apr-20', 'apr20_0120'],
  ] as const
  for (const [sectionId, nodeId] of pathScopedMenus) {
    const neutral = guide.sections.get(sectionId)!
    const localized = localizeSection(neutral, readLocale('en', `sections/${sectionId}.json`).values, {
      choices: liveChoiceNodes(menuTable),
      liveMenuIds: [...liveChoices],
    })
    const node = localized.nodes.find((item) => item.id === nodeId)!
    const attribution = buildOptionAttribution(localized, eventMarks)
    const facts = nodeFacts(localized, node, 'en', { attribution, skipExplanation: () => undefined })
    assert.ok(facts.paths.length > 0, `${nodeId} should have path-scoped optionGroups`)
    assert.deepEqual(facts.eventMarks, [], `${nodeId} must omit menu-header eventMarks`)
  }
})

test('Fuko prank menus derive retry outcomes without duplicating them in choice hints across locales', () => {
  const fuukoNeutral = guide.sections.get('fuuko')!
  const apr18Neutral = guide.sections.get('public/apr-18')!
  const gunfightNeutral = guide.sections.get('gunfight')!

  for (const key of searchLocales) {
    const lang = languageFromPrefix(key)!
    const context = commentContext(key)
    const steamMenus = localizeMenus(
      menuTable,
      readLocale(key, 'menus.json').values,
      context.nodeIndex,
      guide.exits,
      context.core,
      key,
    )
    const fuuko = localizeSection(fuukoNeutral, readLocale(key, 'sections/fuuko.json').values, {
      ...context,
      choices: liveChoiceNodes(menuTable),
      liveMenuIds: [...liveChoices],
    })
    const fuukoAttribution = buildOptionAttribution(fuuko, eventMarks)
    const factsFor = (section: Section, attribution: ReturnType<typeof buildOptionAttribution>, id: string) =>
      nodeFacts(
        section,
        section.nodes.find((item) => item.id === id)!,
        lang,
        {
          attribution,
          steamMenus,
          skipExplanation: () => undefined,
        },
      )

    for (const [menuId, unconditionalIds, conditionalIds] of [
      ['fuuko_0190', ['fuuko_0410', 'fuuko_0420'], ['fuuko_0200', 'fuuko_0210']],
      ['fuuko_0490', ['fuuko_0510', 'fuuko_0520'], ['fuuko_0500', 'fuuko_0530']],
    ] as const) {
      const facts = factsFor(fuuko, fuukoAttribution, menuId)
      assert.equal(facts.hint, undefined, `${key} ${menuId} should omit redundant choice hint`)
      const choices = new Map(facts.menus.flatMap((menu) => menu.choices.map((c) => [c.nodeId, c])))
      for (const optionId of unconditionalIds) {
        const outcome = choices.get(optionId)?.outcome
        assert.equal(outcome?.kind, 'retry', `${key} ${menuId} -> ${optionId} should derive unconditional retry`)
        assert.ok(outcome?.text.trim(), `${key} ${menuId} -> ${optionId} should carry retry outcome text`)
      }
      for (const optionId of conditionalIds) {
        const outcome = choices.get(optionId)?.outcome
        assert.equal(
          outcome?.kind,
          'conditional-retry',
          `${key} ${menuId} -> ${optionId} should derive conditional retry`,
        )
      }
    }

    const facts0660 = factsFor(fuuko, fuukoAttribution, 'fuuko_0660')
    const choices0660 = new Map(facts0660.menus.flatMap((menu) => menu.choices.map((c) => [c.nodeId, c])))
    assert.equal(choices0660.get('fuuko_0700')?.outcome?.kind, 'retry', `${key} fuuko_0700 should derive retry`)
    assert.ok(choices0660.get('fuuko_0700')?.outcome?.text.trim(), `${key} fuuko_0700 should carry retry text`)
    assert.equal(choices0660.get('fuuko_0680')?.outcome?.kind, 'conditional-retry')
    assert.equal(choices0660.get('fuuko_0710')?.outcome?.kind, 'conditional-retry')
    assert.ok(facts0660.hint, `${key} fuuko_0660 should retain non-derivable April 29 rules`)
    const hintText = selectSegmentText(facts0660.hint.segments)
    assert.doesNotMatch(hintText, /\{\d+\}/, `${key} fuuko_0660 hint must resolve all placeholders`)
    assert.equal(hintText.split('\n').length, 3, `${key} fuuko_0660 hint should keep heading and bullets 2 and 3`)
    const refNodeIds = facts0660.hint.segments
      .filter((segment) => segment.kind === 'ref' && segment.ref.kind === 'node')
      .map((segment) => (segment.kind === 'ref' && segment.ref.kind === 'node' ? segment.ref.nodeId : ''))
    assert.deepEqual(
      refNodeIds,
      ['fuuko_0720', 'fuuko_0630', 'fuuko_0650', 'fuuko_0670', 'fuuko_0690'],
      `${key} fuuko_0660 hint should link bullets 2 and 3 without referencing fuuko_0700`,
    )

    for (const [neutral, sectionId, nodeId] of [
      [apr18Neutral, 'public/apr-18', 'apr18_0420'],
      [gunfightNeutral, 'gunfight', 'gunfight_0180'],
    ] as const) {
      const localized = localizeSection(neutral, readLocale(key, `sections/${sectionId}.json`).values, {
        ...context,
        choices: liveChoiceNodes(menuTable),
        liveMenuIds: [...liveChoices],
      })
      const facts = factsFor(localized, buildOptionAttribution(localized, eventMarks), nodeId)
      assert.ok(facts.hint && selectSegmentText(facts.hint.segments).trim(), `${key} ${nodeId} must retain hint`)
    }
  }
})

test('choice-option replay outcomes render in Direct outcome card before downstream, siblings, and parent notes', async () => {
  const server = await presentationServer()
  onTestFinished(() => server.close())
  const ui = JSON.parse(fs.readFileSync('packages/web/messages/en.json', 'utf8')) as Record<string, string>
  const [{ NodeDetailPanel }, { loadUi }] = await Promise.all([
    server.ssrLoadModule('/src/node-detail-panel.tsx'),
    server.ssrLoadModule('/src/i18n.ts'),
  ])
  await loadUi('en')

  const context = commentContext('en')
  const localizedMenus = localizeMenus(
    menuTable,
    readLocale('en', 'menus.json').values,
    context.nodeIndex,
    guide.exits,
    context.core,
    'en',
  )
  const nodeIndex = new Map(Object.entries(context.nodeIndex))
  const renderNode = (
    sectionId: string,
    nodeId: string,
    extra: { steamMenusLoading?: boolean; planFromHere?: () => void } = {},
  ) => {
    const neutral = guide.sections.get(sectionId)!
    const localized = localizeSection(neutral, readLocale('en', `sections/${sectionId}.json`).values, {
      choices: liveChoiceNodes(menuTable),
      liveMenuIds: [...liveChoices],
    })
    const node = localized.nodes.find((item) => item.id === nodeId)!
    const attribution = buildOptionAttribution(localized, eventMarks)
    return renderSurface(NodeDetailPanel, {
      data: localized,
      node,
      attribution,
      steamMenus: extra.steamMenusLoading ? undefined : localizedMenus,
      steamMenusLoading: extra.steamMenusLoading,
      nodeIndex,
      lang: 'en',
      chapterHeading: localized.title,
      jumpToNode: () => {},
      navigateNode: () => {},
      planFromHere: extra.planFromHere,
    })
  }

  // 1. fuuko_0700 (unconditional parentRetry, no continuations): Direct outcome card, no empty footer without planFromHere
  const fuuko = renderNode('fuuko', 'fuuko_0700')
  assert.ok(fuuko.includes(ui.ui_option_direct_outcome))
  assert.ok(
    fuuko.indexOf('data-source-context=') < fuuko.indexOf('data-option-direct-outcome=') &&
      fuuko.indexOf('data-option-direct-outcome=') < fuuko.indexOf('data-sibling-options=') &&
      fuuko.indexOf('data-sibling-options=') < fuuko.indexOf('data-parent-menu-notes='),
  )
  assert.ok(fuuko.indexOf('data-retry-target="fuuko_0660"') < fuuko.indexOf('data-sibling-options='))
  assert.ok(!fuuko.includes('role="none"'), 'fuuko_0700 without planFromHere should omit footer separator')
  const fuukoWithPlan = renderNode('fuuko', 'fuuko_0700', { planFromHere: () => {} })
  assert.ok(fuukoWithPlan.includes('data-start-plan=') && fuukoWithPlan.includes('role="none"'))

  // 2. nagisa_0320 (conditional parentRetry + optionPaths + continuation): Direct outcome before downstream, continuation in footer
  const nagisa = renderNode('nagisa', 'nagisa_0320')
  assert.ok(
    nagisa.indexOf('data-source-context=') < nagisa.indexOf('data-option-direct-outcome=') &&
      nagisa.indexOf('data-option-direct-outcome=') < nagisa.indexOf('data-option-downstream=') &&
      nagisa.indexOf('data-option-downstream=') < nagisa.indexOf('data-sibling-options=') &&
      nagisa.indexOf('data-sibling-options=') < nagisa.indexOf('data-parent-menu-notes=') &&
      nagisa.indexOf('data-parent-menu-notes=') < nagisa.indexOf('data-target="nagisa_0340"'),
  )
  assert.ok(nagisa.indexOf('data-retry-target="nagisa_0300"') < nagisa.indexOf('data-option-downstream='))

  // 3. gunfight_0200 (returnsToReducedMenu + continuation): reduced return in Direct outcome card, continuation in footer
  const gunfight = renderNode('gunfight', 'gunfight_0200')
  assert.ok(
    gunfight.indexOf('data-source-context=') < gunfight.indexOf('data-option-direct-outcome=') &&
      gunfight.indexOf('data-option-direct-outcome=') < gunfight.indexOf('data-sibling-options=') &&
      gunfight.indexOf('data-sibling-options=') < gunfight.indexOf('data-parent-menu-notes=') &&
      gunfight.indexOf('data-parent-menu-notes=') < gunfight.indexOf('data-target="gunfight_0220"'),
  )
  const gunfightDirectIdx = gunfight.indexOf('data-option-direct-outcome=')
  const gunfightReturnIdx = gunfight.indexOf('data-target="gunfight_0180"', gunfightDirectIdx)
  assert.ok(gunfightReturnIdx > gunfightDirectIdx && gunfightReturnIdx < gunfight.indexOf('data-sibling-options='))

  // 4. apr23_1040 (bare retry jump + aside note + continuation): Direct outcome after aside note, continuation in footer
  const apr23 = renderNode('public/apr-23', 'apr23_1040')
  assert.ok(
    apr23.indexOf('data-source-context=') < apr23.indexOf('detail-aside') &&
      apr23.indexOf('detail-aside') < apr23.indexOf('data-option-direct-outcome=') &&
      apr23.indexOf('data-option-direct-outcome=') < apr23.indexOf('data-sibling-options=') &&
      apr23.indexOf('data-sibling-options=') < apr23.indexOf('data-parent-menu-notes=') &&
      apr23.indexOf('data-parent-menu-notes=') < apr23.indexOf('data-target="apr23_1061"'),
  )
  assert.ok(apr23.indexOf('data-retry-target="apr23_1030"') < apr23.indexOf('data-sibling-options='))

  // 5. sunohara_0590 (menuReturn choice-option): Direct outcome before siblings, and omitted while steamMenusLoading
  const sunohara = renderNode('sunohara', 'sunohara_0590')
  assert.ok(
    sunohara.indexOf('data-source-context=') < sunohara.indexOf('data-option-direct-outcome=') &&
      sunohara.indexOf('data-option-direct-outcome=') < sunohara.indexOf('data-sibling-options='),
  )
  const sunoharaLoading = renderNode('sunohara', 'sunohara_0590', { steamMenusLoading: true })
  assert.ok(
    !sunoharaLoading.includes('data-option-direct-outcome='),
    'sunohara_0590 must not render an empty Direct outcome card while waiting for return labels',
  )
  assert.ok(
    !sunoharaLoading.includes('role="none"'),
    'sunohara_0590 must not render an orphan footer separator while waiting for return labels',
  )

  // 6. Counterexample: event menuReturn node keeps its replay button in the shell footer
  const eventReturn = renderNode('sunohara', 'sunohara_0160')
  assert.ok(!eventReturn.includes('data-option-direct-outcome='))
  const eventSepIdx = eventReturn.indexOf('role="none"')
  assert.ok(eventSepIdx >= 0 && eventReturn.indexOf(' replay ', eventSepIdx) > eventSepIdx)
})

test('localizeMenus renders alternate-prompt outcomes and node availability outcomes and targets', () => {
  for (const lang of searchLocales) {
    const period = lang === 'en' ? '.' : '。'
    const nodeIndex = buildNodeIndex(lang)
    const { values: menuValues } = readLocale(lang, 'menus.json')
    const { values: coreValues } = readLocale(lang, 'core.json')
    const localized = localizeMenus(
      menuTable,
      menuValues,
      new Map(Object.entries(nodeIndex)),
      guide.exits,
      coreValues,
      lang,
    )

    // Alternate-prompt outcomes
    const altSingle = localized.menus.find((m) => m.scriptMenuId === '1427:365')!
    assert.ok(altSingle.note?.includes(' → ' + menuValues['menu.1427:365.alt.outcome']), lang)

    const altPair = localized.menus.find((m) => m.scriptMenuId === '6428:769')!
    assert.ok(altPair.note?.includes(' → ' + menuValues['menu.6428:769.alt.misae.outcome']), lang)
    assert.ok(altPair.note?.includes(' → ' + menuValues['menu.6428:769.alt.skipMisae.outcome']), lang)

    // Node availability outcomes (including Forbidden Route necessary-condition clarification)
    const apr23_0500 = localized.nodes['apr23_0500']
    assert.ok(apr23_0500.scriptNote?.endsWith(' → ' + menuValues['node.apr23_0500.availabilityOutcome'] + period), lang)
    assert.ok(!apr23_0500.scriptNote?.endsWith(' → ' + nodeIndex['apr23_0510'].text + period), lang)

    const apr23_0570 = localized.nodes['apr23_0570']
    assert.ok(apr23_0570.scriptNote?.endsWith(' → ' + menuValues['node.apr23_0570.availabilityOutcome'] + period), lang)

    // Node availability target link
    const apr20_0120 = localized.nodes['apr20_0120']
    assert.ok(apr20_0120.scriptNote?.endsWith(' → ' + nodeIndex['apr20_0210'].text + period), lang)
    assert.ok(
      apr20_0120.scriptNoteSegments?.some(
        (seg) => seg.kind === 'ref' && seg.ref.kind === 'node' && seg.ref.nodeId === 'apr20_0210',
      ),
      lang,
    )
  }
})
