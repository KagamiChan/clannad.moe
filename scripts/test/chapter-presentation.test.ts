import { isDrawnEdge } from '@clannad/core/menu-table'
import assert from 'node:assert/strict'
import { afterAll, beforeAll, test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { cardSlots } from '../../packages/web/src/card-slots.ts'
import { renderChapterMarkdown } from '../../packages/web/src/chapter-markdown.ts'
import type { ChapterContent } from '../../packages/web/src/chapter-types.ts'
import { liveChoiceNodes, menusForNode } from '../../packages/web/src/localize-guide.ts'
import { isReplay, visualKind } from '../../packages/web/src/node-schema.ts'
import { displayKinds, nodeFacts, presentChapter, sourceKind } from '../../packages/web/src/presentation.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { buildNodeIndex, eventMarks, guide, liveChoices, menuTable } from './guide-fixture.ts'
import { count, createPresentationFixture, esc, repeatedDate, sliceHtml, sliceMd } from './presentation-fixture.ts'

const choices = liveChoiceNodes(menuTable)
const liveMenus = menuTable.bindings.filter((binding) => binding.role === 'live-choice')
const emphasisNodes = new Set([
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
])

let fixture: Awaited<ReturnType<typeof createPresentationFixture>>

beforeAll(async () => {
  fixture = await createPresentationFixture()
})

afterAll(async () => {
  await fixture.close()
})

test('a standalone single-choice path renders only the linked choice text', async () => {
  await fixture.mods.loadUi('en')
  const { section } = await fixture.mods.loadChapter('nagisa', 'en')
  const comment = section.nodes.find((node) => node.id === 'nagisa_0020')!.comment!
  const html = renderSurface(fixture.mods.CommentBody, { comment, lang: 'en' })
  const link = html.match(/<a [^>]*>(.*?)<\/a>/s)?.[1]
  assert.ok(link)
  assert.match(link, /<svg [^>]*aria-hidden="true"/)
  assert.equal(link.replace(/<[^>]+>/g, ''), comment.optionGroups[0].choices[0].text)
})

test('sourceKind and save import note labels match locale rules', async () => {
  assert.equal(sourceKind({ kind: 'quit' }, false), 'ui_source_ending')
  assert.equal(sourceKind({ kind: 'quit' }, true), 'ui_source_ending')
  assert.equal(sourceKind({ kind: 'choice' }, true), 'ui_condition_source')
  assert.equal(sourceKind({ kind: 'event' }, true), 'ui_condition_source')
  assert.equal(sourceKind({ kind: 'event' }, false), 'ui_source_event')
  assert.equal(sourceKind({ kind: 'choice' }, false), 'ui_source_event')
  assert.equal(sourceKind({ kind: 'condition' }, false), 'ui_source_event')
  for (const key of searchLocales) {
    const { lang, ui } = await fixture.getLocale(key)
    const saveNote = fixture.mods.saveImportNote({ lang })
    assert.equal(saveNote, ui.ui_save_import_merge_note)
    assert.doesNotMatch(saveNote, /global\.sav|save999\.sav/)
    assert.doesNotMatch(ui.ui_save_en, /Japanese|日本語|日文/u)
    assert.match(ui.ui_save_japanese_pc, /PC/u)
  }
})

test('title collisions preserve chapter identities, links, and drawer source targets', async () => {
  const { lang, steamMenus, chapters } = await fixture.getLocale('en')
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

  for (const { sectionId, section, content, full, markdown } of chapters) {
    const copy = structuredClone(section)
    for (const node of copy.nodes) node.text = 'Collision'
    const { reading: order, attribution: events } = presentChapter(copy, eventMarks)
    const changed = fixture.mods.buildChapter(copy, order, events, lang, steamMenus, index)
    assert.deepEqual(identities(changed), identities(content), sectionId)
    assert.deepEqual(links(renderChapterMarkdown(changed, [])), links(markdown))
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
  for (const key of searchLocales) {
    const { lang, ui, nodeIndex, chapters } = await fixture.getLocale(key)
    for (const { sectionId, section, attribution, byId, cards, drawers, content } of chapters) {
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
        const linkIds = second.parts.map((part) => part.target?.nodeId)
        assert.ok(linkIds.includes('nagisa_1100') && !linkIds.includes('nagisa_0980'))
        assert.deepEqual(targets('nagisa_0540', ui.ui_require), ['nagisa_0330', 'nagisa_0360', 'nagisa_0550'])
      }
      if (key === 'en') {
        for (const entry of content.nodes) {
          const node = cards.get(entry.id)!
          const drawer = drawers.get(entry.id)!
          if (node.derivedRules?.length) {
            const order = [...drawer.matchAll(/data-rule="([^"]+)"/g)].map((m) => m[1])
            assert.deepEqual(
              order,
              node.derivedRules.map((_, i) => node.id + ':rule:' + i),
              node.id,
            )
            if (node.kind === 'condition' && drawer.includes('data-condition-check')) {
              const checkBlock = drawer.split('data-condition-check')[1].split('data-condition-factors')[0]
              assert.ok(!checkBlock.includes(ui.ui_light_orbs), node.id + ' must not duplicate orb summary')
            }
          }
          if (node.kind !== 'condition' && node.comment?.summary && drawer.includes('data-note=')) {
            const note = drawer.slice(drawer.indexOf('data-note='))
            const summaryIdx = note.indexOf('<p ')
            const rulesIdx = note.indexOf('<ol ')
            const hintIdx = note.indexOf(ui.ui_choice_hint)
            if (rulesIdx >= 0) assert.ok(summaryIdx >= 0 && summaryIdx < rulesIdx, node.id + ' summary before rules')
            if (hintIdx >= 0) assert.ok(summaryIdx >= 0 && summaryIdx < hintIdx, node.id + ' summary before hint')
          }
          if (entry.id === 'nagisa_2010') {
            assert.deepEqual(drawer.match(/ending-note-box|data-caution/g), ['ending-note-box', 'data-caution'])
          }
          if (entry.id === 'misae_0020') {
            const note = drawer.slice(drawer.indexOf('data-note='))
            assert.deepEqual(note.match(/<\/ol>|data-caution/g), ['</ol>', 'data-caution'])
          }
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
    }
  }
})

test('drawer, reading, and Markdown agree on titles, headers, menus, branches, and notes in every locale', async () => {
  for (const key of searchLocales) {
    const { lang, sep, ui, nodeIndex, steamMenus, chapters } = await fixture.getLocale(key)
    for (const { section, content, attribution, full, output, markdown, byId, cards, drawers } of chapters) {
      assert.doesNotMatch(output, /^\s*(?:[-*]\s+)?[•●▪]\s+/m)
      assert.doesNotMatch(full, /(?:<li[^>]*>|\n)\s*[•●▪]\s+/)
      assert.doesNotMatch(full.replace(/<[^>]+>/g, ''), repeatedDate)
      assert.doesNotMatch(markdown, repeatedDate)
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
        const facts = nodeFacts(section, node, lang, {
          attribution,
          steamMenus,
          nodeIndex,
          skipExplanation: fixture.mods.skipExplanation,
        })
        const card = sliceMd(markdown, id)
        const html = sliceHtml(full, id)
        const drawer = drawers.get(id)!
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
          assert.equal(count(card, ui.ui_historical_menu_title), 1)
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
        assert.equal(qualified, html.match(/<h2[^>]*>(.*?)<\/h2>/s)![1], id)
        assert.equal(markdownTitles.get(id), entry.title, id)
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
        if (id === 'apr15_0320') {
          assert.ok(drawer.includes('data-note-tier="info"') && !drawer.includes('data-caution'), id)
          assert.ok(drawer.includes('/guide/nagisa') && !exported.includes('**' + ui.ui_caution + '**'), id)
          assert.equal(groups.find((g) => g.kind === 'commentNote')?.items.length, 2, id)
          const noteBody = exported.split('### ' + ui.ui_note_label + sep + title + '\n\n')[1]
          const noteLines = [noteBody.split('\n\n')[0], ...noteBody.split('\n\n')[1].trim().split('\n')]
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
        const skipLabel = node.includesSkipped
          ? ui.ui_includes_skipped
          : node.skippedOnly || node.routeBadges.some((b) => b.effect === 'untrigger')
            ? ui.ui_untrigger
            : undefined
        const htmlTitle = html.match(/<h2[^>]*>(.*?)<\/h2>/s)![1]
        const mdTitle = markdownTitles.get(id)!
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
        if (emphasisNodes.has(id)) {
          assert.ok(drawer.includes('data-note-tier="emphasis"') && drawer.includes('data-caution'), id)
        }
      }
    }
  }
})

test('sources, retries, reduced menus, borrowed notes, rules, and ending notes match across surfaces', async () => {
  for (const key of searchLocales) {
    const { lang, ui, nodeIndex, steamMenus, chapters } = await fixture.getLocale(key)
    let optionHints = 0
    for (const { section, content, attribution, full, markdown, cards, drawers } of chapters) {
      for (const entry of content.nodes) {
        const { id, groups } = entry
        const node = cards.get(id)!
        const raw = guide.nodeIndex.get(id)!.node
        const parent = cards.get(section.edges.find((edge) => edge.to === id)?.from ?? '')
        const formula = parent?.conditionFormula
        const ctx = node.skipBadge && formula?.kind === 'any' && formula.contextChoice
        const fallback = ctx && liveMenus.find((m) => m.choiceNodes.includes(ctx))?.parentId
        const skip = fallback ? { sectionId: guide.owners.get(fallback)!, nodeId: fallback } : undefined
        const expected =
          raw.choiceRef ?? raw.conditionRef ?? (parent?.kind === 'condition' ? parent.conditionRef : undefined) ?? skip
        const facts = nodeFacts(section, node, lang, {
          attribution,
          steamMenus,
          nodeIndex,
          skipExplanation: fixture.mods.skipExplanation,
        })
        const rows = groups.flatMap((g) => g.items)
        const source = groups.filter((g) => g.kind === 'source')
        const card = sliceMd(markdown, id)
        const html = sliceHtml(full, id)
        const drawer = drawers.get(id)!
        assert.equal(source.length, Number(!!expected), id)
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
          const chart = renderSurface(fixture.mods.FlowchartNodeCard, {
            slots: cardSlots(section, node, attribution),
            lang,
            kind: visualKind(facts.model, node),
          })
          for (const surface of [chart, drawer]) assert.ok(surface.includes(ui.ui_untrigger), id)
          assert.ok(entry.title.includes(ui.ui_untrigger), id)
          for (const surface of [drawer, html, card]) assert.ok(surface.includes(ui.ui_skip_heading), id)
        }
        for (const jump of raw.jumps) {
          if (jump.kind !== 'retry') continue
          const to = jump.target.nodeId
          const asideLinks = entry.notes.reduce(
            (sum, n) => sum + (n.parts?.filter((p) => p.target?.nodeId === to).length ?? 0),
            0,
          )
          const parentLinks = entry.parentLink?.parts.filter((p) => p.target?.nodeId === to).length ?? 0
          assert.equal(count(html, '#' + to + '"'), 1 + asideLinks + parentLinks, id)
          assert.equal(count(card, '#' + to + ')'), 1 + asideLinks + parentLinks, id)
          assert.equal(count(drawer, 'data-retry-target="' + to + '"'), 1, id)
          for (const edge of section.edges.filter((e) => e.from === id && isDrawnEdge(e))) {
            assert.ok(drawer.includes('data-target="' + edge.to + '"'), id + ' → ' + edge.to)
          }
        }
        if (node.returnsToReducedMenu) {
          const continuations = section.edges.filter((e) => e.from === id).map((e) => e.to)
          const direct = groups.find((g) => g.kind === 'directOutcome')!
          assert.ok(direct, id + ' reduced return should render in directOutcome')
          assert.deepEqual(
            direct.items.map((row) => [row.id, row.parts.at(-1)?.target?.nodeId]),
            [[facts.reduced!.id, parent!.id]],
          )
          const branchGroup = groups.find((g) => g.label === ui.ui_chapter_branches)
          assert.deepEqual(branchGroup?.items.map((row) => row.parts.at(-1)?.target?.nodeId) ?? [], continuations)
          for (const to of [parent!.id, ...continuations]) {
            assert.ok(
              drawer.includes('data-target="' + to + '"') &&
                html.includes('#' + to + '"') &&
                card.includes('#' + to + ')'),
            )
          }
        }
        const hint = Number(Boolean(node.comment?.selectSegments.length))
        if (raw.kind === 'option') optionHints += hint
        assert.equal(count(html, ui.ui_choice_hint), hint, id)
        assert.equal(count(card, '**' + ui.ui_choice_hint + '**'), hint, id)
        const parentNode = parent ? section.nodes.find((item) => item.id === parent.id) : undefined
        const borrowed =
          raw.kind === 'option' &&
          parent &&
          liveChoices.has(parent.id) &&
          Boolean(parentNode?.comment?.selectSegments.length)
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
              const block = drawer
                .split('data-option-downstream=')[1]
                .split(/data-detail-card|data-parent-menu-notes/)[0]
              for (const item of parentNotes.optionPaths) {
                const firstRef = item.group.choices[0]?.ref?.nodeId
                if (firstRef) assert.ok(block.includes('node=' + firstRef), id)
              }
            }
            if (parentNotes.otherMenuPaths.length > 0) {
              const block = drawer.split('data-parent-menu-notes=')[1].split('</details>')[0]
              for (const item of parentNotes.otherMenuPaths) {
                const firstRef = item.group.choices[0]?.ref?.nodeId
                if (firstRef) assert.ok(block.includes('node=' + firstRef), id)
              }
            }
            if (parentNotes.hasCaution) {
              const block = drawer.split('data-parent-menu-notes=')[1].split('</details>')[0]
              assert.ok(block.split('</summary>')[0].includes(ui.ui_caution) && block.includes(ui.ui_caution), id)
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
        const cn = groups.find((g) => g.kind === 'commentNote')
        if (node.comment?.summary) {
          assert.ok(cn && (cn.note || cn.noteParts?.length || cn.items.length > 0), id + ' missing comment.summary')
        }
        assert.equal(groups.filter((g) => g.kind === 'caution').length, Number(!!node.comment?.caution), id)
        assert.deepEqual(
          groups.filter((g) => g.kind === 'select').flatMap((g) => g.items.map((i) => i.id).filter(Boolean)),
          facts.hint ? [facts.hint.id] : [],
        )
        for (const rule of facts.rules ?? []) {
          assert.equal(rows.filter((row) => row.id === rule.id).length, 1)
          if (node.derivedRules) assert.notEqual(rule.kind, 'exclude')
        }
        if (node.derivedRules) {
          assert.ok(!groups.some((g) => g.kind === 'exclude') && !card.includes('**' + ui.ui_exclude + '**'))
          for (const rule of facts.rules!) {
            assert.equal(count(drawer, 'data-rule="' + rule.id + '"'), 1, id)
            for (const seg of rule.segments) {
              if (seg.kind !== 'ref' || seg.ref.kind !== 'node') continue
              const to = seg.ref.nodeId
              assert.ok(
                html.includes('#' + to + '"') && card.includes('#' + to + ')') && drawer.includes('node=' + to),
                id,
              )
            }
          }
        }
        const meta = nodeIndex.get(id)?.endingMeta
        assert.equal(facts.notes.length, Number(!!meta), id)
        for (const note of facts.notes) {
          assert.equal(note.text, meta!.guideNote)
          assert.equal(entry.notes.filter((n) => n.id === note.id).length, 1)
          if (note.segments?.length) {
            assert.ok(!/\{\d+\}/.test(note.text), id)
            for (const seg of note.segments) {
              if (seg.kind !== 'ref' || seg.ref.kind !== 'node') continue
              const to = seg.ref.nodeId
              assert.ok(
                html.includes('#' + to + '"') && card.includes('#' + to + ')') && drawer.includes('node=' + to),
                id,
              )
            }
          } else {
            const escaped = esc(note.text)
            assert.equal(count(drawer, escaped), 1, id)
            assert.equal(count(html, escaped), 1, id)
            assert.equal(count(card.replace(/\\([_*])/g, '$1'), note.text), 1, id)
          }
        }
      }
    }
    // Four search returns, one menu return, one selection note and the prank recap.
    assert.equal(optionHints, 7)
  }
})

test('loadSteamMenus, nodeFacts, and ChoiceOptionDetail group sibling menus and track parentLiveMenuCount', async () => {
  const { lang, nodeIndex, steamMenus, chapters } = await fixture.getLocale('en')
  const bySection = new Map(chapters.map((chapter) => [chapter.sectionId, chapter]))
  const getNode = (sectionId: string, nodeId: string) => {
    const chapter = bySection.get(sectionId)!
    const node = chapter.cards.get(nodeId)!
    const facts = nodeFacts(chapter.section, node, lang, {
      attribution: chapter.attribution,
      steamMenus,
      nodeIndex,
      skipExplanation: fixture.mods.skipExplanation,
    })
    const drawer = chapter.drawers.get(nodeId)!
    const siblingCard =
      drawer.split('data-sibling-options=')[1]?.split('</section>')[0]?.split('<details data-parent-menu-notes')[0] ??
      ''
    return { chapter, node, facts, drawer, siblingCard }
  }

  // 1. Exclusive option apr22_0560 ("Tomoyo"): SSR loadSteamMenus includes all live menus of apr22_0530,
  // and ChoiceOptionDetail displays the 5422:406 variantNote inline above the 3-choice sibling list.
  const tomoyo = getNode('public/apr-22', 'apr22_0560')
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
  assert.equal(count(tomoyo.siblingCard, 'class="menu-alternative '), 1)
  assert.equal(count(tomoyo.siblingCard, 'data-sibling-scopes='), 0)
  assert.ok(tomoyo.siblingCard.indexOf('class="menu-alternative ') < tomoyo.siblingCard.indexOf('<ol '))
  const tomoyoHeading = tomoyo.siblingCard.split('class="menu-alternative ')[1].split('</h4>')[0]
  for (const seg of tomoyo.facts.siblingMenuGroups[0].variantNotes[0].segments ?? []) {
    if (seg.kind === 'ref' && seg.ref.kind === 'node') {
      assert.ok(tomoyoHeading.includes('node=' + seg.ref.nodeId), `apr22_0560 missing ref ${seg.ref.nodeId}`)
    }
  }

  const slicedTomoyoDrawer = renderSurface(fixture.mods.NodeDetailPanel, {
    data: tomoyo.chapter.section,
    node: tomoyo.node,
    attribution: tomoyo.chapter.attribution,
    nodeIndex: new Map(
      Object.entries(fixture.mods.sliceNodeIndex(tomoyo.chapter.section, tomoyo.node, slicedTomoyoMenus, nodeIndex)),
    ),
    lang,
    steamMenus: slicedTomoyoMenus,
    chapterHeading: tomoyo.chapter.section.title,
  })
  assert.equal(slicedTomoyoDrawer, tomoyo.drawer)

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
    const item = getNode(sectionId, nodeId)
    assert.equal(item.facts.parentLiveMenuCount, expectedScopes, nodeId)
    assert.equal(item.facts.siblingMenuGroups.length, 1, nodeId)
    const group = item.facts.siblingMenuGroups[0]
    assert.equal(group.scopePriority, 'secondary', nodeId)
    assert.equal(group.variantNotes.length, expectedScopes, nodeId)
    assert.equal(count(item.siblingCard, '<ol '), 1, nodeId)
    assert.equal(count(item.siblingCard, 'class="menu-alternative '), 0, nodeId)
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
    const item = getNode('public/apr-22', nodeId)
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
    assert.equal(count(item.siblingCard, 'class="menu-alternative '), 2, nodeId)
    assert.equal(count(item.siblingCard, 'data-sibling-scopes='), 0, nodeId)
  }

  // 4. Branch-scoped single-menu counterexamples suppress variantNote.
  for (const [sectionId, parentId] of [
    ['public/apr-22', 'apr22_0370'],
    ['public/apr-22', 'apr22_0600'],
    ['nagisa', 'nagisa_1630'],
  ] as const) {
    const chapter = bySection.get(sectionId)!
    const parentMenus = menusForNode(chapter.cards.get(parentId)!, steamMenus.menus)
    assert.equal(parentMenus.length, 1, parentId)
    for (const choice of parentMenus[0].choices) {
      if (!choice.nodeId) continue
      const item = getNode(sectionId, choice.nodeId)
      assert.equal(item.facts.parentLiveMenuCount, 1, choice.nodeId)
      assert.equal(item.facts.siblingMenuGroups.length, 1, choice.nodeId)
      assert.equal(item.facts.siblingMenuGroups[0].scopePriority, 'none', choice.nodeId)
      assert.equal(count(item.siblingCard, 'class="menu-alternative '), 0, choice.nodeId)
      assert.equal(count(item.siblingCard, 'data-sibling-scopes='), 0, choice.nodeId)
    }
  }

  // 5. Recalled historical menus still collapse to 1 historical menu via menusForNode.
  for (const [sectionId, nodeId] of [
    ['fuuko', 'fuuko_1690'],
    ['fuuko', 'fuuko_1710'],
    ['public/apr-24', 'apr24_0170'],
    ['public/apr-24', 'apr24_0560'],
  ] as const) {
    const chapter = bySection.get(sectionId)!
    const historical = menusForNode(chapter.cards.get(nodeId)!, steamMenus.menus)
    assert.equal(historical.length, 1, nodeId)
    assert.equal(historical[0].role, 'historical-choice', nodeId)
  }
})
