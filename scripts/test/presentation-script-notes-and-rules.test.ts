import assert from 'node:assert/strict'
import { test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { nodeFacts, projectNodeSemantics } from '../../packages/web/src/presentation.ts'
import { readLocale } from './guide-fixture.ts'
import { esc, getSharedPresentationFixture, sliceHtml, sliceMd } from './presentation-fixture.ts'

test('a standalone single-choice path renders only the linked choice text', async () => {
  const fixture = await getSharedPresentationFixture()
  await fixture.getUi('en')
  const { cards } = await fixture.getChapter('en', 'nagisa')
  const comment = cards.get('nagisa_0020')!.comment!
  const html = renderSurface(fixture.mods.CommentBody, { comment, lang: 'en' })
  const link = html.match(/<a [^>]*>(.*?)<\/a>/s)?.[1]
  assert.ok(link)
  assert.match(link, /<svg [^>]*aria-hidden="true"/)
  assert.equal(link.replace(/<[^>]+>/g, ''), comment.optionGroups[0].choices[0].text)
})

test.each(['zh', 'en', 'ja'] as const)('verified menu branches in %s', async (lang) => {
  const fixture = await getSharedPresentationFixture()
  const { steamMenus } = await fixture.getLocaleData(lang)
  const { values: core } = readLocale(lang, 'core.json')
  const { values } = readLocale(lang, 'menus.json')
  const note = (id: string) => steamMenus.menus.find((m) => m.scriptMenuId === id)!.note!
  assert.ok(note('1427:365').endsWith(values['menu.1427:365.alt.prompt']))
  const alternate = values['menu.1427:484.alt.prompt']
  if (lang === 'en') assert.equal(note('1427:484'), core['formula.samePrompt'])
  else assert.ok(note('1427:484').endsWith(alternate))
  const [invite, skip] = note('6428:769').split('\n')
  assert.equal(note('6428:774'), note('6428:769'))
  assert.ok(invite.endsWith(core['formula.inviteMisae']))
  assert.ok(skip.endsWith(core['formula.skipMisae']))
  for (const id of ['apr23_0570', 'sunohara_0180'])
    assert.ok(
      steamMenus.nodes[id].scriptNoteSegments?.some(
        (seg) =>
          seg.kind === 'ref' &&
          seg.ref.kind === 'node' &&
          seg.ref.nodeId === 'sunohara_0240' &&
          seg.text === core['formula.restoreCandidate'],
      ),
    )
})

test('script note ownership and role-based suppression cover affected nodes and counterexamples in chapter output', async () => {
  const fixture = await getSharedPresentationFixture()
  const lang = 'en'
  const { nodeIndex, steamMenus } = await fixture.getLocaleData(lang)
  const { values: core } = readLocale(lang, 'core.json')

  const factsFor = async (sectionId: string, nodeId: string) => {
    const chapter = await fixture.getChapter(lang, sectionId)
    const node = chapter.cards.get(nodeId)!
    return {
      chapter,
      node,
      facts: nodeFacts(chapter.section, node, lang, {
        attribution: chapter.attribution,
        steamMenus,
        nodeIndex,
        skipExplanation: () => undefined,
      }),
    }
  }

  // Suppressed derived scriptNotes
  const apr23_0500 = await factsFor('public/apr-23', 'apr23_0500')
  assert.equal(steamMenus.nodes['apr23_0500'].availabilityRole, 'condition-summary', lang)
  assert.ok(apr23_0500.facts.rules?.length, `apr23_0500 should render derived formula rules (${lang})`)
  assert.equal(apr23_0500.facts.scriptNote, undefined, `apr23_0500 should suppress derived scriptNote (${lang})`)
  const apr23_0500Slice = fixture.mods.sliceNodeIndex(
    apr23_0500.chapter.section,
    apr23_0500.node,
    { menus: [], nodes: { apr23_0500: steamMenus.nodes['apr23_0500'] } },
    nodeIndex,
  )
  // A suppressed note must add no references beyond those of the card itself.
  assert.deepEqual(
    apr23_0500Slice,
    fixture.mods.sliceNodeIndex(apr23_0500.chapter.section, apr23_0500.node, { menus: [], nodes: {} }, nodeIndex),
  )

  const apr20_0120 = await factsFor('public/apr-20', 'apr20_0120')
  assert.ok(apr20_0120.facts.hint, `apr20_0120 should keep comment.select hint (${lang})`)
  assert.equal(apr20_0120.facts.scriptNote, undefined, `apr20_0120 should suppress duplicate derived chain (${lang})`)

  // Preserved counterexample side-effect condition notes across detail, reading, and Markdown
  const restorationOutcome = core['formula.restoreCandidate']
  for (const [sectionId, nodeId] of [
    ['public/apr-23', 'apr23_0570'],
    ['sunohara', 'sunohara_0180'],
  ] as const) {
    const [{ facts }, full, output] = await Promise.all([
      factsFor(sectionId, nodeId),
      fixture.getReadingHtml(lang, sectionId),
      fixture.getMarkdownHttp(lang, sectionId),
    ])
    assert.equal(steamMenus.nodes[nodeId].availabilityRole, 'side-effect', `${nodeId} (${lang})`)
    assert.ok(facts.rules?.length, `${nodeId} should render formula rules (${lang})`)
    assert.ok(facts.scriptNote?.includes(restorationOutcome), `${nodeId} detail must keep restoration note (${lang})`)
    assert.ok(
      sliceHtml(full, nodeId).includes(esc(restorationOutcome)),
      `${nodeId} chapter reading must keep restoration note (${lang})`,
    )
    assert.ok(
      sliceMd(output, nodeId).includes(restorationOutcome),
      `${nodeId} Markdown must keep restoration note (${lang})`,
    )
  }

  assert.equal(steamMenus.nodes['apr23_0240'].availabilityRole, 'downstream-chain', lang)
  for (const key of ['en', 'ja', 'zh'] as const) {
    const { steamMenus: table, nodeIndex: index } = await fixture.getLocaleData(key)
    for (const id of [
      'apr24_0250',
      'apr24_0260',
      'apr23_0570',
      'sunohara_0180',
      'apr23_0240',
      'fuuko_1690',
      'fuuko_1710',
    ]) {
      const sectionId = index.get(id)!.sectionId
      const facts = await fixture.getNodeFacts(key, sectionId, id)
      const visible = !['apr24_0250', 'apr24_0260'].includes(id)
      const detail = table.nodes[id]
      assert.ok(detail.scriptNote, id)
      assert.equal(facts.scriptNote, visible ? detail.scriptNote : undefined, id)
      assert.deepEqual(facts.scriptNoteSegments, visible ? detail.scriptNoteSegments : undefined, id)
      const entry = (await fixture.getChapter(key, sectionId)).byId.get(id)!
      assert.equal(
        entry.groups.some((group) => group.kind === 'scriptNote'),
        visible,
        id,
      )
    }
  }

  for (const optionId of ['fuuko_0090', 'fuuko_0100', 'fuuko_0120'] as const) {
    const { facts } = await factsFor('fuuko', optionId)
    assert.ok(!facts.scriptNote, `${optionId} must not repeat Fuko merge note (${lang})`)
  }
})

test('detail panel aligns orb gating, rule order, and non-condition note order with projectNodeSemantics', async () => {
  const fixture = await getSharedPresentationFixture()
  const { ui, nodeIndex, steamMenus } = await fixture.getLocaleData('en')
  const renderDrawer = async (sectionId: string, nodeId: string) => {
    const [{ section, attribution, cards }, html] = await Promise.all([
      fixture.getChapter('en', sectionId),
      fixture.getDrawerHtml('en', sectionId, nodeId),
    ])
    const node = cards.get(nodeId)!
    const facts = nodeFacts(section, node, 'en', {
      attribution,
      steamMenus,
      nodeIndex,
      skipExplanation: fixture.mods.skipExplanation,
    })
    const projection = projectNodeSemantics(section, node, facts, { qualifiedTitle: node.text })
    return { node, facts, projection, html }
  }

  // 1. Orb threshold conditions omit duplicate orbRequirement line in data-condition-check.
  for (const [id, digits] of [
    ['after_story_0460', '11'],
    ['after_story_1620', '13'],
  ] as const) {
    const { facts, projection, html } = await renderDrawer('after-story', id)
    assert.equal(projection.conditionBasis.showOrbSummary, false, id + ' showOrbSummary')
    const checkBlock = html.split('data-condition-check')[1].split('data-condition-factors')[0]
    assert.ok(!checkBlock.includes(ui.ui_light_orbs), id + ' must not duplicate orb summary in data-condition-check')
    assert.ok(!checkBlock.includes(digits), id + ' must not duplicate orb threshold in data-condition-check')
    const factorsBlock = html.split('data-condition-factors')[1]
    assert.ok(factorsBlock.includes(digits), id + ' must render orb threshold in data-condition-factors')
    assert.deepEqual(
      [...factorsBlock.matchAll(/data-rule="([^"]+)"/g)].map((m) => m[1]),
      facts.rules!.map((r) => r.id),
      id + ' rules order',
    )
    assert.deepEqual(
      facts.rules!.map((r) => r.kind),
      ['require', 'outcome'],
      id + ' rule kinds',
    )
  }

  // 2. Non-condition multi-rule menus keep summary and paths before premise-first rules (no outcome hoisting).
  for (const [sectionId, id, expectedKinds] of [
    ['misae', 'misae_0020', ['case', 'case', 'outcome']],
    ['public/apr-15', 'apr15_0110', ['checklist', 'outcome', 'outcome', 'outcome']],
    ['public/apr-17', 'apr17_0450', ['case', 'checklist', 'outcome', 'outcome']],
    ['nagisa', 'nagisa_0290', ['case', 'case', 'case', 'case', 'case', 'outcome', 'outcome']],
  ] as const) {
    const { node, facts, html } = await renderDrawer(sectionId, id)
    assert.deepEqual(
      facts.rules!.map((r) => r.kind),
      expectedKinds,
      id + ' rule kinds',
    )
    const note = html.slice(html.indexOf('data-note='))
    assert.deepEqual(
      [...note.matchAll(/data-rule="([^"]+)"/g)].map((m) => m[1]),
      facts.rules!.map((r) => r.id),
      id + ' drawer rule order must not hoist outcome',
    )
    const summaryIdx = note.indexOf('<p ')
    const rulesIdx = note.indexOf('<ol ')
    assert.ok(summaryIdx >= 0 && rulesIdx > summaryIdx, id + ' comment.summary must precede ConditionRules')
    if (node.comment?.optionGroups.length) {
      const pathIdx = note.indexOf(ui.ui_choice_path)
      assert.ok(
        pathIdx > summaryIdx && pathIdx < rulesIdx,
        id + ' OptionPathSection must follow summary and precede ConditionRules',
      )
    }
  }

  // 3. Summary precedes ChoiceHint on non-condition nodes.
  {
    const { html } = await renderDrawer('public/apr-14', 'apr14_0020')
    const note = html.slice(html.indexOf('data-note='))
    const summaryIdx = note.indexOf('<p ')
    const hintIdx = note.indexOf(ui.ui_choice_hint)
    assert.ok(summaryIdx >= 0 && hintIdx > summaryIdx, 'apr14_0020 comment.summary must precede ChoiceHint')
  }

  {
    const { facts, html } = await renderDrawer('fuuko', 'fuuko_1600')
    assert.deepEqual(
      facts.rules!.map((r) => r.kind),
      ['case', 'case', 'case', 'outcome'],
      'fuuko_1600 preserves premise-before-outcome order',
    )
    assert.deepEqual(
      [...html.matchAll(/data-rule="([^"]+)"/g)].map((m) => m[1]),
      facts.rules!.map((r) => r.id),
      'fuuko_1600 drawer preserves rule order',
    )
  }
})

test('CommentBody parses bulleted summaries into semantic lists while preserving links and hierarchy', async () => {
  const fixture = await getSharedPresentationFixture()

  // 1. apr15_0320 (en, ja, zh): lead <p> + two-item <ul> in primary styling with clickable Nagisa route ReferenceLink.
  for (const locale of ['en', 'ja', 'zh'] as const) {
    const { lang } = await fixture.getUi(locale)
    const { cards } = await fixture.getChapter(locale, 'public/apr-15')
    const comment = cards.get('apr15_0320')!.comment!
    const html = renderSurface(fixture.mods.CommentBody, { comment, lang })
    const pMatch = html.match(/<p class="([^"]*)">(.*?)<\/p>/s)
    const ulMatch = html.match(/<ul class="([^"]*)">(.*?)<\/ul>/s)
    assert.ok(pMatch, `apr15_0320 (${locale}) should render lead <p>`)
    assert.ok(ulMatch, `apr15_0320 (${locale}) should render bulleted <ul>`)
    assert.ok(!pMatch[1].includes('text-muted-foreground'), `apr15_0320 (${locale}) lead <p> keeps primary styling`)
    assert.ok(!ulMatch[1].includes('text-muted-foreground'), `apr15_0320 (${locale}) <ul> keeps primary styling`)
    assert.ok(
      ulMatch[1].includes('list-disc') && ulMatch[1].includes('pl-5'),
      `apr15_0320 (${locale}) <ul> hanging indent`,
    )
    const items = [...ulMatch[2].matchAll(/<li>(.*?)<\/li>/gs)].map((m) => m[1])
    assert.equal(items.length, 2, `apr15_0320 (${locale}) should have 2 bullet items`)
    assert.ok(!html.includes('• '), `apr15_0320 (${locale}) should strip literal bullet prefixes`)
    assert.match(
      items[0],
      /<a [^>]*href="[^"]*nagisa[^"]*"[^>]*>/,
      `apr15_0320 (${locale}) preserves Nagisa route link`,
    )
    const leadPlain = pMatch[2].replace(/<[^>]+>/g, '')
    const itemsPlain = items.map((item) => item.replace(/<[^>]+>/g, ''))
    const resolvedSummary = (comment.summarySegments ?? [{ kind: 'text', text: comment.summary }])
      .map((segment) => segment.text)
      .join('')
    const expectedLines = resolvedSummary.split('\n').map((line) => line.replace(/^[•●▪][ \t]+/, ''))
    assert.equal(leadPlain, expectedLines[0], `apr15_0320 (${locale}) lead text preserved`)
    assert.deepEqual(itemsPlain, expectedLines.slice(1), `apr15_0320 (${locale}) bullet texts preserved`)
  }

  // 2. apr23_1030 (en, ja, zh): bullet prefix with inline ReferenceLink preserved (including leading • {1} in en/ja).
  for (const locale of ['en', 'ja', 'zh'] as const) {
    const { lang } = await fixture.getUi(locale)
    const { cards } = await fixture.getChapter(locale, 'public/apr-23')
    const comment = cards.get('apr23_1030')!.comment!
    const html = renderSurface(fixture.mods.CommentBody, { comment, lang })
    const pMatch = html.match(/<p class="([^"]*)">(.*?)<\/p>/s)
    const ulMatch = html.match(/<ul class="([^"]*)">(.*?)<\/ul>/s)
    assert.ok(pMatch, `apr23_1030 (${locale}) should render lead <p>`)
    assert.ok(ulMatch, `apr23_1030 (${locale}) should render bulleted <ul>`)
    const items = [...ulMatch[2].matchAll(/<li>(.*?)<\/li>/gs)].map((m) => m[1])
    assert.equal(items.length, 2, `apr23_1030 (${locale}) should have 2 bullet items`)
    assert.match(
      items[0],
      /<a [^>]*href="[^"]*apr18_0610[^"]*"[^>]*>/,
      `apr23_1030 (${locale}) preserves apr18_0610 link`,
    )
    if (locale !== 'zh') {
      assert.match(items[0], /^<a [^>]*>/, `apr23_1030 (${locale}) keeps ReferenceLink right after stripped bullet`)
    }
    assert.ok(!ulMatch[2].includes('• '), `apr23_1030 (${locale}) should strip literal bullet prefixes`)
  }

  // 3. nagisa_0390 (en, zh): lead <p> + two-item <ul> both keep secondary muted styling when rules follow.
  for (const locale of ['en', 'zh'] as const) {
    const { lang } = await fixture.getUi(locale)
    const { cards } = await fixture.getChapter(locale, 'nagisa')
    const facts = await fixture.getNodeFacts(locale, 'nagisa', 'nagisa_0390')
    assert.ok(facts.rules?.length, `nagisa_0390 (${locale}) should have rules`)
    const comment = cards.get('nagisa_0390')!.comment!
    const html = renderSurface(fixture.mods.CommentBody, { comment, rules: facts.rules, lang })
    const pMatch = html.match(/<p class="([^"]*)">(.*?)<\/p>/s)
    const ulMatch = html.match(/<ul class="([^"]*)">(.*?)<\/ul>/s)
    assert.ok(pMatch, `nagisa_0390 (${locale}) should render lead <p>`)
    assert.ok(ulMatch, `nagisa_0390 (${locale}) should render bulleted <ul>`)
    assert.ok(pMatch[1].includes('text-muted-foreground'), `nagisa_0390 (${locale}) lead <p> keeps muted styling`)
    assert.ok(ulMatch[1].includes('text-muted-foreground'), `nagisa_0390 (${locale}) <ul> keeps muted styling`)
    const items = [...ulMatch[2].matchAll(/<li>(.*?)<\/li>/gs)].map((m) => m[1])
    assert.equal(items.length, 2, `nagisa_0390 (${locale}) should have 2 bullet items`)
    assert.match(
      items[0],
      /<a [^>]*href="[^"]*nagisa_0330[^"]*"[^>]*>/,
      `nagisa_0390 (${locale}) first bullet keeps link`,
    )
    assert.match(items[1], /<a [^>]*href="[^"]*nagisa_[^"]*"[^>]*>/, `nagisa_0390 (${locale}) second bullet keeps link`)
    if (locale === 'en') {
      assert.match(items[0], /^<a [^>]*>/, `nagisa_0390 (${locale}) first bullet keeps leading ReferenceLink`)
      assert.match(items[1], /^<a [^>]*>/, `nagisa_0390 (${locale}) second bullet keeps leading ReferenceLink`)
    }
  }

  // 4. Plain non-bullet summary stays a single <p> with no <ul>.
  {
    const { cards } = await fixture.getChapter('en', 'public/apr-15')
    const comment = cards.get('apr15_0290')!.comment!
    const html = renderSurface(fixture.mods.CommentBody, { comment, lang: 'en' })
    assert.match(html, /^<p /, 'apr15_0290 should render a plain <p>')
    assert.ok(!html.includes('<ul'), 'apr15_0290 should not render a <ul>')
  }

  // 5. Bullet-first summary (no lead prose) omits <p> and renders only <ul> with intact inline ref.
  {
    const { cards } = await fixture.getChapter('en', 'public/apr-15')
    const base = cards.get('apr15_0320')!.comment!
    const refSeg = base.summarySegments!.find((s) => s.kind === 'ref')!
    const bulletOnlyComment = {
      ...base,
      summary: `• ${refSeg.text} first item\n• Second item`,
      summarySegments: [
        { kind: 'text' as const, text: '• ' },
        refSeg,
        { kind: 'text' as const, text: ' first item\n• Second item' },
      ],
    }
    const html = renderSurface(fixture.mods.CommentBody, { comment: bulletOnlyComment, lang: 'en' })
    assert.ok(!html.includes('<p '), 'bullet-first summary should omit empty <p>')
    const ulMatch = html.match(/<ul class="([^"]*)">(.*?)<\/ul>/s)
    assert.ok(ulMatch, 'bullet-first summary should render <ul>')
    const items = [...ulMatch[2].matchAll(/<li>(.*?)<\/li>/gs)].map((m) => m[1])
    assert.equal(items.length, 2, 'bullet-first summary should render 2 items')
    assert.match(items[0], /^<a [^>]*>/, 'bullet-first summary preserves leading ReferenceLink')
  }
})
