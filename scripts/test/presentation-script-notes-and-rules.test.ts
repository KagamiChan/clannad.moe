import { languageFromPrefix } from '@clannad/core/language'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { selectSegmentText } from '../../packages/web/src/comment-template.ts'
import { nodeFacts, projectNodeSemantics } from '../../packages/web/src/presentation.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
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

test('script note ownership and role-based suppression cover affected nodes and counterexamples across all locales', async () => {
  const fixture = await getSharedPresentationFixture()
  const apr23ExclusionText = { en: 'April 16', ja: '4月16日', zh: '4月16日' } as const

  for (const lang of searchLocales) {
    const uiLang = languageFromPrefix(lang)!
    const { nodeIndex, steamMenus } = await fixture.getLocaleData(lang)
    const { values: menuValues } = readLocale(lang, 'menus.json')

    const factsFor = async (sectionId: string, nodeId: string) => {
      const chapter = await fixture.getChapter(lang, sectionId)
      const node = chapter.cards.get(nodeId)!
      return {
        chapter,
        node,
        facts: nodeFacts(chapter.section, node, uiLang, {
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
    assert.ok(
      apr23_0500.facts.caution?.text.includes(apr23ExclusionText[lang]),
      `apr23_0500 caution should preserve April 16/17 mutual exclusion (${lang})`,
    )
    const apr23_0500Slice = fixture.mods.sliceNodeIndex(
      apr23_0500.chapter.section,
      apr23_0500.node,
      { menus: [], nodes: { apr23_0500: steamMenus.nodes['apr23_0500'] } },
      nodeIndex,
    )
    const apr23_0500ScriptNoteRefs = (steamMenus.nodes['apr23_0500'].scriptNoteSegments ?? []).flatMap((seg) =>
      seg.kind === 'ref' && seg.ref.kind === 'node' ? [seg.ref.nodeId] : [],
    )
    assert.ok(apr23_0500ScriptNoteRefs.length > 0, `apr23_0500 raw scriptNoteSegments should have refs (${lang})`)
    for (const refId of apr23_0500ScriptNoteRefs) {
      assert.equal(
        apr23_0500Slice[refId],
        undefined,
        `sliceNodeIndex must skip suppressed scriptNoteSegments ref ${refId} on apr23_0500 (${lang})`,
      )
    }

    const apr20_0120 = await factsFor('public/apr-20', 'apr20_0120')
    assert.ok(apr20_0120.facts.hint, `apr20_0120 should keep comment.select hint (${lang})`)
    assert.equal(apr20_0120.facts.scriptNote, undefined, `apr20_0120 should suppress duplicate derived chain (${lang})`)

    // Preserved counterexample side-effect condition notes across detail, reading, and Markdown
    const restorationOutcome = menuValues['node.apr23_0570.availabilityOutcome']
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

    // Preserved non-duplicate derived availability notes
    assert.equal(steamMenus.nodes['apr23_0240'].availabilityRole, 'downstream-chain', lang)
    for (const [sectionId, nodeId] of [
      ['public/apr-23', 'apr23_0240'],
      ['public/apr-24', 'apr24_0250'],
      ['public/apr-24', 'apr24_0260'],
      ['fuuko', 'fuuko_1690'],
      ['fuuko', 'fuuko_1710'],
    ] as const) {
      const { facts } = await factsFor(sectionId, nodeId)
      assert.ok(facts.scriptNote, `${nodeId} must preserve its derived scriptNote (${lang})`)
    }

    // Formula and route guidance own these notes, including the single recap after the merge.
    const kotomi_0650 = await factsFor('kotomi', 'kotomi_0650')
    assert.ok(kotomi_0650.facts.rules?.length, `kotomi_0650 should render formula rules (${lang})`)
    assert.equal(kotomi_0650.facts.scriptNote, undefined, `kotomi_0650 must not carry a manual scriptNote (${lang})`)

    const kotomi_0630 = await factsFor('kotomi', 'kotomi_0630')
    assert.equal(kotomi_0630.facts.scriptNote, undefined)
    const confession = kotomi_0630.facts.rules!.flatMap((row) => row.segments)
    assert.deepEqual(
      confession.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [])),
      ['kotomi_0680'],
    )
    assert.ok(kotomi_0630.facts.hasCommentNoteBody)
    const threshold = selectSegmentText(confession)
    for (const n of [6, 5]) assert.ok(threshold.includes(String(n)), lang)

    const bonuses = (await factsFor('tomoyo', 'tomoyo_0520')).facts.rules!.filter((r) => r.kind === 'checklist')
    assert.equal(bonuses.length, 6)
    const ids = bonuses.map((row) =>
      row.segments.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [])),
    )
    assert.deepEqual(ids[3], ['apr18_0560', 'apr19_0260', 'tomoyo_0720'])
    assert.deepEqual(ids[5], ['tomoyo_0080', 'tomoyo_0800', 'tomoyo_0830'])

    for (const optionId of ['fuuko_0090', 'fuuko_0100', 'fuuko_0120'] as const) {
      const { facts } = await factsFor('fuuko', optionId)
      assert.ok(!facts.scriptNote, `${optionId} must not repeat Fuko merge note (${lang})`)
      assert.deepEqual(steamMenus.nodes[optionId].menuRefs, ['1006:52'], `${optionId} must keep menuRefs (${lang})`)
    }
    const recap = (await factsFor('fuuko', 'fuuko_0150')).facts
    assert.equal(recap.scriptNote, undefined)
    assert.deepEqual(
      recap.hint?.segments.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [])).sort(),
      ['apr24_0660', 'apr24_0670', 'fuuko_0190', 'fuuko_0220'],
      lang,
    )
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

  // 4. Preserved counterexamples: event progressRequirement gates and existing formulaRules premise order.
  for (const [sectionId, id, key] of [
    ['tomoyo', 'tomoyo_0520', '64HIT'],
    ['fuuko', 'fuuko_0850', 'Master'],
  ] as const) {
    const { node, facts } = await renderDrawer(sectionId, id)
    assert.deepEqual(node.progressRequirement, { kind: 'event', key }, id + ' progressRequirement preserved')
    if (key === '64HIT') assert.equal(facts.rules?.filter((r) => r.kind === 'checklist').length, 6)
    else assert.equal(facts.rules, undefined, id + ' has no formulaRules')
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
