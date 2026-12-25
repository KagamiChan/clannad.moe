import { resolveConditionBasis } from '@clannad/core/condition-formula'
import { languageFromPrefix } from '@clannad/core/language'
import { buildOptionAttribution } from '@clannad/core/option-events'
import type { Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import { afterAll, beforeAll, test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { renderChapterMarkdown } from '../../packages/web/src/chapter-markdown.ts'
import type { ChapterContent } from '../../packages/web/src/chapter-types.ts'
import { selectSegmentText } from '../../packages/web/src/comment-template.ts'
import { liveChoiceNodes, localizeMenus, localizeSection } from '../../packages/web/src/localize-guide.ts'
import { nodeFacts, presentChapter, projectNodeSemantics } from '../../packages/web/src/presentation.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { commentContext, eventMarks, guide, liveChoices, menuTable, readLocale } from './guide-fixture.ts'
import { createPresentationFixture, esc, sliceHtml, sliceMd } from './presentation-fixture.ts'

let fixture: Awaited<ReturnType<typeof createPresentationFixture>>

beforeAll(async () => {
  fixture = await createPresentationFixture()
})

afterAll(async () => {
  await fixture.close()
})

test('route hints only bind the committing answer when a sibling can enter another route automatically', async () => {
  const { chapters } = await fixture.getLocale('en', false)
  const { cards } = chapters.find((chapter) => chapter.sectionId === 'public/apr-24')!
  for (const [menu, option] of [
    ['apr24_0380', 'apr24_0390'],
    ['apr24_0450', 'apr24_0470'],
    ['apr24_0820', 'apr24_0830'],
  ]) {
    const refs = cards
      .get(menu)!
      .comment!.selectSegments!.flatMap((segment) =>
        segment.kind === 'ref' && segment.ref.kind === 'node' ? [segment.ref.nodeId] : [],
      )
    assert.deepEqual(refs, [option])
  }
})

test('School Life guidance keeps the dated paths, scoped visits and route alternatives in all locales', () => {
  const expected = [
    [
      'apr15_0110',
      ['4/15', undefined, undefined, undefined],
      [
        'apr15_0120',
        'apr15_0160',
        'apr15_0270',
        'kotomi',
        'tomoyo_0950',
        'nagisa',
        'fuuko',
        'tomoyo_0520',
        'yukine_0050',
        'yukine_0140',
        'yukine_0160',
        'yukine_0190',
        'yukine_0200',
      ],
    ],
    [
      'apr17_0450',
      ['4/16', '4/17', '4/18', undefined],
      [
        'apr16_0410',
        'apr16_0420',
        'apr16_0430',
        'apr17_0460',
        'apr17_0490',
        'apr17_0530',
        'apr18_0310',
        'apr18_0350',
        'fuuko',
        'yukine_0050',
        'yukine_0250',
        'yukine_0440',
      ],
    ],
    [
      'apr18_0290',
      [undefined, undefined],
      ['apr18_0300', 'kotomi', 'fuuko', 'apr18_0310', 'apr18_0350', 'apr18_0320', 'apr16_0420', 'apr17_0440'],
    ],
    [
      'apr20_0270',
      ['4/20', '4/21', undefined],
      ['apr20_0290', 'tomoyo', 'yukine', 'public', 'misae', 'apr21_0590', 'apr21_0640'],
    ],
  ] as const
  for (const key of searchLocales) {
    const context = commentContext(key)
    for (const [id, dates, refs] of expected) {
      const sectionId = guide.owners.get(id)!
      const section = localizeSection(
        guide.sections.get(sectionId)!,
        readLocale(key, 'sections/' + sectionId + '.json').values,
        {
          ...context,
          choices: liveChoiceNodes(menuTable),
          liveMenuIds: [...liveChoices],
        },
      )
      const rows = section.nodes.find((n) => n.id === id)!.derivedRules!
      assert.deepEqual(
        rows.map((row) => row.date),
        dates,
        id,
      )
      const links = rows.flatMap((row) => row.segments.filter((s) => s.kind === 'ref'))
      assert.deepEqual(
        new Set(links.map(({ ref }) => (ref.kind === 'node' ? ref.nodeId : ref.routeId))),
        new Set(refs),
        id,
      )
      for (const { ref, text } of links)
        assert.equal(
          text,
          ref.kind === 'node' ? context.nodeIndex.get(ref.nodeId)!.text : context.routeText(ref.routeId),
          id,
        )
      if (id === 'apr18_0290') {
        const text = selectSegmentText(rows[1].segments)
        for (const d of [16, 17]) assert.ok(text.includes(context.core['section.public/apr-' + d + '.title']), id)
      }
    }
  }
})

test('unified semantic projection preserves corpus parity across reading and Markdown', async () => {
  const { ui, nodeIndex, steamMenus, chapters } = await fixture.getLocale('en', false)
  const counterFlags = new Set(guide.saves.clears.filter((c) => c.kind === 'counter').map((c) => c.flag))
  const domain = await fixture.mods.loadPlannerDomain()
  const emptySavePoints = domain.savePointsForGuide(new Set(), nodeIndex, 'en')
  let endingCount = 0,
    savePointCount = 0,
    basisOnlyCount = 0,
    ruledConditionCount = 0
  let conditionBranchParentCount = 0,
    choiceOptionParentCount = 0,
    contextualEventParentCount = 0
  let multiStepMenuCount = 0,
    multiStepGroupCount = 0

  for (const { sectionId, section, content, full: html, output: markdown, cards: rawNodes } of chapters) {
    const htmlWithSavePoints = renderSurface(fixture.mods.ChapterReading, {
      chapter: content,
      savePoints: emptySavePoints,
      lang: 'en',
      sectionId,
      open: true,
    })
    const { reading: order, attribution: events } = presentChapter(section, eventMarks)
    const contentWithSavePoints = fixture.mods.buildChapter(
      section,
      order,
      events,
      'en',
      steamMenus,
      nodeIndex,
      emptySavePoints,
    )
    const markdownWithSavePoints = renderChapterMarkdown(contentWithSavePoints, [])

    // Every chapter reading node renders CardKindPill instead of Badge variant="sky".
    assert.ok(!html.includes('data-badge-variant="sky"'), sectionId)
    assert.ok(!html.includes('data-plan-answer='), sectionId + ' should not expose private plans in ChapterReading')
    assert.ok(
      !markdown.includes('**' + ui.ui_plan_free_choice + '**'),
      sectionId + ' should not expose private plans in Markdown',
    )
    assert.ok(!html.includes('data-group="savePoint"'), sectionId + ' default ChapterReading must omit save points')
    assert.ok(
      !markdown.includes('**' + ui.ui_save_heading + '**'),
      sectionId + ' static Markdown must omit save points',
    )

    for (const entry of content.nodes) {
      const node = rawNodes.get(entry.id)!
      const nodeHtml = sliceHtml(html, entry.id)
      const nodeHtmlWithSave = sliceHtml(htmlWithSavePoints, entry.id)
      const nodeMd = sliceMd(markdown, entry.id)
      const nodeMdWithSave = sliceMd(markdownWithSavePoints, entry.id)
      const entryWithSave = contentWithSavePoints.nodes.find((n) => n.id === entry.id)!
      assert.ok(nodeHtml.includes(`data-card-kind="${entry.cardKind}"`), entry.id)
      assert.ok(nodeHtml.includes(`data-semantic-kind="${entry.semanticKind}"`), entry.id)
      assert.ok(!entry.groups.some((group) => group.kind === 'savePoint'), entry.id + ' static content omits savePoint')

      if (entry.semanticKind === 'ending') {
        endingCount++
        const safeTag = node.endingMeta?.safeTag
        assert.ok(safeTag, entry.id + ' missing safeTag')
        assert.equal(nodeHtml.split(esc(safeTag)).length - 1, 1, entry.id + ' safeTag once in reading')
        const headerBlock = nodeMd.split('\n\n')[1]
        const titleHasTag = entry.title.includes(safeTag)
        assert.equal(Boolean(entry.safeTag), !titleHasTag, entry.id)
        assert.equal(headerBlock.includes(safeTag), !titleHasTag, entry.id)
      }
      if (entryWithSave.groups.some((group) => group.kind === 'savePoint')) {
        savePointCount++
        assert.ok(nodeHtmlWithSave.includes('data-group="savePoint"'), entry.id)
        assert.ok(nodeMdWithSave.includes('**' + ui.ui_save_heading + '**'), entry.id)
      }
      if (entry.semanticKind === 'condition') {
        const hasRules = Boolean(node.derivedRules?.length)
        const hasHint = Boolean(node.comment?.selectSegments.length)
        const hasCaution = Boolean(node.comment?.caution)
        const hasProg = Boolean(node.progressRequirement)
        const branchIdx = entry.groups.findIndex(
          (g) => g.label === ui.ui_chapter_branches || g.itemsLabel === ui.ui_chapter_branches,
        )
        const basis = resolveConditionBasis(node, counterFlags)
        if (basis && basis !== 'retired' && !hasRules && !hasHint && !hasProg) {
          basisOnlyCount++
          const basisIdx = entry.groups.findIndex((g) => g.kind === 'basis')
          assert.ok(basisIdx >= 0, entry.id + ' missing conditionBasis group')
          if (branchIdx >= 0) assert.ok(basisIdx < branchIdx, entry.id + ' basis must precede branches')
        }
        if ((hasRules || hasHint || hasCaution) && branchIdx >= 0) {
          ruledConditionCount++
          for (const kind of ['require', 'exclude', 'case', 'checklist', 'outcome', 'select', 'caution'] as const) {
            const idx = entry.groups.findIndex((g) => g.kind === kind)
            if (idx >= 0) assert.ok(idx < branchIdx, `${entry.id} ${kind} must precede branches`)
          }
        }
      }
      if (entry.semanticKind === 'condition-branch') {
        conditionBranchParentCount++
        assert.ok(entry.parentLink && nodeHtml.includes('data-parent-link=""'), entry.id)
      }
      if (entry.semanticKind === 'choice-option') {
        choiceOptionParentCount++
        assert.ok(entry.parentLink && nodeHtml.includes('data-parent-link=""'), entry.id)
        assert.ok(
          !nodeHtml.includes(ui.ui_parent_menu_notes) && !nodeHtml.includes(ui.ui_parent_menu_other_paths),
          entry.id,
        )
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
        for (const pg of pathGroups) {
          assert.ok(
            pg.items[0].groups?.some((c) => c.label === ui.ui_affected_events),
            entry.id,
          )
        }
      }
      const cnIdx = entry.groups.findIndex((g) => g.kind === 'commentNote')
      if (cnIdx >= 0) {
        const cn = entry.groups[cnIdx]
        const hasSummary = Boolean(cn.note || cn.noteParts?.length || cn.items.length > 0)
        const afterGroups = entry.groups.slice(cnIdx + 1)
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
              ['source', 'basis', 'savePoint', 'skip', 'directOutcome'].includes(g.kind ?? '') ||
              [ui.ui_chapter_branches, ui.ui_chapter_jumps, ui.ui_routes].includes(g.label),
          ),
          entry.id + ' must not place gameplay blocks after commentNote',
        )
        assert.ok(nodeHtml.includes('data-group="commentNote"'), entry.id + ' missing commentNote in reading')
        if (cn.label) {
          assert.ok(nodeHtml.includes('>' + cn.label + '</h3>') && nodeMd.includes('### ' + cn.label), entry.id)
        }
      } else {
        assert.ok(!nodeHtml.includes('<h3 ') && !nodeMd.includes('\n### '), entry.id + ' stray heading')
      }
    }
  }
  assert.equal(endingCount, 49)
  assert.equal(savePointCount, 16)
  assert.equal(basisOnlyCount, 13)
  assert.ok(ruledConditionCount >= 44)
  assert.equal(conditionBranchParentCount, 473)
  assert.equal(choiceOptionParentCount, 652)
  assert.equal(contextualEventParentCount, 46)
  assert.equal(multiStepMenuCount, 9)
  assert.equal(multiStepGroupCount, 10)
})

test('real-node semantic projection and commentNote ordering', async () => {
  const { ui, nodeIndex, steamMenus } = await fixture.getLocale('en', false)
  const groupTags = (entry: ChapterContent['nodes'][number]) =>
    entry.groups.map((g) => g.kind ?? (g.ordered ? 'menu' : g.label))
  const entryOf = async (sectionId: string, nodeId: string) =>
    (await fixture.mods.loadChapter(sectionId, 'en')).content.nodes.find((n) => n.id === nodeId)!

  const nagisa2010 = await entryOf('nagisa', 'nagisa_2010')
  assert.equal(nagisa2010.positiveEnding, true)
  assert.equal(nagisa2010.safeTag, 'Festival · Yell')
  assert.equal(nagisa2010.notes.length, 1)
  assert.ok(nagisa2010.notes[0].id.endsWith(':guideNote'))
  assert.ok(nagisa2010.groups[0].noteParts?.some((part) => part.target?.sectionId === 'after-story'))
  assert.deepEqual(groupTags(nagisa2010), ['commentNote', 'caution'])

  const as0541 = await entryOf('after-story', 'after_story_0541')
  assert.equal(as0541.groups[0].kind, 'require')
  const as0550 = await entryOf('after-story', 'after_story_0550')
  assert.ok(
    as0550.groups.findIndex((g) => g.kind === 'caution') <
      as0550.groups.findIndex((g) => g.label === ui.ui_chapter_branches || g.itemsLabel === ui.ui_chapter_branches),
  )
  assert.ok(!as0550.groups.some((g) => g.kind === 'commentNote'))
  assert.equal(
    (await entryOf('after-story', 'after_story_0660')).parentLink?.parts[0].target?.nodeId,
    'after_story_0640',
  )
  const afterStory = await fixture.mods.loadChapter('after-story', 'en')
  const afterStoryMd = renderChapterMarkdown(afterStory.content, [])
  // Orbs-threshold conditions now render directly from conditionFormula without falling back to basis.
  for (const [id, expectedDigits] of [
    ['after_story_0460', '11'],
    ['after_story_1620', '13'],
  ] as const) {
    const entry = afterStory.content.nodes.find((n) => n.id === id)!
    assert.ok(
      entry.groups.some((g) => g.kind === 'require'),
      id + ' should render orbs conditionFormula as a require group',
    )
    assert.equal(
      entry.groups.find((g) => g.kind === 'basis'),
      undefined,
      id + ' should not fall back to basis once orbs formula is displayable',
    )
    const nodeMd = sliceMd(afterStoryMd, id)
    assert.ok(nodeMd.includes(expectedDigits), id + ' markdown must include numeric orb threshold')
    assert.ok(!nodeMd.includes('- ' + ui.ui_detail_counter), id + ' markdown must not emit generic Counter')
  }

  for (const [sectionId, id] of [
    ['tomoyo', 'tomoyo_0520'],
    ['fuuko', 'fuuko_0850'],
  ] as const) {
    const { section, content } = await fixture.mods.loadChapter(sectionId, 'en')
    const rawNode = section.nodes.find((n: Section['nodes'][number]) => n.id === id)!
    const { attribution } = presentChapter(section, eventMarks)
    const facts = nodeFacts(section, rawNode, 'en', {
      attribution,
      steamMenus,
      nodeIndex,
      skipExplanation: () => undefined,
    })
    const projection = projectNodeSemantics(section, rawNode, facts, { qualifiedTitle: rawNode.text })
    assert.equal(projection.conditionBasis.showBasisInChapter, false, id + ' showBasisInChapter')
    assert.equal(projection.conditionBasis.showOrbSummary, false, id + ' showOrbSummary')
    const entry = content.nodes.find((n) => n.id === id)!
    assert.equal(
      entry.groups.some((g) => g.kind === 'basis'),
      false,
      id + ' must not emit Condition basis group',
    )
    const nodeMd = sliceMd(renderChapterMarkdown(content, []), id)
    assert.ok(!nodeMd.includes('**' + ui.ui_detail_basis + '**'), id + ' markdown must not emit Condition basis')
  }

  const apr150110 = await entryOf('public/apr-15', 'apr15_0110')
  assert.ok(
    apr150110.groups
      .find((g) => g.label === ui.ui_choice_path)!
      .items[0].groups?.some((g) => g.label === ui.ui_affected_events),
  )
  assert.deepEqual(groupTags(apr150110), ['menu', 'commentNote', ui.ui_choice_path, 'checklist', 'outcome'])
  assert.equal(apr150110.groups[1].label, ui.ui_note_label + ' · A girl alone in the courtyard')
  assert.ok(apr150110.groups[1].noteParts?.length)

  assert.deepEqual(groupTags(await entryOf('public/apr-18', 'apr18_0260')), ['case', 'outcome', ui.ui_chapter_branches])
  const nagisa0300 = await entryOf('nagisa', 'nagisa_0300')
  assert.deepEqual(groupTags(nagisa0300), ['menu', 'commentNote', ui.ui_choice_path, ui.ui_choice_path])
  assert.equal(nagisa0300.groups[1].label, ui.ui_note_label + ' · Deciding where to look')
  const apr150080 = await entryOf('public/apr-15', 'apr15_0080')
  assert.deepEqual(groupTags(apr150080), ['menu', 'caution'])
  assert.equal(apr150080.groups[1].label, ui.ui_caution)
  const misae0020 = await entryOf('misae', 'misae_0020')
  assert.deepEqual(groupTags(misae0020), ['menu', 'commentNote', 'case', 'outcome', 'caution'])
  assert.equal(misae0020.groups[1].label, ui.ui_note_label + ' · Why you like Misae (1–3)')
  assert.ok(misae0020.groups[1].note)
  const apr150230 = await entryOf('public/apr-15', 'apr15_0230')
  assert.deepEqual(groupTags(apr150230), ['source', 'menu', ui.ui_chapter_branches, 'commentNote'])
  assert.equal(apr150230.groups[3].label, ui.ui_note_label + ' · Conditional branch')
  assert.ok(apr150230.groups[3].noteParts?.length)
  const apr200360 = await entryOf('public/apr-20', 'apr20_0360')
  assert.deepEqual(groupTags(apr200360), [ui.ui_chapter_branches, 'commentNote', 'select'])
  assert.equal(apr200360.groups[1].label, '')
  assert.ok(apr200360.groups[1].note)
  const apr150320Note = (await entryOf('public/apr-15', 'apr15_0320')).groups.find((g) => g.kind === 'commentNote')!
  assert.ok(apr150320Note.noteParts?.length && apr150320Note.items.length === 2)
  assert.ok(apr150320Note.items[0].parts.some((p) => Boolean(p.target)))
  const apr250020 = await entryOf('public/apr-25', 'apr25_0020')
  assert.equal(apr250020.notes.length, 1)
  assert.ok(apr250020.notes[0].id.endsWith(':aside:0'))
  assert.deepEqual(groupTags(apr250020), ['source', 'menu', ui.ui_chapter_branches])
})

test('live savePoints layering does not mutate cached chapter content', async () => {
  const { nodeIndex } = await fixture.getLocale('en', false)
  const domain = await fixture.mods.loadPlannerDomain()
  const nagisa = await fixture.mods.loadChapter('nagisa', 'en')
  const cachedBefore = fixture.mods.getCachedChapter('nagisa', 'en')
  const emptySavePoints = domain.savePointsForGuide(new Set(), nodeIndex, 'en')
  const clearedAll = new Set(domain.plannerTargets.flatMap((t) => domain.completionKeys(t)))
  const clearedSavePoints = domain.savePointsForGuide(clearedAll, nodeIndex, 'en')
  const htmlOff = renderSurface(fixture.mods.ChapterReading, {
    chapter: nagisa.content,
    lang: 'en',
    sectionId: 'nagisa',
    open: true,
  })
  const htmlWithRef = renderSurface(fixture.mods.ChapterReading, {
    chapter: nagisa.content,
    savePoints: emptySavePoints,
    lang: 'en',
    sectionId: 'nagisa',
    open: true,
  })
  const htmlWithCleared = renderSurface(fixture.mods.ChapterReading, {
    chapter: nagisa.content,
    savePoints: clearedSavePoints,
    lang: 'en',
    sectionId: 'nagisa',
    open: true,
  })
  assert.ok(
    !htmlOff.includes('data-group="savePoint"') &&
      htmlWithRef.includes('data-group="savePoint"') &&
      !htmlWithCleared.includes('data-group="savePoint"'),
  )
  assert.equal(fixture.mods.getCachedChapter('nagisa', 'en'), cachedBefore)
})

test('loop hints distinguish skill retries and link the correct continuations across locales', () => {
  const fuukoNeutral = guide.sections.get('fuuko')!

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

    for (const [sectionId, nodeId, links] of [
      ['public/apr-18', 'apr18_0420', ['apr18_0440', 'apr18_0430', 'apr18_0450', 'apr18_0440']],
      ['gunfight', 'gunfight_0180', ['gunfight_0190', 'gunfight_0200', 'gunfight_0210', 'gunfight_0190']],
      ['nagisa', 'nagisa_0530', ['nagisa_0300', 'nagisa_0950', 'nagisa_0120', 'nagisa_0980', 'nagisa_1100']],
      ['sunohara', 'sunohara_0160', ['sunohara_0010', 'sunohara_0020', 'sunohara_0030']],
      ['public/apr-23', 'apr23_1030', []],
      ['kappei', 'kappei_0120', []],
    ] as const) {
      const neutral = guide.sections.get(sectionId)!
      const values = { ...readLocale(key, `sections/${sectionId}.json`).values }
      for (const id of links) values[`node.${id}.text`] = '≡'
      const localized = localizeSection(neutral, values, {
        ...context,
        choices: liveChoiceNodes(menuTable),
        liveMenuIds: [...liveChoices],
      })
      const facts = factsFor(localized, buildOptionAttribution(localized, eventMarks), nodeId)
      assert.ok(facts.hint && selectSegmentText(facts.hint.segments).trim(), `${key} ${nodeId} must retain hint`)
      assert.deepEqual(
        facts.hint.segments.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [])),
        links,
      )
      if (!links.length) assert.equal(selectSegmentText(facts.hint.segments), context.core['loop.master'])
    }
  }
})

test('choice-option replay outcomes render in Direct outcome card before downstream, siblings, and parent notes', async () => {
  const { ui } = await fixture.getLocale('en', false)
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
  const renderNode = (sectionId: string, nodeId: string, extra: { steamMenusLoading?: boolean } = {}) => {
    const neutral = guide.sections.get(sectionId)!
    const localized = localizeSection(neutral, readLocale('en', `sections/${sectionId}.json`).values, {
      ...context,
      choices: liveChoiceNodes(menuTable),
      liveMenuIds: [...liveChoices],
    })
    const node = localized.nodes.find((item) => item.id === nodeId)!
    const attribution = buildOptionAttribution(localized, eventMarks)
    return renderSurface(fixture.mods.NodeDetailPanel, {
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
    })
  }

  // 1. fuuko_0700 (unconditional parentRetry, no continuations): Direct outcome card, no empty footer
  const fuuko = renderNode('fuuko', 'fuuko_0700')
  assert.ok(fuuko.includes(ui.ui_option_direct_outcome))
  assert.ok(
    fuuko.indexOf('data-source-context=') < fuuko.indexOf('data-option-direct-outcome=') &&
      fuuko.indexOf('data-option-direct-outcome=') < fuuko.indexOf('data-sibling-options=') &&
      fuuko.indexOf('data-sibling-options=') < fuuko.indexOf('data-parent-menu-notes='),
  )
  assert.ok(fuuko.indexOf('data-retry-target="fuuko_0660"') < fuuko.indexOf('data-sibling-options='))
  assert.ok(!fuuko.includes('role="none"'), 'fuuko_0700 should omit footer separator')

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
    const context = commentContext(lang)
    const { values: menuValues } = readLocale(lang, 'menus.json')
    const localized = localizeMenus(menuTable, menuValues, context.nodeIndex, guide.exits, context.core, lang)

    // Alternate-prompt outcomes
    const altSingle = localized.menus.find((m) => m.scriptMenuId === '1427:365')!
    assert.ok(altSingle.note?.includes(' → ' + menuValues['menu.1427:365.alt.outcome']), lang)

    const altPair = localized.menus.find((m) => m.scriptMenuId === '6428:769')!
    assert.ok(altPair.note?.includes(' → ' + menuValues['menu.6428:769.alt.misae.outcome']), lang)
    assert.ok(altPair.note?.includes(' → ' + menuValues['menu.6428:769.alt.skipMisae.outcome']), lang)

    // Node availability outcomes (including Forbidden Route necessary-condition clarification)
    const apr23_0500 = localized.nodes['apr23_0500']
    assert.ok(apr23_0500.scriptNote?.endsWith(' → ' + menuValues['node.apr23_0500.availabilityOutcome'] + period), lang)
    assert.ok(!apr23_0500.scriptNote?.endsWith(' → ' + context.nodeIndex.get('apr23_0510')!.text + period), lang)

    const apr23_0570 = localized.nodes['apr23_0570']
    assert.ok(apr23_0570.scriptNote?.endsWith(' → ' + menuValues['node.apr23_0570.availabilityOutcome'] + period), lang)

    // Node availability target link
    const apr20_0120 = localized.nodes['apr20_0120']
    assert.ok(apr20_0120.scriptNote?.endsWith(' → ' + context.nodeIndex.get('apr20_0210')!.text + period), lang)
    assert.ok(
      apr20_0120.scriptNoteSegments?.some(
        (seg) => seg.kind === 'ref' && seg.ref.kind === 'node' && seg.ref.nodeId === 'apr20_0210',
      ),
      lang,
    )
  }
})

test('cascaded condition formulaRef derives shared downstream outcomes instead of target local branches', () => {
  const fuuko = localizeSection(guide.sections.get('fuuko')!, readLocale('en', 'sections/fuuko.json').values, {
    ...commentContext('en'),
    choices: liveChoiceNodes(menuTable),
    liveMenuIds: [...liveChoices],
  })
  const fuuko1600 = fuuko.nodes.find((n) => n.id === 'fuuko_1600')!
  const outcomeRule = fuuko1600.derivedRules?.find((r) => r.kind === 'outcome')
  assert.ok(outcomeRule, 'fuuko_1600 should derive an outcome rule from fuuko_1660')
  const outcomeText = outcomeRule.segments.map((s) => s.text).join('')
  assert.ok(outcomeText.includes('Fuko’s True Ending'), outcomeText)
  assert.ok(outcomeText.includes('Fuko’s Bad Ending'), outcomeText)
  assert.ok(!outcomeText.includes('Call out to it'), outcomeText)
  assert.ok(!outcomeText.includes('Keep watching'), outcomeText)
})

test('script note ownership and role-based suppression cover affected nodes and counterexamples across all locales', async () => {
  const apr23ExclusionText = {
    en: 'April 16',
    ja: '4月16日',
    zh: '4月16日',
  } as const

  for (const lang of searchLocales) {
    const uiLang = languageFromPrefix(lang)!
    const { nodeIndex, steamMenus, chapters } = await fixture.getLocale(lang, false)
    const { values: menuValues } = readLocale(lang, 'menus.json')

    const chapterBySection = new Map(chapters.map((chapter) => [chapter.sectionId, chapter]))
    const factsFor = (sectionId: string, nodeId: string) => {
      const chapter = chapterBySection.get(sectionId)!
      const node = chapter.cards.get(nodeId)!
      const attribution = buildOptionAttribution(chapter.section, eventMarks)
      return {
        chapter,
        node,
        facts: nodeFacts(chapter.section, node, uiLang, {
          attribution,
          steamMenus,
          nodeIndex,
          skipExplanation: () => undefined,
        }),
      }
    }

    // Suppressed derived scriptNotes
    const apr23_0500 = factsFor('public/apr-23', 'apr23_0500')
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

    const apr20_0120 = factsFor('public/apr-20', 'apr20_0120')
    assert.ok(apr20_0120.facts.hint, `apr20_0120 should keep comment.select hint (${lang})`)
    assert.equal(apr20_0120.facts.scriptNote, undefined, `apr20_0120 should suppress duplicate derived chain (${lang})`)

    // Preserved counterexample side-effect condition notes across detail, reading, and Markdown
    const restorationOutcome = menuValues['node.apr23_0570.availabilityOutcome']
    for (const [sectionId, nodeId] of [
      ['public/apr-23', 'apr23_0570'],
      ['sunohara', 'sunohara_0180'],
    ] as const) {
      const { chapter, facts } = factsFor(sectionId, nodeId)
      assert.equal(steamMenus.nodes[nodeId].availabilityRole, 'side-effect', `${nodeId} (${lang})`)
      assert.ok(facts.rules?.length, `${nodeId} should render formula rules (${lang})`)
      assert.ok(facts.scriptNote?.includes(restorationOutcome), `${nodeId} detail must keep restoration note (${lang})`)
      assert.ok(
        sliceHtml(chapter.full, nodeId).includes(esc(restorationOutcome)),
        `${nodeId} chapter reading must keep restoration note (${lang})`,
      )
      assert.ok(
        sliceMd(chapter.output, nodeId).includes(restorationOutcome),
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
      const { facts } = factsFor(sectionId, nodeId)
      assert.ok(facts.scriptNote, `${nodeId} must preserve its derived scriptNote (${lang})`)
    }

    // Formula and route guidance own these notes, including the single recap after the merge.
    const kotomi_0650 = factsFor('kotomi', 'kotomi_0650')
    assert.ok(kotomi_0650.facts.rules?.length, `kotomi_0650 should render formula rules (${lang})`)
    assert.equal(kotomi_0650.facts.scriptNote, undefined, `kotomi_0650 must not carry a manual scriptNote (${lang})`)

    const kotomi_0630 = factsFor('kotomi', 'kotomi_0630')
    assert.equal(kotomi_0630.facts.scriptNote, undefined)
    const confession = kotomi_0630.facts.rules!.flatMap((row) => row.segments)
    assert.deepEqual(
      confession.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [])),
      ['kotomi_0680'],
    )
    assert.ok(kotomi_0630.facts.hasCommentNoteBody)
    const threshold = selectSegmentText(confession)
    for (const n of [6, 5]) assert.ok(threshold.includes(String(n)), lang)
    const bonuses = factsFor('tomoyo', 'tomoyo_0520').facts.rules!.filter((r) => r.kind === 'checklist')
    assert.equal(bonuses.length, 6)
    const ids = bonuses.map((row) =>
      row.segments.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [])),
    )
    assert.deepEqual(ids[3], ['apr18_0560', 'apr19_0260', 'tomoyo_0720'])
    assert.deepEqual(ids[5], ['tomoyo_0080', 'tomoyo_0800', 'tomoyo_0830'])

    for (const optionId of ['fuuko_0090', 'fuuko_0100', 'fuuko_0120'] as const) {
      const { facts } = factsFor('fuuko', optionId)
      assert.ok(!facts.scriptNote, `${optionId} must not repeat Fuko merge note (${lang})`)
      assert.deepEqual(steamMenus.nodes[optionId].menuRefs, ['1006:52'], `${optionId} must keep menuRefs (${lang})`)
    }
    const recap = factsFor('fuuko', 'fuuko_0150').facts
    assert.equal(recap.scriptNote, undefined)
    assert.deepEqual(
      recap.hint?.segments.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [])).sort(),
      ['apr24_0660', 'apr24_0670', 'fuuko_0190', 'fuuko_0220'],
      lang,
    )
  }
})

test('detail panel aligns orb gating, rule order, and non-condition note order with projectNodeSemantics', async () => {
  const { ui, nodeIndex, steamMenus } = await fixture.getLocale('en', false)
  const renderDrawer = async (sectionId: string, nodeId: string) => {
    const { section } = await fixture.mods.loadChapter(sectionId, 'en')
    const node = section.nodes.find((n: Section['nodes'][number]) => n.id === nodeId)!
    const { attribution } = presentChapter(section, eventMarks)
    const facts = nodeFacts(section, node, 'en', {
      attribution,
      steamMenus,
      nodeIndex,
      skipExplanation: fixture.mods.skipExplanation,
    })
    const projection = projectNodeSemantics(section, node, facts, { qualifiedTitle: node.text })
    const html = renderSurface(fixture.mods.NodeDetailPanel, {
      data: section,
      node,
      attribution,
      steamMenus,
      nodeIndex,
      lang: 'en',
      chapterHeading: section.title,
    })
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

test('shared projection preserves direct outcomes, conditional retries, caution tiers, and intentional surface boundaries across corpus', async () => {
  const { ui, nodeIndex, steamMenus, chapters } = await fixture.getLocale('en', false)
  let conditionalRetryCount = 0
  let replayChoiceOptionCount = 0
  let cautionCount = 0
  let borrowedParentNoteCount = 0
  let siblingMenuOptionCount = 0
  let eventMenuReturnCount = 0
  let transitionJumpCount = 0
  const conditionalRetryIds: string[] = []
  const cautionIds: string[] = []

  for (const { section, content, attribution, full: html, output: markdown, cards: rawNodes } of chapters) {
    for (const entry of content.nodes) {
      const node = rawNodes.get(entry.id)!
      const facts = nodeFacts(section, node, 'en', {
        attribution,
        steamMenus,
        nodeIndex,
        skipExplanation: fixture.mods.skipExplanation,
      })
      const nodeHtml = sliceHtml(html, entry.id)
      const nodeMd = sliceMd(markdown, entry.id)
      const directIdx = entry.groups.findIndex((g) => g.kind === 'directOutcome')
      const branchIdx = entry.groups.findIndex((g) => g.label === ui.ui_chapter_branches)
      const jumpIdx = entry.groups.findIndex((g) => g.label === ui.ui_chapter_jumps)

      if (entry.semanticKind === 'choice-option') {
        if (facts.borrowed?.hasDisclosure) {
          borrowedParentNoteCount++
          assert.ok(
            !nodeHtml.includes(ui.ui_parent_menu_notes) && !nodeHtml.includes(ui.ui_parent_menu_other_paths),
            entry.id + ' must omit borrowed parent notes in ChapterReading',
          )
          assert.ok(
            !nodeMd.includes(ui.ui_parent_menu_notes) && !nodeMd.includes(ui.ui_parent_menu_other_paths),
            entry.id + ' must omit borrowed parent notes in Markdown',
          )
        }
        if (facts.parentMenus.length > 0) {
          siblingMenuOptionCount++
          assert.ok(
            !nodeHtml.includes(ui.ui_sibling_options) && !nodeMd.includes(ui.ui_sibling_options),
            entry.id + ' must omit sibling menus in linear chapter output',
          )
        }

        const hasReplay = Boolean(
          facts.parentRetry || facts.reduced || facts.jumps.some((jump) => jump.kind !== 'transition'),
        )
        if (hasReplay) {
          replayChoiceOptionCount++
          assert.ok(directIdx >= 0, entry.id + ' missing directOutcome group')
          const direct = entry.groups[directIdx]
          assert.equal(direct.label, ui.ui_option_direct_outcome, entry.id)
          if (branchIdx >= 0) assert.ok(directIdx < branchIdx, entry.id + ' directOutcome must precede branches')
          if (jumpIdx >= 0) assert.ok(directIdx < jumpIdx, entry.id + ' directOutcome must precede jumps')
          assert.ok(nodeHtml.includes('data-group="directOutcome"'), entry.id + ' reading missing directOutcome')
          assert.ok(
            nodeMd.includes('**' + ui.ui_option_direct_outcome + '**'),
            entry.id + ' markdown missing directOutcome',
          )

          // Zero duplicate replay entries in Possible branches or Possible jumps.
          const branchItems = branchIdx >= 0 ? entry.groups[branchIdx].items : []
          assert.ok(
            !branchItems.some(
              (row) =>
                (facts.reduced !== undefined && row.id === facts.reduced.id) ||
                row.parts.some(
                  (part) => part.text.includes(ui.ui_reduced_return) || part.text.includes(ui.ui_chapter_return),
                ),
            ),
            entry.id + ' must not duplicate replay outcomes in Possible branches',
          )
          const jumpItems = jumpIdx >= 0 ? entry.groups[jumpIdx].items : []
          assert.ok(
            !jumpItems.some((row) =>
              row.parts.some(
                (part) =>
                  part.text.includes(ui.ui_chapter_retry) ||
                  part.text.includes(ui.ui_retry_menu) ||
                  part.text.includes(ui.ui_conditional_retry),
              ),
            ),
            entry.id + ' must not duplicate retry jumps in Possible jumps',
          )

          if (facts.parentRetry?.kind === 'conditional-retry') {
            conditionalRetryCount++
            conditionalRetryIds.push(entry.id)
            assert.ok(
              direct.items.some((row) => row.parts.some((part) => part.text.includes(ui.ui_conditional_retry))),
              entry.id + ' directOutcome must include ui_conditional_retry',
            )
            assert.ok(
              nodeHtml.includes(ui.ui_conditional_retry),
              entry.id + ' reading must include ui_conditional_retry',
            )
            assert.ok(
              nodeMd.includes(ui.ui_conditional_retry),
              entry.id + ' markdown must include ui_conditional_retry',
            )
          } else if (facts.parentRetry?.kind === 'retry') {
            assert.ok(
              direct.items.some((row) => row.parts.some((part) => part.text.includes(ui.ui_retry_menu))),
              entry.id + ' directOutcome must include ui_retry_menu',
            )
          }
        } else {
          assert.equal(directIdx, -1, entry.id + ' non-replay choice-option must not emit directOutcome')
        }
      } else {
        assert.equal(directIdx, -1, entry.id + ' non-choice-option must not emit directOutcome')
        if (entry.semanticKind === 'event' && facts.returns.length > 0) {
          eventMenuReturnCount++
          assert.ok(branchIdx >= 0, entry.id + ' event menuReturn must stay in Possible branches')
        }
      }

      if (facts.jumps.some((jump) => jump.kind === 'transition')) {
        transitionJumpCount++
        assert.ok(jumpIdx >= 0, entry.id + ' transition jump must stay in Possible jumps')
      }

      const cautionGroup = entry.groups.find((g) => g.kind === 'caution')
      if (cautionGroup) {
        cautionCount++
        cautionIds.push(entry.id)
        assert.equal(cautionGroup.tier, 'emphasis', entry.id + ' caution group must have tier emphasis')
        assert.ok(
          nodeHtml.includes('data-group="caution"') &&
            nodeHtml.includes('data-note-tier="emphasis"') &&
            nodeHtml.includes('border-[var(--accent-gold-border)]') &&
            nodeHtml.includes('bg-[var(--accent-gold-soft)]/55') &&
            nodeHtml.includes('text-amber-900'),
          entry.id + ' reading caution must render warm amber emphasis callout',
        )
        assert.ok(
          nodeMd.includes('> **' + ui.ui_caution + '**'),
          entry.id + ' markdown caution must render as blockquote',
        )
      }
    }
  }

  assert.equal(conditionalRetryCount, 7)
  assert.ok(conditionalRetryIds.includes('fuuko_0200') && conditionalRetryIds.includes('nagisa_0320'))
  assert.equal(replayChoiceOptionCount, 27)
  assert.equal(cautionCount, 15)
  assert.ok(cautionIds.includes('apr22_0820') && cautionIds.includes('after_story_0550'))
  assert.ok(borrowedParentNoteCount >= 122)
  assert.equal(siblingMenuOptionCount, 652)
  assert.equal(eventMenuReturnCount, 17)
  assert.equal(transitionJumpCount, 25)
})
