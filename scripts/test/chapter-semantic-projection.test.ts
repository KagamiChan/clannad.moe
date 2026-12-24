import assert from 'node:assert/strict'
import { afterAll, beforeAll, test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { renderChapterMarkdown } from '../../packages/web/src/chapter-markdown.ts'
import type { ChapterContent } from '../../packages/web/src/chapter-types.ts'
import { presentChapter } from '../../packages/web/src/presentation.ts'
import { eventMarks } from './guide-fixture.ts'
import { createPresentationFixture, esc, sliceHtml, sliceMd } from './presentation-fixture.ts'

let fixture: Awaited<ReturnType<typeof createPresentationFixture>>

beforeAll(async () => {
  fixture = await createPresentationFixture()
})

afterAll(async () => {
  await fixture.close()
})

test('unified semantic projection preserves corpus parity across reading and Markdown', async () => {
  const { ui, nodeIndex, steamMenus, chapters } = await fixture.getLocale('en', false)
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
    assert.ok(!html.includes(ui.ui_plan_start_here), sectionId + ' must not render planFromHere in ChapterReading')
    assert.ok(!markdown.includes(ui.ui_plan_start_here), sectionId + ' must not render planFromHere in Markdown')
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
        const hasRules = Boolean(node.formulaRules?.length || node.comment?.rules?.length)
        const hasHint = Boolean(node.comment?.selectSegments.length)
        const hasCaution = Boolean(node.comment?.caution)
        const hasProg = Boolean(node.progressRequirement)
        const branchIdx = entry.groups.findIndex(
          (g) => g.label === ui.ui_chapter_branches || g.itemsLabel === ui.ui_chapter_branches,
        )
        if (node.conditionBasis && node.conditionBasis !== 'retired' && !hasRules && !hasHint && !hasProg) {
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
              ['source', 'basis', 'savePoint', 'skip'].includes(g.kind ?? '') ||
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
  assert.equal(basisOnlyCount, 31)
  assert.ok(ruledConditionCount >= 44)
  assert.equal(conditionBranchParentCount, 473)
  assert.equal(choiceOptionParentCount, 652)
  assert.equal(contextualEventParentCount, 46)
  assert.equal(multiStepMenuCount, 9)
  assert.equal(multiStepGroupCount, 10)
})

test('real-node semantic projection and commentNote ordering', async () => {
  const { ui } = await fixture.getLocale('en', false)
  const groupTags = (entry: ChapterContent['nodes'][number]) =>
    entry.groups.map((g) => g.kind ?? (g.ordered ? 'menu' : g.label))
  const entryOf = async (sectionId: string, nodeId: string) =>
    (await fixture.mods.loadChapter(sectionId, 'en')).content.nodes.find((n) => n.id === nodeId)!

  const nagisa2010 = await entryOf('nagisa', 'nagisa_2010')
  assert.equal(nagisa2010.positiveEnding, true)
  assert.equal(nagisa2010.safeTag, 'Festival · Yell')
  assert.equal(nagisa2010.notes.length, 1)
  assert.ok(nagisa2010.notes[0].id.endsWith(':guideNote') && nagisa2010.groups[0].note)
  assert.deepEqual(groupTags(nagisa2010), ['commentNote', 'caution'])

  const as0541 = await entryOf('after-story', 'after_story_0541')
  assert.equal(as0541.groups[0].kind, 'basis')
  assert.equal(as0541.groups[0].items[0].parts[0].text, ui.ui_detail_guard)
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
  for (const id of ['after_story_0460', 'after_story_1620']) {
    const basis = (await entryOf('after-story', id)).groups.find((g) => g.kind === 'basis')!
    assert.deepEqual(
      basis.items.map((row) => row.parts.map((p) => p.text).join('')),
      [ui.ui_detail_counter],
      id,
    )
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
  assert.deepEqual(groupTags(apr150080), ['menu', 'commentNote', 'caution'])
  assert.equal(
    apr150080.groups[1].label,
    ui.ui_note_label + ' · Library: A strange girl invites you to share her lunch',
  )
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
