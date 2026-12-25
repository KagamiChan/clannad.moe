import { resolveConditionBasis } from '@clannad/core/condition-formula'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { renderChapterMarkdown } from '../../packages/web/src/chapter-markdown.ts'
import type { ChapterContent } from '../../packages/web/src/chapter-types.ts'
import { presentChapter } from '../../packages/web/src/presentation.ts'
import { eventMarks, guide, sections } from './guide-fixture.ts'
import { esc, getSharedPresentationFixture, sliceHtml, sliceMd } from './presentation-fixture.ts'

test('unified semantic projection preserves corpus parity across reading and Markdown', async () => {
  const fixture = await getSharedPresentationFixture()
  const { ui, nodeIndex, steamMenus } = await fixture.getLocaleData('en')
  const counterFlags = new Set(guide.saves.clears.filter((c) => c.kind === 'counter').map((c) => c.flag))
  const domain = await fixture.mods.loadPlannerDomain()
  const emptySavePoints = domain.savePointsForGuide(new Set(), nodeIndex, 'en')
  const countKeys = [
    'ending',
    'savePoint',
    'basisOnly',
    'ruledCondition',
    'conditionBranch',
    'choiceOption',
    'contextualEvent',
    'multiStepMenu',
    'multiStepGroup',
  ] as const
  const actual = Object.fromEntries(countKeys.map((k) => [k, 0])) as Record<(typeof countKeys)[number], number>
  const expected = { ...actual }

  for (const { sectionId } of sections) {
    const [{ section, content, attribution, byId, cards: rawNodes }, html, markdown] = await Promise.all([
      fixture.getChapter('en', sectionId),
      fixture.getReadingHtml('en', sectionId),
      fixture.getMarkdownHttp('en', sectionId),
    ])
    const visibleNodes = section.nodes.filter((n) => n.visibility !== 'hidden')
    assert.equal(content.nodes.length, visibleNodes.length, sectionId + ' projected node count')
    for (const node of visibleNodes) {
      assert.ok(byId.has(node.id), node.id + ' missing from projected chapter')
      const { model } = await fixture.getNodeFacts('en', sectionId, node.id)
      if (model.semanticKind === 'ending') expected.ending++
      if (emptySavePoints.has(node.id)) expected.savePoint++
      if (model.semanticKind === 'condition') {
        const hasRules = Boolean(node.derivedRules?.length)
        const hasHint = Boolean(node.comment?.selectSegments.length)
        const basis = resolveConditionBasis(node, counterFlags)
        if (basis && basis !== 'retired' && !hasRules && !hasHint && !node.progressRequirement) expected.basisOnly++
        if ((hasRules || hasHint || Boolean(node.comment?.caution)) && section.edges.some((e) => e.from === node.id)) {
          expected.ruledCondition++
        }
      }
      if (model.semanticKind === 'condition-branch') expected.conditionBranch++
      if (model.semanticKind === 'choice-option') expected.choiceOption++
      if (model.semanticKind === 'event' && model.context) expected.contextualEvent++
      const multi = (node.comment?.optionGroups ?? []).filter((g) => g.choices.length > 1)
      if (multi.length > 0) {
        expected.multiStepMenu++
        expected.multiStepGroup += multi.length
      }
    }
    const hasSavePoints = section.nodes.some((n) => emptySavePoints.has(n.id))
    const htmlWithSavePoints = hasSavePoints
      ? renderSurface(fixture.mods.ChapterReading, {
          chapter: content,
          savePoints: emptySavePoints,
          lang: 'en',
          sectionId,
          open: true,
        })
      : ''
    const contentWithSavePoints = hasSavePoints
      ? fixture.mods.buildChapter(
          section,
          presentChapter(section, eventMarks).reading,
          attribution,
          'en',
          steamMenus,
          nodeIndex,
          emptySavePoints,
        )
      : undefined
    const markdownWithSavePoints = contentWithSavePoints ? renderChapterMarkdown(contentWithSavePoints, []) : ''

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
      const nodeMd = sliceMd(markdown, entry.id)
      assert.ok(nodeHtml.includes(`data-card-kind="${entry.cardKind}"`), entry.id)
      assert.ok(nodeHtml.includes(`data-semantic-kind="${entry.semanticKind}"`), entry.id)
      assert.ok(!entry.groups.some((group) => group.kind === 'savePoint'), entry.id + ' static content omits savePoint')

      if (entry.semanticKind === 'ending') {
        actual.ending++
        const safeTag = node.endingMeta?.safeTag
        assert.ok(safeTag, entry.id + ' missing safeTag')
        assert.equal(nodeHtml.split(esc(safeTag)).length - 1, 1, entry.id + ' safeTag once in reading')
        const headerBlock = nodeMd.split('\n\n')[1]
        const titleHasTag = entry.title.includes(safeTag)
        assert.equal(Boolean(entry.safeTag), !titleHasTag, entry.id)
        assert.equal(headerBlock.includes(safeTag), !titleHasTag, entry.id)
      }
      const entryWithSave = contentWithSavePoints?.nodes.find((n) => n.id === entry.id)
      if (entryWithSave?.groups.some((group) => group.kind === 'savePoint')) {
        actual.savePoint++
        assert.ok(sliceHtml(htmlWithSavePoints, entry.id).includes('data-group="savePoint"'), entry.id)
        assert.ok(sliceMd(markdownWithSavePoints, entry.id).includes('**' + ui.ui_save_heading + '**'), entry.id)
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
          actual.basisOnly++
          const basisIdx = entry.groups.findIndex((g) => g.kind === 'basis')
          assert.ok(basisIdx >= 0, entry.id + ' missing conditionBasis group')
          if (branchIdx >= 0) assert.ok(basisIdx < branchIdx, entry.id + ' basis must precede branches')
        }
        if ((hasRules || hasHint || hasCaution) && branchIdx >= 0) {
          actual.ruledCondition++
          for (const kind of ['require', 'exclude', 'case', 'checklist', 'outcome', 'select', 'caution'] as const) {
            const idx = entry.groups.findIndex((g) => g.kind === kind)
            if (idx >= 0) assert.ok(idx < branchIdx, `${entry.id} ${kind} must precede branches`)
          }
        }
      }
      if (entry.semanticKind === 'condition-branch' || entry.semanticKind === 'choice-option') {
        actual[entry.semanticKind === 'condition-branch' ? 'conditionBranch' : 'choiceOption']++
        assert.ok(entry.parentLink && nodeHtml.includes('data-parent-link=""'), entry.id)
      }
      if (entry.semanticKind === 'event' && entry.parentLink) {
        actual.contextualEvent++
        assert.ok(nodeHtml.includes('data-parent-link=""'), entry.id)
      }
      const multiGroups = (node.comment?.optionGroups ?? []).filter((g) => g.choices.length > 1)
      if (multiGroups.length > 0) {
        actual.multiStepMenu++
        actual.multiStepGroup += multiGroups.length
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
  for (const key of countKeys) {
    assert.ok(expected[key] > 0, `${key} inventory must stay non-vacuous`)
    assert.equal(actual[key], expected[key], `${key} projected coverage must match source corpus`)
  }
})

test('real-node semantic projection and commentNote ordering', async () => {
  const fixture = await getSharedPresentationFixture()
  const { ui } = await fixture.getLocaleData('en')
  const groupTags = (entry: ChapterContent['nodes'][number]) =>
    entry.groups.map((g) => g.kind ?? (g.ordered ? 'menu' : g.label))
  const entryOf = async (sectionId: string, nodeId: string) =>
    (await fixture.getChapter('en', sectionId)).byId.get(nodeId)!

  const nagisa2010 = await entryOf('nagisa', 'nagisa_2010')
  assert.equal(nagisa2010.positiveEnding, true)
  assert.equal(nagisa2010.safeTag, 'Festival · Yell')
  assert.equal(nagisa2010.notes.length, 1)
  assert.ok(nagisa2010.notes[0].id.endsWith(':guideNote'))
  assert.ok(nagisa2010.groups[0].noteParts?.some((part) => part.target?.sectionId === 'after-story'))
  assert.deepEqual(groupTags(nagisa2010), ['commentNote', 'caution'])

  assert.equal((await entryOf('after-story', 'after_story_0541')).groups[0].kind, 'require')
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
