import assert from 'node:assert/strict'
import { test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { sections } from './guide-fixture.ts'
import { getSharedPresentationFixture, sliceHtml, sliceMd } from './presentation-fixture.ts'

test('live savePoints layering does not mutate cached chapter content', async () => {
  const fixture = await getSharedPresentationFixture()
  const { nodeIndex } = await fixture.getLocaleData('en')
  const domain = await fixture.mods.loadPlannerDomain()
  const nagisa = await fixture.getChapter('en', 'nagisa')
  const cachedBefore = fixture.mods.getCachedChapter('nagisa', 'en')
  const emptySavePoints = domain.savePointsForGuide(new Set(), nodeIndex, 'en')
  const clearedAll = new Set(domain.plannerTargets.flatMap((t) => domain.completionKeys(t)))
  const clearedSavePoints = domain.savePointsForGuide(clearedAll, nodeIndex, 'en')
  const htmlOff = await fixture.getReadingHtml('en', 'nagisa')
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

test('steamMenusLoading omits empty Direct outcome card and event menuReturn stays in shell footer', async () => {
  const fixture = await getSharedPresentationFixture()
  const { nodeIndex, steamMenus } = await fixture.getLocaleData('en')
  const { section, attribution, cards } = await fixture.getChapter('en', 'sunohara')

  const sunoharaLoading = renderSurface(fixture.mods.NodeDetailPanel, {
    data: section,
    node: cards.get('sunohara_0590')!,
    attribution,
    steamMenus: undefined,
    steamMenusLoading: true,
    nodeIndex,
    lang: 'en',
    chapterHeading: section.title,
    jumpToNode: () => {},
    navigateNode: () => {},
  })
  assert.ok(
    !sunoharaLoading.includes('data-option-direct-outcome='),
    'sunohara_0590 must not render an empty Direct outcome card while waiting for return labels',
  )
  assert.ok(
    !sunoharaLoading.includes('role="none"'),
    'sunohara_0590 must not render an orphan footer separator while waiting for return labels',
  )

  const eventReturn = renderSurface(fixture.mods.NodeDetailPanel, {
    data: section,
    node: cards.get('sunohara_0160')!,
    attribution,
    steamMenus,
    nodeIndex,
    lang: 'en',
    chapterHeading: section.title,
    jumpToNode: () => {},
    navigateNode: () => {},
  })
  assert.ok(!eventReturn.includes('data-option-direct-outcome='))
  const eventSepIdx = eventReturn.indexOf('role="none"')
  assert.ok(eventSepIdx >= 0 && eventReturn.indexOf(' replay ', eventSepIdx) > eventSepIdx)
})

test('shared projection preserves direct outcomes, conditional retries, caution tiers, and intentional surface boundaries across corpus', async () => {
  const fixture = await getSharedPresentationFixture()
  const { ui } = await fixture.getLocaleData('en')
  let conditionalRetryCount = 0
  let replayChoiceOptionCount = 0
  let cautionCount = 0
  let borrowedParentNoteCount = 0
  let siblingMenuOptionCount = 0
  let eventMenuReturnCount = 0
  let transitionJumpCount = 0
  const conditionalRetryIds: string[] = []
  const cautionIds: string[] = []

  for (const { sectionId } of sections) {
    const [{ content }, html, markdown] = await Promise.all([
      fixture.getChapter('en', sectionId),
      fixture.getReadingHtml('en', sectionId),
      fixture.getMarkdownHttp('en', sectionId),
    ])

    for (const entry of content.nodes) {
      const facts = await fixture.getNodeFacts('en', sectionId, entry.id)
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
          nodeHtml.includes('data-group="caution"') && nodeHtml.includes('data-note-tier="emphasis"'),
          entry.id + ' reading caution must render emphasis callout',
        )
        assert.ok(
          nodeMd.includes('> **' + ui.ui_caution + '**'),
          entry.id + ' markdown caution must render as blockquote',
        )
      }
    }
  }

  assert.ok(conditionalRetryCount > 0)
  assert.ok(conditionalRetryIds.includes('fuuko_0200') && conditionalRetryIds.includes('nagisa_0320'))
  assert.ok(replayChoiceOptionCount > 0)
  assert.ok(cautionCount > 0)
  assert.ok(cautionIds.includes('apr22_0820') && cautionIds.includes('after_story_0550'))
  assert.ok(borrowedParentNoteCount > 0)
  assert.ok(siblingMenuOptionCount > 0)
  assert.ok(eventMenuReturnCount > 0)
  assert.ok(transitionJumpCount > 0)
})
