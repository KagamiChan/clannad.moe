import assert from 'node:assert/strict'
import { test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { projectNodeSemantics } from '../../packages/web/src/presentation.ts'
import { sections } from './guide-fixture.ts'
import { getSharedPresentationFixture, sliceHtml, sliceMd } from './presentation-fixture.ts'

test('chapter negotiation defers HTML and returns plain text for missing Markdown', async () => {
  const fixture = await getSharedPresentationFixture()
  const { chapterMarkdown, negotiateChapter } = fixture.mods
  const { ui } = await fixture.getUi('zh')
  const negotiate = (lang: string, route: string, accept: string) =>
    negotiateChapter(new Request(`https://clannad.moe/${lang}/guide/${route}`, { headers: { Accept: accept } }), {
      lang,
      route,
    })
  assert.equal(negotiate('en', 'nagisa', 'text/html'), undefined)
  for (const [lang, route, body] of [
    ['zh', 'missing', ui.ui_not_found],
    ['fr', 'nagisa', 'Chapter not found'],
  ]) {
    for (const response of [await chapterMarkdown(lang, route), await negotiate(lang, route, 'text/markdown')]) {
      assert.ok(response)
      assert.equal(response.status, 404)
      assert.equal(await response.text(), body)
      assert.equal(response.headers.get('content-type'), 'text/plain; charset=utf-8')
    }
  }
})

test('chapter Markdown localizes node-kind labels for event and orb cards', async () => {
  const fixture = await getSharedPresentationFixture()
  const labels = {
    tomoyo_0720: { zh: '剧情事件', en: 'Story Event', ja: 'ストーリーイベント' },
    tomoyo_0940: { zh: '光玉', en: 'Light Orb', ja: '光の玉' },
  }
  for (const prefix of ['zh', 'en', 'ja'] as const) {
    const output = await fixture.getMarkdownHttp(prefix, 'tomoyo')
    for (const [id, names] of Object.entries(labels)) {
      const label = names[prefix]
      assert.ok(output.includes('`' + id + '` · ' + label + ' · '), prefix + ' ' + id + ' -> ' + label)
    }
  }
})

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
          assert.ok(
            !nodeHtml.includes(ui.ui_sibling_options) && !nodeMd.includes(ui.ui_sibling_options),
            entry.id + ' must omit sibling menus in linear chapter output',
          )
        }

        const hasReplay = Boolean(
          facts.parentRetry || facts.reduced || facts.jumps.some((jump) => jump.kind !== 'transition'),
        )
        if (hasReplay) {
          assert.ok(directIdx >= 0, entry.id + ' missing directOutcome group')
          const direct = entry.groups[directIdx]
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
          assert.ok(branchIdx >= 0, entry.id + ' event menuReturn must stay in Possible branches')
        }
      }

      if (facts.jumps.some((jump) => jump.kind === 'transition')) {
        assert.ok(jumpIdx >= 0, entry.id + ' transition jump must stay in Possible jumps')
      }

      const cautionGroup = entry.groups.find((g) => g.kind === 'caution')
      assert.equal(Boolean(cautionGroup), Boolean(facts.caution), entry.id)
      if (cautionGroup) {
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
})

test('orb and counter conditionBasis projection omits fallback basis', async () => {
  const fixture = await getSharedPresentationFixture()
  const { ui } = await fixture.getLocaleData('en')
  const [afterStory, afterStoryMd] = await Promise.all([
    fixture.getChapter('en', 'after-story'),
    fixture.getMarkdownHttp('en', 'after-story'),
  ])
  for (const [id, expectedDigits] of [
    ['after_story_0460', '11'],
    ['after_story_1620', '13'],
  ] as const) {
    const entry = afterStory.byId.get(id)!
    assert.ok(
      entry.groups.some((g) => g.kind === 'require'),
      id + ' should render orbs conditionFormula as require',
    )
    assert.equal(
      entry.groups.find((g) => g.kind === 'basis'),
      undefined,
      id + ' should not fall back to basis',
    )
    const nodeMd = sliceMd(afterStoryMd, id)
    assert.ok(nodeMd.includes(expectedDigits), id + ' markdown must include numeric orb threshold')
    assert.ok(!nodeMd.includes('- ' + ui.ui_detail_counter), id + ' markdown must not emit generic Counter')
  }

  for (const [sectionId, id] of [
    ['tomoyo', 'tomoyo_0520'],
    ['fuuko', 'fuuko_0850'],
  ] as const) {
    const [{ section, byId, cards }, md, facts] = await Promise.all([
      fixture.getChapter('en', sectionId),
      fixture.getMarkdownHttp('en', sectionId),
      fixture.getNodeFacts('en', sectionId, id),
    ])
    const rawNode = cards.get(id)!
    const projection = projectNodeSemantics(section, rawNode, facts, { qualifiedTitle: rawNode.text })
    assert.equal(projection.conditionBasis.showBasisInChapter, false, id + ' showBasisInChapter')
    assert.equal(projection.conditionBasis.showOrbSummary, false, id + ' showOrbSummary')
    assert.ok(!byId.get(id)!.groups.some((g) => g.kind === 'basis'), id + ' must not emit basis group')
    assert.ok(!sliceMd(md, id).includes('**' + ui.ui_detail_basis + '**'), id + ' markdown must not emit basis')
  }
})
