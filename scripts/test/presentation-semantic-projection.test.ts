import { resolveConditionBasis } from '@clannad/core/condition-formula'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { renderChapterMarkdown } from '../../packages/web/src/chapter-markdown.ts'
import { presentChapter } from '../../packages/web/src/presentation.ts'
import { eventMarks, guide, sections } from './guide-fixture.ts'
import { esc, getSharedPresentationFixture, sliceHtml, sliceMd } from './presentation-fixture.ts'

test('unified semantic projection preserves corpus parity across reading and Markdown', async () => {
  const fixture = await getSharedPresentationFixture()
  const { ui, nodeIndex, steamMenus } = await fixture.getLocaleData('en')
  const counterFlags = new Set(guide.saves.clears.filter((c) => c.kind === 'counter').map((c) => c.flag))
  const domain = await fixture.mods.loadPlannerDomain()
  const emptySavePoints = domain.savePointsForGuide(new Set(), nodeIndex, 'en')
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
      assert.ok(!entry.groups.some((group) => group.kind === 'savePoint'), entry.id + ' static content omits savePoint')

      if (entry.semanticKind === 'ending') {
        const safeTag = node.endingMeta?.safeTag
        assert.ok(safeTag, entry.id + ' missing safeTag')
        assert.equal(nodeHtml.split(esc(safeTag)).length - 1, 1, entry.id + ' safeTag once in reading')
        const headerBlock = nodeMd.split('\n\n')[1]
        const titleHasTag = entry.title.includes(safeTag)
        assert.equal(headerBlock.includes(safeTag), !titleHasTag, entry.id)
      }
      const entryWithSave = contentWithSavePoints?.nodes.find((n) => n.id === entry.id)
      if (emptySavePoints.has(entry.id)) {
        assert.ok(
          entryWithSave?.groups.some((group) => group.kind === 'savePoint'),
          entry.id,
        )
        const live = sliceHtml(htmlWithSavePoints, entry.id)
        assert.ok(live.includes('data-group="savePoint" data-note-tier="emphasis"'), entry.id)
        assert.ok(live.lastIndexOf('data-group="menu"') < live.indexOf('data-group="savePoint"'), entry.id)
        if (entry.id === 'nagisa_1630')
          assert.ok(
            live.indexOf(esc(ui.ui_variants_title)) > 0 &&
              live.indexOf(esc(ui.ui_variants_title)) < live.indexOf('data-group="savePoint"'),
          )
        assert.ok(sliceMd(markdownWithSavePoints, entry.id).includes('> **' + ui.ui_save_heading + '**'), entry.id)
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
          const basisIdx = entry.groups.findIndex((g) => g.kind === 'basis')
          assert.ok(basisIdx >= 0, entry.id + ' missing conditionBasis group')
          if (branchIdx >= 0) assert.ok(basisIdx < branchIdx, entry.id + ' basis must precede branches')
        }
        if ((hasRules || hasHint || hasCaution) && branchIdx >= 0) {
          for (const kind of ['require', 'exclude', 'case', 'checklist', 'outcome', 'select', 'caution'] as const) {
            const idx = entry.groups.findIndex((g) => g.kind === kind)
            if (idx >= 0) assert.ok(idx < branchIdx, `${entry.id} ${kind} must precede branches`)
          }
        }
      }
      if (entry.semanticKind === 'condition-branch' || entry.semanticKind === 'choice-option') {
        assert.ok(entry.parentLink && nodeHtml.includes('data-parent-link=""'), entry.id)
      }
      if (entry.semanticKind === 'event' && entry.parentLink) {
        assert.ok(nodeHtml.includes('data-parent-link=""'), entry.id)
      }
      const multiGroups = (node.comment?.optionGroups ?? []).filter((g) => g.choices.length > 1)
      if (multiGroups.length > 0) {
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
        assert.ok(hasSummary, entry.id + ' empty commentNote')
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
})

test('retry outcomes precede notes and standalone event paths need no empty heading', async () => {
  const fixture = await getSharedPresentationFixture()
  for (const key of ['en', 'ja', 'zh'] as const) {
    const { nodeIndex, ui } = await fixture.getLocaleData(key)
    for (const id of [
      'apr23_1040',
      'apr24_0700',
      'apr24_0710',
      'apr25_0220',
      'apr25_0230',
      'apr25_0240',
      'kappei_0130',
      'kappei_0140',
      'kappei_0150',
    ]) {
      const drawer = await fixture.getDrawerHtml(key, nodeIndex.get(id)!.sectionId, id)
      const outcome = drawer.indexOf('data-option-direct-outcome')
      const notes = drawer.search(/detail-aside|data-note-tier/)
      assert.ok(outcome >= 0 && outcome < notes, id)
    }
    const id = 'nagisa_0300'
    const { groups } = (await fixture.getChapter(key, 'nagisa')).byId.get(id)!
    assert.ok(!groups.some((g) => g.kind === 'commentNote'))
    const paths = groups.filter((g) => g.label === ui.ui_choice_path)
    assert.equal(paths.length, 2)
    for (const path of paths)
      assert.ok(path.items[0].groups?.some((g) => g.label === ui.ui_affected_events && g.items.length))
    assert.ok(!sliceMd(await fixture.getMarkdownHttp(key, 'nagisa'), id).includes('\n### '))
  }
})

test('live reading keeps each destination linked and lists shared earlier and outcome checks once', async () => {
  const fixture = await getSharedPresentationFixture()
  const domain = await fixture.mods.loadPlannerDomain()
  for (const key of ['en', 'ja', 'zh'] as const) {
    const { lang, nodeIndex, steamMenus, ui, sep } = await fixture.getLocaleData(key)
    const points = domain.savePointsForGuide(new Set(), nodeIndex, lang)
    let sharedChecks = 0
    for (const [id, point] of points) {
      const { section, attribution } = await fixture.getChapter(key, point.section)
      const chapter = fixture.mods.buildChapter(
        section,
        presentChapter(section, eventMarks).reading,
        attribution,
        lang,
        steamMenus,
        nodeIndex,
        points,
      )
      const groups = chapter.nodes.find((n) => n.id === id)!.groups
      const save = groups.find((g) => g.kind === 'savePoint')!
      assert.equal(groups.indexOf(save), groups.map((g) => g.kind).lastIndexOf('menu') + 1, id)
      for (const [i, arm] of point.arms.entries()) {
        const rows = save.items[i].groups!
        const destinations = new Map(arm.destinations.map((d) => [d.id, d]))
        assert.equal(rows.length, new Set(arm.destinations.map((d) => JSON.stringify(d.prior))).size, id)
        for (const row of rows) {
          const lines = row.items.filter((item) => !item.parts.some((p) => p.target)).map((item) => item.parts[0].text)
          for (const { target } of row.items.flatMap((item) => item.parts)) {
            if (!target?.nodeId) continue
            const dest = destinations.get(target.nodeId)!
            assert.equal(target.sectionId, dest.section)
            destinations.delete(target.nodeId)
            const earlier = dest.prior.filter((r) => !r.outcome || r.alternatives.length === 1)
            const outcome = dest.prior.filter((r) => r.outcome)
            if (outcome.some((reason) => reason.alternatives.length === 1)) sharedChecks++
            assert.deepEqual(
              lines,
              [
                ...(earlier.length ? [[ui.ui_save_prior, ...earlier.map((r) => r.label)].join(sep)] : []),
                ...(outcome.length ? [[ui.ui_save_outcome, ...outcome.map((r) => r.label)].join(sep)] : []),
              ],
              dest.id,
            )
          }
        }
        assert.equal(destinations.size, 0, id)
      }
    }
    assert.equal(sharedChecks, 14)
  }
})

test('observed condition branches prepend parent condition links without altering revisit or option event leaves', async () => {
  const fixture = await getSharedPresentationFixture()
  const nodeRefs = (segments: readonly { kind: string; ref?: { kind: string; nodeId?: string } }[]) =>
    segments.flatMap((s) => (s.kind === 'ref' && s.ref?.kind === 'node' && s.ref.nodeId ? [s.ref.nodeId] : []))

  for (const key of ['zh', 'en', 'ja'] as const) {
    const { nodeIndex } = await fixture.getLocaleData(key)
    const afterStory = await fixture.getChapter(key, 'after-story')
    const afterStoryMd = sliceMd(await fixture.getMarkdownHttp(key, 'after-story'), 'after_story_1540')
    const rules = afterStory.cards.get('after_story_1540')!.derivedRules!
    const cases = rules.filter((rule) => rule.kind === 'case')
    assert.deepEqual(
      cases.map((rule) => nodeRefs(rule.segments)),
      [
        ['nagisa_1210', 'nagisa_1250'],
        ['nagisa_1260', 'nagisa_1280'],
      ],
      `${key} after_story_1540 derivedRules should prepend parent condition refs`,
    )
    for (const [parentId, branchId] of [
      ['nagisa_1210', 'nagisa_1250'],
      ['nagisa_1260', 'nagisa_1280'],
    ] as const) {
      const parentText = nodeIndex.get(parentId)!.text
      const branchText = nodeIndex.get(branchId)!.text
      assert.ok(
        afterStoryMd.includes(
          `[${parentText}](https://clannad.moe/${key}/guide-markdown/nagisa#${parentId}) → [${branchText}](https://clannad.moe/${key}/guide-markdown/nagisa#${branchId})`,
        ),
        `${key} after_story_1540 Markdown should include ${parentId} → ${branchId}`,
      )
    }

    const nagisa = await fixture.getChapter(key, 'nagisa')
    for (const [checkId, expectedRefs] of [
      ['nagisa_0390', ['nagisa_0330', 'nagisa_0350', 'nagisa_0400']],
      ['nagisa_0540', ['nagisa_0330', 'nagisa_0360', 'nagisa_0550']],
      ['nagisa_0690', ['nagisa_0340', 'nagisa_0370', 'nagisa_0700']],
      ['nagisa_0800', ['nagisa_0340', 'nagisa_0380', 'nagisa_0810']],
    ] as const) {
      const requireRule = nagisa.cards.get(checkId)!.derivedRules!.find((rule) => rule.kind === 'require')!
      assert.deepEqual(
        nodeRefs(requireRule.segments),
        expectedRefs,
        `${key} ${checkId} revisit refs must stay unchanged`,
      )
    }

    const yukine = await fixture.getChapter(key, 'yukine')
    const yukineCases = yukine.cards.get('yukine_0160')!.derivedRules!.filter((rule) => rule.kind === 'case')
    assert.deepEqual(
      yukineCases.map((rule) => nodeRefs(rule.segments)),
      [['apr23_0820'], ['apr16_0410', 'apr16_0420']],
      `${key} yukine_0160 option event observed leaf must not prepend a parent link`,
    )
  }
})
