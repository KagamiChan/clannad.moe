import { isDrawnEdge } from '@clannad/core/menu-table'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { cardSlots } from '../../packages/web/src/card-slots.ts'
import { visualKind } from '../../packages/web/src/node-schema.ts'
import { guide, menuTable, sections } from './guide-fixture.ts'
import {
  count,
  esc,
  getSharedPresentationFixture,
  sliceHtml,
  sliceMd,
  stripUpstreamMd,
} from './presentation-fixture.ts'

test('sources, retries, reduced menus, borrowed notes, rules, and ending notes match across surfaces', async () => {
  const key = 'en'
  const fixture = await getSharedPresentationFixture()
  const { lang, ui, nodeIndex } = await fixture.getLocaleData(key)
  const menus = menuTable.bindings.filter((binding) => binding.role === 'live-choice')
  const liveSources = new Set(menus.flatMap((menu) => [menu.parentId, ...menu.choiceNodes]))
  const upstream = guide.catalogs[key].markdown.upstream

  for (const { sectionId } of sections) {
    const [{ section, content, attribution, cards }, full, output] = await Promise.all([
      fixture.getChapter(key, sectionId),
      fixture.getReadingHtml(key, sectionId),
      fixture.getMarkdownHttp(key, sectionId),
    ])

    for (const entry of content.nodes) {
      const { id, groups } = entry
      const node = cards.get(id)!
      const raw = guide.nodeIndex.get(id)!.node
      const parent = cards.get(section.edges.find((edge) => edge.to === id)?.from ?? '')
      const facts = await fixture.getNodeFacts(key, sectionId, id)
      const rows = groups.flatMap((g) => g.items)
      const source = groups.filter((g) => g.kind === 'source')
      const card = stripUpstreamMd(sliceMd(output, id), upstream)
      const html = sliceHtml(full, id)
      const drawer = await fixture.getDrawerHtml(key, sectionId, id)

      const rawParent = parent && guide.nodeIndex.get(parent.id)!.node
      const formula = rawParent?.conditionFormula
      const context = node.skipBadge && formula?.kind === 'any' && formula.contextChoice
      const menu = context && menus.find((binding) => binding.choiceNodes.includes(context))
      const expected =
        raw.choiceRef ??
        raw.conditionRef ??
        (rawParent?.kind === 'condition' ? rawParent.conditionRef : undefined) ??
        (menu ? { sectionId: guide.owners.get(menu.parentId)!, nodeId: menu.parentId } : undefined)
      assert.deepEqual(facts.source?.target, expected, id)
      assert.equal(source.length, Number(!!expected), id)
      if (expected) {
        const target = guide.nodeIndex.get(expected.nodeId)!.node
        const label =
          target.kind === 'quit'
            ? ui.ui_source_ending
            : liveSources.has(target.id)
              ? ui.ui_condition_source
              : ui.ui_source_event
        assert.equal(source[0].label, label, id)
        assert.deepEqual(
          source[0].items.map((row) => [row.id, row.parts[0].target]),
          [[facts.source!.id, expected]],
        )
        assert.ok(drawer.includes('data-target="' + expected.nodeId + '"'), id)
        assert.ok(html.includes('#' + expected.nodeId + '"'), id)
        assert.ok(card.includes('/guide-markdown/' + expected.sectionId + '#' + expected.nodeId + ')'), id)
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

      if (facts.model.semanticKind === 'choice-option') {
        if (facts.parentRetry) {
          const inactiveMatches = facts.siblingMenuGroups.reduce(
            (sum, group) =>
              sum +
              group.choices.filter(
                (choice) => choice.nodeId !== id && choice.outcome?.text === facts.parentRetry!.trigger,
              ).length,
            0,
          )
          assert.equal(
            count(drawer, esc(facts.parentRetry.trigger)),
            1 + 2 * inactiveMatches,
            `${id}: parentRetry.trigger should appear once outside inactive sibling rows`,
          )
        }
        if (groups.some((g) => g.kind === 'directOutcome')) {
          const directIdx = drawer.indexOf('data-option-direct-outcome=')
          assert.ok(directIdx >= 0, id)
          const sourceIdx = drawer.indexOf('data-source-context=')
          if (sourceIdx >= 0) assert.ok(directIdx > sourceIdx, `${id}: direct outcome after parent link`)
          const asideIdx = drawer.indexOf('detail-aside')
          if (asideIdx >= 0) assert.ok(directIdx < asideIdx, `${id}: direct outcome before aside notes`)
          for (const marker of ['data-option-downstream=', 'data-sibling-options=', 'data-parent-menu-notes=']) {
            const markerIdx = drawer.indexOf(marker)
            if (markerIdx >= 0) assert.ok(directIdx < markerIdx, `${id}: direct outcome before ${marker}`)
          }
        }
        const parentNotes = facts.borrowed
        assert.equal(drawer.includes('data-parent-menu-notes='), Boolean(parentNotes?.hasDisclosure), id)
        if (parentNotes) {
          if (parentNotes.optionPaths.length > 0) {
            assert.ok(drawer.includes('data-option-downstream='), id)
            const block = drawer.split('data-option-downstream=')[1].split(/data-detail-card|data-parent-menu-notes/)[0]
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
        }
      } else {
        assert.ok(!drawer.includes('data-option-direct-outcome='), `${id}: non-choice-option omits direct outcome card`)
      }

      assert.deepEqual(
        entry.notes.filter((note) => !note.id.endsWith(':guideNote')).map((note) => note.text),
        node.asideNotes ?? [],
        id,
      )
      const cn = groups.find((g) => g.kind === 'commentNote')
      if (node.comment?.summary) {
        assert.ok(cn && (cn.note || cn.noteParts?.length || cn.items.length > 0), id + ' missing comment.summary')
      }
      assert.equal(groups.filter((g) => g.kind === 'caution').length, Number(!!node.comment?.caution), id)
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
})
