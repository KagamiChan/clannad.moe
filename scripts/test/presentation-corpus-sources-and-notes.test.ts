import { isDrawnEdge } from '@clannad/core/menu-table'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { cardSlots } from '../../packages/web/src/card-slots.ts'
import { liveChoiceNodes } from '../../packages/web/src/localize-guide.ts'
import { visualKind } from '../../packages/web/src/node-schema.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { guide, liveChoices, menuTable, sections } from './guide-fixture.ts'
import {
  count,
  esc,
  getSharedPresentationFixture,
  sliceHtml,
  sliceMd,
  stripUpstreamMd,
} from './presentation-fixture.ts'

const choices = liveChoiceNodes(menuTable)
const liveMenus = menuTable.bindings.filter((binding) => binding.role === 'live-choice')

for (const key of searchLocales) {
  test(`sources, retries, reduced menus, borrowed notes, rules, and ending notes match across surfaces (${key})`, async () => {
    const fixture = await getSharedPresentationFixture()
    const { lang, ui, nodeIndex } = await fixture.getLocaleData(key)
    const upstream = guide.catalogs[key].markdown.upstream
    let optionHints = 0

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
        const formula = parent?.conditionFormula
        const ctx = node.skipBadge && formula?.kind === 'any' && formula.contextChoice
        const fallback = ctx && liveMenus.find((m) => m.choiceNodes.includes(ctx))?.parentId
        const skip = fallback ? { sectionId: guide.owners.get(fallback)!, nodeId: fallback } : undefined
        const expected =
          raw.choiceRef ?? raw.conditionRef ?? (parent?.kind === 'condition' ? parent.conditionRef : undefined) ?? skip
        const facts = await fixture.getNodeFacts(key, sectionId, id)
        const rows = groups.flatMap((g) => g.items)
        const source = groups.filter((g) => g.kind === 'source')
        const card = stripUpstreamMd(sliceMd(output, id), upstream)
        const html = sliceHtml(full, id)
        const drawer = await fixture.getDrawerHtml(key, sectionId, id)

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
    assert.ok(optionHints > 0)
  })
}
