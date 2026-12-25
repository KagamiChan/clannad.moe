import { buildOptionAttribution, hasRemainingCommentBody } from '@clannad/core/option-events'
import { isDrawnEdge } from '@clannad/core/menu-table'
import type { NeutralSection } from '@clannad/core/types'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { cardSlots } from '../../packages/web/src/card-slots.ts'
import { computeLayout, measureCardHeight, MIN_CARD_W, prepareLayout } from '../../packages/web/src/layout.ts'
import { liveChoiceNodes, localizeSection } from '../../packages/web/src/localize-guide.ts'
import { displayKinds, presentChapter } from '../../packages/web/src/presentation.ts'
import { commentContext, eventMarks, guide, liveChoices, menuTable, readLocale, sections } from './guide-fixture.ts'

function assertExplicitDecisions(section: NeutralSection) {
  const decisions = new Set(section.nodes.filter((item) => item.kind === 'condition').map((item) => item.id))
  const seen = new Set<string>()
  for (const edge of section.edges) {
    if (!isDrawnEdge(edge) || decisions.has(edge.from) || liveChoices.has(edge.from)) continue
    assert.ok(!seen.has(edge.from), `${edge.from} needs a condition or live choice before splitting`)
    seen.add(edge.from)
  }
}

function chapterLayout(name: string) {
  const file = 'sections/' + name + '.json'
  const neutral: NeutralSection = guide.sections.get(file.slice('sections/'.length, -5))!
  const { values } = readLocale('zh', file)
  const { section, attribution } = presentChapter(localizeSection(neutral, values), eventMarks)
  return computeLayout(section, { attribution })
}

test('only conditions and live choices can split the drawn flow', () => {
  for (const section of sections) assertExplicitDecisions(section)
})

test('condition results retain branch styling unless they award a Light Orb', () => {
  const file = 'sections/public/apr-14.json'
  const neutral = guide.sections.get(file.slice('sections/'.length, -5))!
  const { values } = readLocale('zh', file)
  const section = localizeSection(neutral, values, { choices: liveChoiceNodes(menuTable) })
  const kinds = displayKinds(section)
  for (const id of ['apr14_0060', 'apr14_0070']) assert.equal(kinds.get(id), 'condition_branch')
  section.nodes.find((item) => item.id === 'apr14_0060')!.optionStyle = 'orb'
  assert.equal(displayKinds(section).get('apr14_0060'), 'orb')
})

test('card measurement reserves wrapping space for title icons', () => {
  const section: NeutralSection = guide.sections.get('tomoyo')!
  const choices = liveChoiceNodes(menuTable)
  const { values } = readLocale('zh', 'sections/tomoyo.json')
  const localized = localizeSection(section, values, { choices, liveMenuIds: [...liveChoices] })
  const { nodes } = localized
  const kinds = displayKinds(localized)
  for (const id of ['tomoyo_0760', 'tomoyo_0720']) {
    const item = nodes.find((n) => n.id === id)!
    assert.equal(kinds.get(id), 'event')
    const content = cardSlots(localized, item, buildOptionAttribution(localized, eventMarks))
    assert.equal(content.hasIcon, true)
  }
  const card = { title: '字'.repeat(13), badges: [], actions: [] }
  assert.equal(measureCardHeight(card), 39)
  assert.ok(measureCardHeight({ ...card, hasIcon: true }) > measureCardHeight(card))
})

test('orb spending is an automatic event and never an award or a player choice', () => {
  const section: NeutralSection = guide.sections.get('nagisa')!
  const { values } = readLocale('zh', 'sections/nagisa.json')
  const { nodes } = localizeSection(section, values, { choices: liveChoiceNodes(menuTable) })
  for (const id of ['nagisa_1330', 'nagisa_1360']) {
    assert.equal(nodes.find((item) => item.id === id)?.optionStyle, 'event')
  }
})

test('canonical chapters preserve reading order, menu grouping, notes, and compact card port bounds', () => {
  for (const neutral of sections) {
    const file = neutral.sectionId + '.json'
    const { values } = readLocale('zh', 'sections/' + file)
    const localized = localizeSection(neutral, values)

    const compact = computeLayout(localized, {
      cardWidth: MIN_CARD_W,
      attribution: buildOptionAttribution(localized, eventMarks),
    })
    for (const { id, from, to, points } of compact.edges) {
      const start = points[0].x - compact.nodes[from].x
      const end = points.at(-1)!.x - compact.nodes[to].x
      assert.ok(start >= 2 && start <= MIN_CARD_W - 2, id)
      assert.ok(end >= 2 && end <= MIN_CARD_W - 2, id)
    }

    const { section, reading, attribution } = presentChapter(localized, eventMarks)
    const { nodes } = computeLayout(section, { attribution })
    const notes = section.nodes.filter(
      (n) => nodes[n.id] && hasRemainingCommentBody(n, attribution.pathGroupsByParent.get(n.id) ?? []),
    )
    const ordered = reading.filter((n) => hasRemainingCommentBody(n, attribution.pathGroupsByParent.get(n.id) ?? []))
    assert.deepEqual(ordered.map((n) => n.id).sort(), notes.map((n) => n.id).sort(), file)
    const ids = reading.map((item) => item.id)
    assert.deepEqual([...ids].sort(), Object.keys(nodes).sort(), file)
    for (const { from, to } of section.edges.filter(isDrawnEdge)) {
      if (nodes[from] && nodes[to]) assert.ok(ids.indexOf(from) < ids.indexOf(to), from + ' before ' + to)
    }
    for (const id of ids.filter((item) => liveChoices.has(item))) {
      const options = section.edges
        .filter((e) => e.from === id && isDrawnEdge(e))
        .map((e) => e.to)
        .filter((to) => nodes[to] && section.nodes.find((n) => n.id === to)?.kind === 'option')
        .sort((a, b) => nodes[a].x - nodes[b].x)
      const start = ids.indexOf(id) + 1
      assert.deepEqual(ids.slice(start, start + options.length), options, id)
    }
  }
})

test('single-choice events move to children without leaving paths or empty notes', () => {
  for (const [day, parent, child] of [
    ['19', 'apr19_0120', 'apr19_0150'],
    ['24', 'apr24_0780', 'apr24_0790'],
  ]) {
    const file = 'sections/public/apr-' + day + '.json'
    const neutral = guide.sections.get(file.slice('sections/'.length, -5))!
    const { values } = readLocale('zh', file)
    const { reading, attribution } = presentChapter(
      localizeSection(neutral, values, { ...commentContext('zh'), eventMarks }),
      eventMarks,
    )
    assert.equal(attribution.pathGroupsByParent.has(parent), false)
    assert.ok(attribution.eventMarksByNode.get(child)?.length)
    const note = attribution.attributedGroupsByNode.get(child)?.[0]
    assert.ok(note?.eventNote)
    assert.ok(
      note.eventNoteSegments?.some(
        (s) =>
          s.kind === 'ref' && s.ref.kind === 'node' && s.ref.nodeId === (day === '19' ? 'apr18_0560' : 'apr21_0300'),
      ),
    )
    assert.equal(
      hasRemainingCommentBody(
        reading.find((n) => n.id === parent)!,
        [],
      ),
      day === '24',
    )
  }
})

test('reusing chart order preserves all card and edge coordinates across save marker and width changes', () => {
  const { values } = readLocale('zh', 'sections/fuuko.json')
  const { section, attribution } = presentChapter(localizeSection(guide.sections.get('fuuko')!, values), eventMarks)
  const place = prepareLayout(section)
  const initial = place({ attribution })
  const menu = 'fuuko_1450'
  const cardHeights = new Map(Object.values(initial.nodes).map((item) => [item.id, item.height]))
  const original = cardHeights.get(menu)!
  cardHeights.set(menu, original + 27)
  for (const cardWidth of [undefined, MIN_CARD_W, undefined]) {
    const options = { attribution, cardWidth, cardHeights }
    const updated = place(options)
    assert.deepEqual(updated, computeLayout(section, options))
    const outgoing = updated.edges.find((edge) => edge.from === menu)!
    assert.equal(outgoing.points[0].y, updated.nodes[menu].y + original + 27)
  }
  cardHeights.set(menu, original)
  assert.deepEqual(place({ attribution, cardHeights }), initial)
})

test('After Story merges stay between their parents when they fork again', () => {
  const { nodes, edges } = chapterLayout('after-story')
  for (const id of ['after_story_1330', 'after_story_1770', 'after_story_1831']) {
    const parents = edges.filter((e) => e.to === id).map((e) => nodes[e.from].x)
    assert.ok(nodes[id].x >= Math.min(...parents) && nodes[id].x <= Math.max(...parents), id)
  }
})

test('Fuko singleton rows without bypasses share a vertical spine', () => {
  const { nodes, edges, layers } = chapterLayout('fuuko')
  const cuts = layers.filter(
    ({ layer, ids }) =>
      ids.length === 1 && !edges.some((e) => nodes[e.from].layer < layer && nodes[e.to].layer > layer),
  )
  assert.ok(cuts.length > 1)
  assert.equal(new Set(cuts.map(({ ids }) => nodes[ids[0]].x)).size, 1)
})
