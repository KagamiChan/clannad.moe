import { buildOptionAttribution, hasRemainingCommentBody } from '@clannad/core/option-events'
import { isDrawnEdge } from '@clannad/core/menu-table'
import type { GraphNode, NeutralSection, Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { cardSlots } from '../../packages/web/src/card-slots.ts'
import { computeLayout, measureCardHeight, MIN_CARD_W, prepareLayout } from '../../packages/web/src/layout.ts'
import { liveChoiceNodes, localizeSection } from '../../packages/web/src/localize-guide.ts'
import { displayKinds, presentChapter } from '../../packages/web/src/presentation.ts'
import { auditGeometry, crossing } from '../web/geometry.ts'
import { eventMarks, guide, liveChoices, menuTable, readLocale, sections } from './guide-fixture.ts'

function node(id: string, kind = 'option', text = id): GraphNode {
  return { id, kind, text, routeBadges: [], jumps: [] }
}

function makeSection(nodes: GraphNode[], edges: [string, string][]): Section {
  return {
    sectionId: 'test',
    route: 'test',
    title: 'Test',
    subtitle: '',
    nodes,
    edges: edges.map(([from, to]) => ({ id: `${from}--${to}`, from, to, source: 'direct' })),
    subgraphs: [],
  }
}

function layoutOf(section: Section) {
  return computeLayout(section, { attribution: buildOptionAttribution(section, []) })
}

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

test('selection-parent menu choices keep their declared left-to-right order', () => {
  const section = makeSection(
    [
      node('root', 'event'),
      node('m', 'selection'),
      node('p', 'condition'),
      node('c1', 'option'),
      node('c2', 'option'),
      node('c3', 'option'),
      node('t1', 'event'),
      node('t2', 'event'),
      node('t3', 'event'),
    ],
    [
      ['root', 'm'],
      ['root', 'p'],
      ['m', 'c1'],
      ['m', 'c2'],
      ['m', 'c3'],
      ['p', 'c3'],
      ['c1', 't3'],
      ['c2', 't2'],
      ['c3', 't1'],
    ],
  )
  const layout = layoutOf(section)
  assert.ok(layout.nodes.c1.x < layout.nodes.c2.x, 'c1 should stay left of c2')
  assert.ok(layout.nodes.c2.x < layout.nodes.c3.x, 'c2 should stay left of c3')
})

test('non-selection branches swap to eliminate crossings while shared-endpoint crossings dominate', () => {
  const section = makeSection(
    [
      node('top', 'condition'),
      node('b1', 'option'),
      node('b2', 'option'),
      node('m', 'selection'),
      node('x1', 'option'),
      node('x2', 'option'),
    ],
    [
      ['top', 'b1'],
      ['top', 'b2'],
      ['b1', 'm'],
      ['b2', 'm'],
      ['m', 'x1'],
      ['m', 'x2'],
      ['b1', 'x2'],
      ['b2', 'x1'],
    ],
  )
  const layout = layoutOf(section)
  assert.ok(layout.nodes.x1.x < layout.nodes.x2.x)
  assert.ok(layout.nodes.b2.x < layout.nodes.b1.x)
})

test('multi-gap bypass routing moves long rail and 1-to-1 extended chain as a unit', () => {
  const section = makeSection(
    [
      node('root', 'condition'),
      node('left', 'option'),
      node('e0', 'option'),
      node('m1', 'event'),
      node('m2', 'event'),
      node('m3', 'event'),
      node('m4', 'event'),
      node('sink', 'event'),
    ],
    [
      ['root', 'left'],
      ['root', 'e0'],
      ['left', 'm1'],
      ['m1', 'm2'],
      ['m2', 'm3'],
      ['m3', 'm4'],
      ['m4', 'sink'],
      ['e0', 'sink'],
    ],
  )
  const layout = layoutOf(section)
  const bypassEdge = layout.edges.find((e) => e.from === 'e0' && e.to === 'sink')
  assert.ok(bypassEdge, 'bypass edge should be routed')
  assert.ok(bypassEdge.points.length >= 2)
  for (const placed of Object.values(layout.nodes)) {
    assert.ok(Number.isFinite(placed.x) && Number.isFinite(placed.y))
  }
})

test('prepareLayout and computeLayout are deterministic across repeated calls', () => {
  const section = makeSection(
    [
      node('s', 'selection'),
      node('a', 'option'),
      node('b', 'option'),
      node('c', 'event'),
      node('d', 'event'),
      node('e', 'event'),
    ],
    [
      ['s', 'a'],
      ['s', 'b'],
      ['a', 'c'],
      ['b', 'd'],
      ['c', 'e'],
      ['d', 'e'],
      ['a', 'e'],
    ],
  )
  const attribution = buildOptionAttribution(section, [])
  const first = prepareLayout(section)({ attribution })
  const second = computeLayout(section, { attribution })
  assert.deepStrictEqual(second, first)
})

test('only conditions and live choices can split the drawn flow', () => {
  for (const section of sections) assertExplicitDecisions(section)
})

test('a restored second wire from a date card is rejected', () => {
  const section: NeutralSection = structuredClone(guide.sections.get('public/apr-23')!)
  section.edges.push({ id: 'apr23_0010--apr23_0080', from: 'apr23_0010', to: 'apr23_0080', source: 'restored' })
  assert.throws(() => assertExplicitDecisions(section), /apr23_0010 needs a condition/)
})

test('geometry rejects escaped or overlapping slots, detached endpoints and unrelated wires', () => {
  const badge = { kind: 'badge' as const, x: 1, y: 1, width: 8, height: 5 }
  const card = { id: 'a', x: 0, y: 0, width: 20, height: 10, slots: [badge] }
  const target = { ...card, id: 'b', y: 40 }
  const wire = {
    id: 'ab',
    from: 'a',
    to: 'b',
    points: [
      { x: 10, y: 10 },
      { x: 10, y: 40 },
    ],
  }
  const other = { ...card, id: 'c', y: 15 }
  const kinds = (cards: Parameters<typeof auditGeometry>[1], edges = [wire]) =>
    auditGeometry('test', cards, edges).issues.map((issue) => issue.kind)
  assert.deepEqual(kinds([card, target]), [])
  assert.deepEqual(kinds([{ ...card, slots: [badge, { ...badge, kind: 'pill', x: 7, width: 14 }] }, target]), [
    'slot-bounds',
    'slot-overlap',
  ])
  assert.deepEqual(kinds([card, other, target]), ['edge-through-card'])
  assert.deepEqual(kinds([card, { ...target, y: 41 }]), ['endpoint'])
  const second = { ...wire, id: 'cd', from: 'c', to: 'd' }
  const errors = kinds([card, target, other, { ...target, id: 'd' }], [wire, second])
  assert.ok(errors.includes('false-merge'))
  assert.ok(errors.includes('card-overlap'))
  const across = {
    ...second,
    points: [
      { x: 0, y: 20 },
      { x: 20, y: 20 },
    ],
  }
  assert.ok(kinds([card, target, other, { ...target, id: 'd' }], [wire, across]).includes('crossing-count'))
})

test('crossed ports are rejected even for wires sharing a source or target', () => {
  const h = { edge: 'a', from: 'start', to: 'end', orient: 'h' as const, fixed: 5, lo: 0, hi: 10 }
  const v = { ...h, edge: 'b', from: 'other', to: 'next', orient: 'v' as const }
  assert.equal(crossing(h, v), 'crossing')
  assert.equal(crossing(h, { ...v, from: h.from }), 'port-crossing')
  assert.equal(crossing(h, { ...v, to: h.to }), 'port-crossing')
  assert.equal(crossing(h, { ...v, fixed: h.lo }), 'crossing')
  assert.equal(crossing(h, { ...v, fixed: h.lo, lo: h.fixed }), undefined)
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

test('chapter reading keeps menus together, respects joins and includes every note once', () => {
  for (const neutral of sections) {
    const file = neutral.sectionId + '.json'
    const { values } = readLocale('zh', 'sections/' + file)
    const { section, reading, attribution } = presentChapter(localizeSection(neutral, values), eventMarks)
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
      localizeSection(neutral, values, {
        eventMarks,
        optionLinks: guide.manifest.assets!.optionLinks,
        nodeIndex: new Map(Object.entries(guide.buildNodeIndex('zh'))),
        core: guide.chunkValues('zh', 'core'),
      }),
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

test('compact card ports stay inside both endpoints even at wide joins', () => {
  for (const section of sections) {
    const { values } = readLocale('zh', 'sections/' + section.sectionId + '.json')
    const localized = localizeSection(section, values)
    const { nodes, edges } = computeLayout(localized, {
      cardWidth: MIN_CARD_W,
      attribution: buildOptionAttribution(localized, eventMarks),
    })
    for (const { id, from, to, points } of edges) {
      const start = points[0].x - nodes[from].x
      const end = points.at(-1)!.x - nodes[to].x
      assert.ok(start >= 2 && start <= MIN_CARD_W - 2, id)
      assert.ok(end >= 2 && end <= MIN_CARD_W - 2, id)
    }
  }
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

test('layout contracts a hidden chain and preserves visible branches', () => {
  const ids = ['start', 'hidden1', 'hidden2', 'left', 'right']
  const section: Section = {
    sectionId: 'test',
    route: 'test',
    title: '',
    subtitle: '',
    subgraphs: [],
    nodes: ids.map((id) => ({
      id,
      kind: 'option',
      text: id,
      jumps: [],
      routeBadges: [],
      visibility: id.startsWith('hidden') ? 'hidden' : undefined,
    })),
    edges: [
      ['start', 'hidden1'],
      ['hidden1', 'hidden2'],
      ['hidden2', 'left'],
      ['hidden1', 'right'],
      ['start', 'right'],
    ].map(([from, to]) => ({
      id: from + '--' + to,
      from,
      to,
      source: 'direct',
    })),
  }
  const layout = computeLayout(section, { attribution: buildOptionAttribution(section, []) })
  assert.deepEqual(Object.keys(layout.nodes).sort(), ['left', 'right', 'start'])
  assert.deepEqual(layout.edges.map((edge) => edge.id).sort(), ['start--left', 'start--right'])
})
