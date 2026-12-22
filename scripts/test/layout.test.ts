import { buildOptionAttribution } from '@clannad/core/option-events'
import type { GraphNode, Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import {
  CARD_W,
  computeLayout,
  MIN_CARD_W,
  MIN_LAYER_GAP,
  prepareLayout,
  TRACK_PAD,
} from '../../packages/web/src/layout.ts'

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

test('selection-parent menu choices keep their declared left-to-right order', () => {
  // Menu m has ordered choices c1, c2, c3. Even when downstream edges from a
  // second non-selection parent p pull c3 left and c1 right, menu locks keep
  // c1 < c2 < c3.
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
  // Condition branches b1, b2 are unlocked and should swap to untangle crossings
  // to locked menu choices below, avoiding high-weight shared-endpoint crossings.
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
  // Locked menu children preserve x1 < x2; unlocked b2 moves left of b1 so
  // b2 -> x1 and b1 -> x2 do not cross.
  assert.ok(layout.nodes.x1.x < layout.nodes.x2.x)
  assert.ok(layout.nodes.b2.x < layout.nodes.b1.x)
})

test('multi-gap bypass routing moves long rail and 1-to-1 extended chain as a unit', () => {
  // Long edge from e0 -> sink spans multiple intervening rows, with a 1-to-1
  // non-selection parent chain (root -> e0 -> sink) that exercises bypass extend
  // and multi-gap 2D prefix-sum DP.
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

test('multi-gap bypasses with menu locks preserve choice order and produce deterministic geometry', () => {
  // Menu m locks c1 < c2 < c3 while two long bypasses (c1 -> sink and c3 -> sink)
  // traverse three intervening layers (exercising start, middle, and end DP gaps).
  const section = makeSection(
    [
      node('root', 'event'),
      node('m', 'selection'),
      node('c1', 'option'),
      node('c2', 'option'),
      node('c3', 'option'),
      node('a1', 'event'),
      node('b1', 'event'),
      node('a2', 'event'),
      node('b2', 'event'),
      node('a3', 'event'),
      node('b3', 'event'),
      node('sink', 'event'),
    ],
    [
      ['root', 'm'],
      ['m', 'c1'],
      ['m', 'c2'],
      ['m', 'c3'],
      ['c1', 'a1'],
      ['c2', 'a1'],
      ['c2', 'b1'],
      ['c3', 'b1'],
      ['a1', 'a2'],
      ['b1', 'b2'],
      ['a2', 'a3'],
      ['b2', 'b3'],
      ['a3', 'sink'],
      ['b3', 'sink'],
      ['c1', 'sink'],
      ['c3', 'sink'],
    ],
  )
  const attribution = buildOptionAttribution(section, [])
  const first = computeLayout(section, { attribution })
  const second = prepareLayout(section)({ attribution })
  assert.deepStrictEqual(second, first)
  assert.ok(first.nodes.c1.x < first.nodes.c2.x, 'c1 should stay left of c2')
  assert.ok(first.nodes.c2.x < first.nodes.c3.x, 'c2 should stay left of c3')
  for (const [from, to] of [
    ['c1', 'sink'],
    ['c3', 'sink'],
  ]) {
    const edge = first.edges.find((e) => e.from === from && e.to === to)
    assert.ok(edge, `expected routed bypass edge ${from} -> ${to}`)
    assert.ok(edge.points.length >= 2)
    for (const pt of edge.points) assert.ok(Number.isFinite(pt.x) && Number.isFinite(pt.y))
  }
})

test('narrow-width compact clearance anchors wide rows, preserves rail clearance, and does not mutate prepared order', () => {
  const section = makeSection(
    [
      node('root', 'selection'),
      node('c1', 'option'),
      node('c2', 'option'),
      node('c3', 'option'),
      node('m1', 'event'),
      node('m2', 'event'),
      node('m3', 'event'),
      node('sink', 'event'),
    ],
    [
      ['root', 'c1'],
      ['root', 'c2'],
      ['root', 'c3'],
      ['c1', 'm1'],
      ['c2', 'm2'],
      ['c3', 'm3'],
      ['m1', 'sink'],
      ['m2', 'sink'],
      ['m3', 'sink'],
      ['c1', 'sink'],
      ['c2', 'sink'],
    ],
  )
  const attribution = buildOptionAttribution(section, [])
  const prepared = prepareLayout(section)
  const standardBefore = prepared({ attribution, cardWidth: CARD_W, compactHeight: 0 })
  const narrowFirst = prepared({ attribution, cardWidth: MIN_CARD_W, compactHeight: 400 })
  const narrowSecond = computeLayout(section, { attribution, cardWidth: MIN_CARD_W, compactHeight: 400 })
  const standardAfter = prepared({ attribution, cardWidth: CARD_W, compactHeight: 0 })

  // Deterministic narrow layout and immutable shared ordering across viewports.
  assert.deepStrictEqual(narrowSecond, narrowFirst)
  assert.deepStrictEqual(standardAfter, standardBefore)

  // Compact wide rows have no overlapping cards and keep narrower vertical gaps than standard mode.
  for (const row of [
    ['c1', 'c2', 'c3'],
    ['m1', 'm2', 'm3'],
  ]) {
    const cards = row.map((id) => narrowFirst.nodes[id]).sort((a, b) => a.x - b.x)
    for (let i = 1; i < cards.length; i++) {
      assert.ok(cards[i].x >= cards[i - 1].x + cards[i - 1].width, `row ${row.join(',')} should not overlap`)
    }
  }
  const narrowGap = narrowFirst.nodes.c1.y - (narrowFirst.nodes.root.y + narrowFirst.nodes.root.height)
  const standardGap = standardBefore.nodes.c1.y - (standardBefore.nodes.root.y + standardBefore.nodes.root.height)
  assert.ok(narrowGap >= TRACK_PAD * 2 && narrowGap < MIN_LAYER_GAP, `expected compact gap, got ${narrowGap}`)
  assert.ok(standardGap >= MIN_LAYER_GAP, `expected standard gap >= ${MIN_LAYER_GAP}, got ${standardGap}`)

  // Symmetric 16px horizontal inset holds in narrow compact mode.
  const allX = [
    ...Object.values(narrowFirst.nodes).flatMap((n) => [n.x, n.x + n.width]),
    ...narrowFirst.edges.flatMap((e) => e.points.map((p) => p.x)),
  ]
  assert.ok(Math.abs(Math.min(...allX) - 16) < 0.5)
  assert.ok(narrowFirst.width - Math.max(...allX) >= 15.99 && narrowFirst.width - Math.max(...allX) <= 17.01)
})
