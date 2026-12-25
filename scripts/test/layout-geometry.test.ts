import { buildOptionAttribution } from '@clannad/core/option-events'
import type { GraphNode, Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { computeLayout, prepareLayout } from '../../packages/web/src/layout.ts'
import { auditGeometry, crossing } from '../web/geometry.ts'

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
