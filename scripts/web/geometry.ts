import type { Pt, RoutedEdge, SlotBounds } from '../../packages/web/src/layout.ts'

type Edge = Omit<RoutedEdge, 'kind'>
type Box = Pt & { width: number; height: number }
type Card = Box & { id: string; slots: SlotBounds[] }

// Measured per chapter in all three locales. Unlisted chapters have zero crossings.
const ceilings: Record<string, number> = {
  'after-story': 1,
  fuuko: 12,
  nagisa: 1,
  sunohara: 1,
  yukine: 3,
  'public/apr-20': 1,
  'public/apr-22': 1,
  'public/apr-24': 1,
  'public/apr-25': 1,
}

type Segment = {
  edge: string
  from: string
  to: string
  orient: 'h' | 'v'
  fixed: number
  lo: number
  hi: number
}

export function segmentsOf(layout: { edges: Edge[] }): Segment[] {
  const out: Segment[] = []
  for (const route of layout.edges) {
    for (let index = 1; index < route.points.length; index += 1) {
      const a = route.points[index - 1]
      const b = route.points[index]
      const info = { edge: route.id, from: route.from, to: route.to }
      if (Math.abs(a.y - b.y) < 0.01) {
        out.push({ ...info, orient: 'h', fixed: a.y, lo: Math.min(a.x, b.x), hi: Math.max(a.x, b.x) })
      } else if (Math.abs(a.x - b.x) < 0.01) {
        out.push({ ...info, orient: 'v', fixed: a.x, lo: Math.min(a.y, b.y), hi: Math.max(a.y, b.y) })
      }
    }
  }
  return out
}

// A bend touching the middle of another wire is still an intersection.
// Only discard a point that is a vertex of both segments.
export function crossing(a: Segment, b: Segment) {
  if (a.edge === b.edge || a.orient === b.orient) return
  if (b.fixed < a.lo || b.fixed > a.hi || a.fixed < b.lo || a.fixed > b.hi) return
  if ((b.fixed === a.lo || b.fixed === a.hi) && (a.fixed === b.lo || a.fixed === b.hi)) return
  return a.from === b.from || a.to === b.to ? 'port-crossing' : 'crossing'
}

function intersectSegment(a: Pt, b: Pt, card: Box): boolean {
  const left = Math.min(a.x, b.x)
  const right = Math.max(a.x, b.x)
  const top = Math.min(a.y, b.y)
  const bottom = Math.max(a.y, b.y)
  const inset = 1.2
  return (
    left < card.x + card.width - inset &&
    right > card.x + inset &&
    top < card.y + card.height - inset &&
    bottom > card.y + inset
  )
}

function overlaps(a: Box, b: Box) {
  return (
    a.x < b.x + b.width - 0.5 && a.x + a.width > b.x + 0.5 && a.y < b.y + b.height - 0.5 && a.y + a.height > b.y + 0.5
  )
}

// Cards and wires use canvas coordinates. Slots are relative to their own card.
export function auditGeometry(section: string, cards: Card[], edges: Edge[], endpointTolerance = 0.01) {
  const issues: { kind: string; detail: string }[] = []
  const fail = (kind: string, detail: string) => issues.push({ kind, detail })
  const byId = new Map(cards.map((card) => [card.id, card]))
  for (const [index, card] of cards.entries()) {
    for (let j = 0; j < index; j++) {
      if (overlaps(card, cards[j])) fail('card-overlap', card.id + ' overlaps ' + cards[j].id)
    }
    for (const [i, slot] of card.slots.entries()) {
      if (
        ![slot.x, slot.y, slot.width, slot.height].every(Number.isFinite) ||
        slot.width <= 0 ||
        slot.height <= 0 ||
        slot.x < -0.5 ||
        slot.y < -0.5 ||
        slot.x + slot.width > card.width + 0.5 ||
        slot.y + slot.height > card.height + 0.5
      ) {
        fail('slot-bounds', card.id + ' ' + slot.kind + ' ' + i)
      }
      for (let j = 0; j < i; j++) {
        if (overlaps(slot, card.slots[j])) fail('slot-overlap', card.id + ' ' + slot.kind + ' ' + i + ' overlaps ' + j)
      }
    }
  }

  for (const route of edges) {
    const from = byId.get(route.from)
    const to = byId.get(route.to)
    if (
      !from ||
      !to ||
      route.points.length < 2 ||
      route.points.some((p) => !Number.isFinite(p.x) || !Number.isFinite(p.y))
    ) {
      fail('invalid-edge', route.id)
      continue
    }
    const start = route.points[0]
    const end = route.points[route.points.length - 1]
    for (let index = 1; index < route.points.length; index += 1) {
      const a = route.points[index - 1]
      const b = route.points[index]
      if (Math.abs(a.x - b.x) > 0.01 && Math.abs(a.y - b.y) > 0.01)
        fail('edge-shape', `${route.id} has a diagonal segment`)
      for (const card of cards) {
        if (card.id === route.from || card.id === route.to) continue
        if (intersectSegment(a, b, card)) fail('edge-through-card', `${route.id} segment ${index} crosses ${card.id}`)
      }
    }
    if (
      Math.abs(start.y - (from.y + from.height)) > endpointTolerance ||
      start.x < from.x + 1.5 ||
      start.x > from.x + from.width - 1.5
    )
      fail('endpoint', `${route.id} does not start on ${route.from} bottom edge`)
    if (Math.abs(end.y - to.y) > endpointTolerance || end.x < to.x + 1.5 || end.x > to.x + to.width - 1.5)
      fail('endpoint', `${route.id} does not end on ${route.to} top edge`)
  }

  let crossings = 0
  const segments = segmentsOf({ edges })
  for (let i = 0; i < segments.length; i += 1) {
    for (let j = i + 1; j < segments.length; j += 1) {
      const a = segments[i]
      const b = segments[j]
      if (a.edge === b.edge) continue
      if (a.orient !== b.orient) {
        const kind = crossing(a, b)
        if (kind) {
          crossings++
          if (kind === 'port-crossing') {
            fail(kind, `${a.edge} crosses ${b.edge}`)
          }
        }
        continue
      }
      if (Math.abs(a.fixed - b.fixed) > 0.6) continue
      const overlap = Math.min(a.hi, b.hi) - Math.max(a.lo, b.lo)
      if (overlap <= 1) continue
      if (a.orient === 'v' && (a.from === b.from || a.to === b.to)) continue
      fail(
        'false-merge',
        `edges ${a.edge} and ${b.edge} overlap on ${a.orient === 'v' ? 'x' : 'y'}=${a.fixed.toFixed(1)} for ${overlap.toFixed(1)}px`,
      )
    }
  }

  const limit = ceilings[section] ?? 0
  if (crossings > limit) fail('crossing-count', section + ': ' + crossings + ' crossings exceed ' + limit)
  return { issues, crossings }
}
