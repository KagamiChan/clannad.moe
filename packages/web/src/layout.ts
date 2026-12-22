import { isDrawnEdge } from '@clannad/core/menu-table'
import { cardSlots } from './card-slots.ts'
import type { OptionAttribution } from '@clannad/core/option-events'
import type { GraphNode, Section } from '@clannad/core/types'

export type Pt = { x: number; y: number }

/**
 * Deterministic grid-DAG layout for the guidebook chart.
 *
 * Chart geometry:
 * - Cards live on a fixed column pitch (CARD_W + CARD_GAP_X).  The 28px gutter
 *   between every pair of columns is therefore a card-free vertical rail, which
 *   lets multi-layer edges bypass intermediate layers without touching cards.
 * - Every layer is a band whose height is the tallest card in that layer.  All
 *   horizontal routing happens in the gap between bands, on interval-coloured
 *   tracks, so unrelated bus segments never visually merge.
 * - Menu order is fixed. Other branches and virtual rail vertices are
 *   ordered together to minimize crossings.
 */

export const CARD_W = 224
export const MIN_CARD_W = 116
export const CARD_PAD_X = 13
export const CARD_GAP_X = 28
export const MIN_LAYER_GAP = 56
export const TRACK_PAD = 14
export const TRACK_STEP = 9
export const COMPONENT_GAP = 72
export const CORNER_RADIUS = 6
export const SHELF_WIDTH = 2200

function columnPitch(width: number) {
  return Math.ceil((width + CARD_GAP_X) / 16) * 16
}

// Round down to a whole grid step so the next column does not push
// the requested row back out of the viewport.
export function fitCardWidth(available: number, right: number) {
  if (right <= available) return CARD_W
  const pitch = Math.floor((columnPitch(CARD_W) * available) / right / 16) * 16
  return Math.max(MIN_CARD_W, pitch - CARD_GAP_X)
}

export type TextMeasure = (text: string, fontPx: number, weight: number) => number

export interface CardContent {
  hasIcon?: boolean
  title: string
  badges: { label: string; kind: 'enter' | 'exit' | 'untrigger' | 'event' | 'count' }[]
  actions: { label: string }[]
}

export type LayoutOptions = {
  cardWidth?: number
  componentGap?: number
  compactHeight?: number
  cardHeights?: ReadonlyMap<string, number>
  measureText?: TextMeasure
} & ({ attribution: OptionAttribution } | { contentOf: (node: GraphNode) => CardContent })

export interface PlacedNode {
  id: string
  x: number
  y: number
  width: number
  height: number
  layer: number
  slot: number
  component: number
  order: number
}

export interface RoutedEdge {
  id: string
  from: string
  to: string
  kind: 'flow'
  points: Pt[]
}

export interface LayoutResult {
  width: number
  height: number
  nodes: Record<string, PlacedNode>
  edges: RoutedEdge[]
  layers: { layer: number; component: number; ids: string[] }[]
  components: { x: number; y: number; width: number; height: number; ids: string[] }[]
  stats: {
    nodeCount: number
    edgeCount: number
    componentCount: number
    layerCount: number
    trackCount: number
  }
}

/* ------------------------------------------------------------------ *
 * Text measurement / card height
 * ------------------------------------------------------------------ */

const WIDE_RE = /[\u1100-\u115f\u2e80-\ua4cf\uac00-\ud7a3\uf900-\ufaff\ufe10-\ufe19\ufe30-\ufe6f\uff00-\uffef]/

function isWide(ch: string): boolean {
  return WIDE_RE.test(ch)
}

function charWidth(ch: string, fontPx: number, weight: number): number {
  if (ch === '\t') return fontPx * 2
  if (ch === ' ') return fontPx * 0.28
  if (isWide(ch)) return fontPx
  if ('iljtfrI.,:;!|\\\'"`()[]{}'.includes(ch)) return fontPx * 0.3
  if ('WM@%&mw'.includes(ch)) return fontPx * (weight >= 600 ? 0.9 : 0.84)
  if (ch >= 'A' && ch <= 'Z') return fontPx * 0.68
  if (ch >= '0' && ch <= '9') return fontPx * 0.58
  return fontPx * (weight >= 600 ? 0.57 : 0.54)
}

/** Deterministic estimate for SSR and geometry checks before the browser measures each card. */
export function fallbackMeasure(text: string, fontPx: number, weight = 400): number {
  let width = 0
  for (const ch of text) width += charWidth(ch, fontPx, weight)
  return width
}

function tokenize(text: string): string[] {
  const tokens: string[] = []
  let buffer = ''
  for (const ch of text) {
    if (isWide(ch) || /\s/.test(ch) || '，。！？；：、（）【】「」『』…—·'.includes(ch)) {
      if (buffer) {
        tokens.push(buffer)
        buffer = ''
      }
      tokens.push(ch)
    } else buffer += ch
  }
  if (buffer) tokens.push(buffer)
  return tokens
}

export function measureLines(
  text: string,
  fontPx: number,
  maxWidth: number,
  measure: TextMeasure = fallbackMeasure,
  weight = 400,
): string[] {
  const source = text ?? ''
  const out: string[] = []
  for (const paragraph of source.split(/\r?\n/)) {
    if (!paragraph) {
      out.push('')
      continue
    }
    let line = ''
    let width = 0
    const push = () => {
      out.push(line)
      line = ''
      width = 0
    }
    for (const token of tokenize(paragraph)) {
      const tokenWidth = measure(token, fontPx, weight)
      if (width + tokenWidth <= maxWidth + 0.01) {
        line += token
        width += tokenWidth
        continue
      }
      if (!token.trim()) {
        if (line) push()
        continue
      }
      if (line) push()
      if (tokenWidth <= maxWidth + 0.01) {
        line = token
        width = tokenWidth
        continue
      }
      for (const ch of token) {
        const chWidth = measure(ch, fontPx, weight)
        if (line && width + chWidth > maxWidth + 0.01) push()
        line += ch
        width += chWidth
      }
    }
    out.push(line)
  }
  return out.length ? out : ['']
}

export type SlotBounds = Pt & { width: number; height: number; kind: 'badge' | 'pill' }

/** Card height in CSS pixels. Kept in sync with the chart's card markup and
 *  the chart stylesheet. */
export function measureCardHeight(
  content: CardContent,
  options: { width?: number; measureText?: TextMeasure; slots?: SlotBounds[] } = {},
): number {
  const width = options.width ?? CARD_W
  const measure = options.measureText ?? fallbackMeasure
  const inner = width - CARD_PAD_X * 2 // 12px padding and a 1px border per side

  const titleInner = Math.max(80, inner - (content.hasIcon ? 19 : 0)) // room for micro kind icon / exit arrow
  const titleLines = Math.max(1, measureLines(content.title ?? '', 14, titleInner, measure, 600).length)
  // Two borders, 9px vertical padding and a 14px title with line-height 1.38.
  let height = 20 + titleLines * 14 * 1.38
  // Compact badges keep 14px total optical padding (6 + 8), plus icon, gap and borders.
  const chrome = { enter: 30, exit: 30, untrigger: 28, event: 33, count: 14 }
  let rowWidth = 0
  let rowHeight = 0
  for (const { label, kind } of content.badges) {
    const rawWidth = measure(label, 11, 500) + chrome[kind]
    const lines = rawWidth > inner ? measureLines(label, 11, inner - chrome[kind], measure, 500).length : 1
    if (rowWidth && rowWidth + 4 + rawWidth > inner) {
      height += rowHeight + 4
      rowHeight = rowWidth = 0
    }
    const lineHeight = kind === 'event' || kind === 'count' ? 1.35 : 1.25
    const badgeHeight = 4 + lines * 11 * lineHeight
    options.slots?.push({
      kind: 'badge',
      x: CARD_PAD_X + rowWidth + (rowWidth ? 4 : 0),
      y: height - 10 + 5,
      width: Math.min(inner, rawWidth),
      height: badgeHeight,
    })
    rowHeight = Math.max(rowHeight, badgeHeight)
    rowWidth += (rowWidth ? 4 : 0) + Math.min(inner, rawWidth)
  }
  if (rowHeight) height += 5 + rowHeight

  // Each action (including the save marker) has an 11px icon, 4px gap, 16px optical padding (6 + 10) and two borders.
  rowWidth = 0
  for (const action of content.actions) {
    const actionWidth = Math.min(inner, measure(action.label, 11, 500) + 33)
    if (!rowWidth || rowWidth + 5 + actionWidth > inner) {
      height += (rowWidth ? 5 : 6) + 6 + 11 * 1.35
      rowWidth = actionWidth
    } else rowWidth += 5 + actionWidth
    options.slots?.push({
      kind: 'pill',
      x: CARD_PAD_X + rowWidth - actionWidth,
      y: height - 10 - (6 + 11 * 1.35),
      width: actionWidth,
      height: 6 + 11 * 1.35,
    })
  }
  return Math.round(height)
}

/* ------------------------------------------------------------------ *
 * Small helpers
 * ------------------------------------------------------------------ */

function mean(values: number[]): number {
  if (!values.length) return 0
  let sum = 0
  for (const value of values) sum += value
  return sum / values.length
}

class DisjointSet {
  private parent = new Map<string, string>()

  add(id: string) {
    if (!this.parent.has(id)) this.parent.set(id, id)
  }

  find(id: string): string {
    let root = id
    while (this.parent.get(root) !== root) root = this.parent.get(root)!
    let cursor = id
    while (cursor !== root) {
      const next = this.parent.get(cursor)!
      this.parent.set(cursor, root)
      cursor = next
    }
    return root
  }

  union(a: string, b: string) {
    const ra = this.find(a)
    const rb = this.find(b)
    if (ra !== rb) this.parent.set(ra, rb)
  }
}

/* ------------------------------------------------------------------ *
 * Layering
 * ------------------------------------------------------------------ */

interface ComponentLayout {
  ids: string[]
  layer: Map<string, number>
  layerIds: string[][]
  slots: Map<string, number>
  rects: Map<string, { x: number; y: number; width: number; height: number; layer: number; slot: number }>
  edges: RoutedEdge[]
  width: number
  height: number
  layerCount: number
  trackCount: number
}

function assignLayers(
  ids: string[],
  edges: { from: string; to: string }[],
  order: Map<string, number>,
): Map<string, number> {
  const idSet = new Set(ids)
  const children = new Map<string, string[]>(ids.map((id) => [id, []]))
  const indegree = new Map<string, number>(ids.map((id) => [id, 0]))
  for (const edge of edges) {
    if (!idSet.has(edge.from) || !idSet.has(edge.to)) continue
    const list = children.get(edge.from)!
    if (!list.includes(edge.to)) {
      list.push(edge.to)
      indegree.set(edge.to, (indegree.get(edge.to) ?? 0) + 1)
    }
  }
  for (const list of children.values()) list.sort((a, b) => order.get(a)! - order.get(b)!)

  const layer = new Map<string, number>(ids.map((id) => [id, 0]))
  const queue = ids.filter((id) => (indegree.get(id) ?? 0) === 0).sort((a, b) => order.get(a)! - order.get(b)!)
  const topo: string[] = []
  while (queue.length) {
    const id = queue.shift()!
    topo.push(id)
    for (const child of children.get(id)!) {
      layer.set(child, Math.max(layer.get(child) ?? 0, (layer.get(id) ?? 0) + 1))
      const next = (indegree.get(child) ?? 0) - 1
      indegree.set(child, next)
      if (next === 0) queue.push(child)
    }
  }
  if (topo.length !== ids.length) throw new Error('Cycle in chart edges')

  // Root ranking: bottom-align independent roots by the height of their branch.
  // A second root that only joins an ongoing branch late must start as many
  // layers above the shared sink as its own branch is tall, instead of running
  // as a full-height parallel rail beside the main spine.
  let maxLayer = 0
  for (const id of ids) maxLayer = Math.max(maxLayer, layer.get(id) ?? 0)
  const height = new Map<string, number>()
  for (let index = topo.length - 1; index >= 0; index -= 1) {
    const id = topo[index]
    const next = children.get(id)!
    height.set(id, next.length ? 1 + Math.max(...next.map((child) => height.get(child)!)) : 0)
  }
  const nonRoots = new Set(edges.map((edge) => edge.to))
  for (const id of ids) {
    if (nonRoots.has(id)) continue
    layer.set(id, maxLayer - (height.get(id) ?? 0))
  }
  for (const id of topo) {
    for (const child of children.get(id)!) {
      layer.set(child, Math.max(layer.get(child) ?? 0, (layer.get(id) ?? 0) + 1))
    }
  }
  return layer
}

function placeSlots(order: string[][], desiredOf: (id: string) => number, divisions: number): Map<string, number> {
  const slots = new Map<string, number>()
  for (const ids of order) {
    const desired = ids.map((id) => desiredOf(id))
    // Order-preserving least-squares placement with a minimum 1-slot gap:
    // isotonic regression on (desired - index).
    const values = desired.map((value, index) => value - index)
    const means: number[] = []
    const counts: number[] = []
    for (const value of values) {
      means.push(value)
      counts.push(1)
      while (means.length > 1 && means[means.length - 2] > means[means.length - 1] + 1e-9) {
        const lastMean = means.pop()!
        const lastCount = counts.pop()!
        const prevCount = counts[counts.length - 1]
        means[means.length - 1] = (means[means.length - 1] * prevCount + lastMean * lastCount) / (prevCount + lastCount)
        counts[counts.length - 1] = prevCount + lastCount
      }
    }
    let index = 0
    for (let block = 0; block < means.length; block += 1) {
      for (let n = 0; n < counts[block]; n += 1) {
        slots.set(ids[index], Math.round(means[block] * divisions) / divisions + index)
        index += 1
      }
    }
  }
  return slots
}

const SHARED_ENDPOINT_CROSSING_WEIGHT = 1000
const STANDARD_CROSSING_WEIGHT = 1

type GapLink = { top: string; bottom: string; edge: Section['edges'][number] }

interface OrderingState {
  mainIds: string[]
  nodeById: Map<string, GraphNode>
  edges: Section['edges']
  ranks: Map<string, number>
  layer: Map<string, number>
  maxLayer: number
  children: Map<string, string[]>
  parents: Map<string, string[]>
  ranked: string[][]
  initialRows: string[][]
  gaps: GapLink[][]
  edgeStepIndices: Map<Section['edges'][number], number[]>
  idToLocal: Map<string, number>[]
  orderRow: Int32Array[]
  posRow: Int32Array[]
  maxW: number
  gapTop: Int32Array[]
  gapBot: Int32Array[]
  gapFrom: Int32Array[]
  gapTo: Int32Array[]
  upSteps: number[][][]
  downSteps: number[][][]
  selParent: Int32Array[]
  multiSelParents: (number[] | null)[][]
}

interface OrderedComponent {
  mainIds: string[]
  nodeById: Map<string, GraphNode>
  edges: Section['edges']
  ranks: Map<string, number>
  layer: Map<string, number>
  maxLayer: number
  children: Map<string, string[]>
  parents: Map<string, string[]>
  ranked: string[][]
  gaps: GapLink[][]
  best: string[][]
  layerIds: string[][]
  slots: Map<string, number>
}

function crossingWeight(fromA: number, toA: number, fromB: number, toB: number): number {
  return fromA === fromB || toA === toB ? SHARED_ENDPOINT_CROSSING_WEIGHT : STANDARD_CROSSING_WEIGHT
}

function buildOrderingState(
  ids: string[],
  nodeById: Map<string, GraphNode>,
  order: Map<string, number>,
  edges: Section['edges'],
): OrderingState {
  const mainIds = ids
  const ranks = assignLayers(mainIds, edges, order)
  const layer = new Map(ranks)
  let maxLayer = 0
  for (const id of mainIds) maxLayer = Math.max(maxLayer, layer.get(id) ?? 0)
  const children = new Map<string, string[]>(mainIds.map((id) => [id, []]))
  const parents = new Map<string, string[]>(mainIds.map((id) => [id, []]))
  for (const edge of edges) {
    if (!children.has(edge.from) || !parents.has(edge.to)) continue
    const childList = children.get(edge.from)!
    const parentList = parents.get(edge.to)!
    if (!childList.includes(edge.to)) childList.push(edge.to)
    if (!parentList.includes(edge.from)) parentList.push(edge.from)
  }

  // A leaf next to a merge can strand a bypass on the wrong side of
  // the leaf. End that branch in an earlier band of the same graph rank,
  // leaving the whole gap below it available for incoming merge wires.
  const ranked: string[][] = Array.from({ length: maxLayer + 1 }, () => [])
  for (const id of mainIds) ranked[ranks.get(id)!].push(id)
  const mainByLayer = ranked.flatMap((row) => {
    const leaves = row.filter((id) => !children.get(id)!.length && parents.get(id)!.length === 1)
    if (!leaves.length || !row.some((id) => children.get(id)!.length && parents.get(id)!.length > 1)) return [row]
    return [leaves, row.filter((id) => !leaves.includes(id))]
  })
  mainByLayer.forEach((row, i) => row.forEach((id) => layer.set(id, i)))
  maxLayer = mainByLayer.length - 1

  // Split bypasses into virtual vertices, one per intervening row. A rail can
  // then pass between any two cards, even when the gutter moves between rows.
  const initialRows = mainByLayer.map((row) => [...row])
  const gaps = Array.from({ length: maxLayer }, () => [] as GapLink[])
  const edgeStepIndices = new Map<Section['edges'][number], number[]>()
  for (const edge of edges) {
    const start = layer.get(edge.from)!
    const end = layer.get(edge.to)!
    const indices: number[] = []
    for (let g = start; g < end; g++) {
      if (g !== start) initialRows[g].push(edge.id)
      indices.push(gaps[g].length)
      gaps[g].push({ top: g === start ? edge.from : edge.id, bottom: g + 1 === end ? edge.to : edge.id, edge })
    }
    edgeStepIndices.set(edge, indices)
  }

  // Dense integer indexing per layer: each vertex keeps its initial index as a
  // fixed local ID, while orderRow/posRow track its live column in O(1).
  const numLayers = maxLayer + 1
  const idToLocal = Array.from({ length: numLayers }, (_, li) => {
    const map = new Map<string, number>()
    const row = initialRows[li]
    for (let u = 0; u < row.length; u++) map.set(row[u], u)
    return map
  })
  const orderRow = initialRows.map((row) => {
    const arr = new Int32Array(row.length)
    for (let u = 0; u < row.length; u++) arr[u] = u
    return arr
  })
  const posRow = initialRows.map((row) => {
    const arr = new Int32Array(row.length)
    for (let u = 0; u < row.length; u++) arr[u] = u
    return arr
  })
  let maxW = 0
  for (let li = 0; li < numLayers; li++) {
    if (initialRows[li].length > maxW) maxW = initialRows[li].length
  }

  // Dense integer IDs for real graph nodes to compare edge endpoints without strings.
  const nodeIntId = new Map<string, number>()
  for (let i = 0; i < mainIds.length; i++) nodeIntId.set(mainIds[i], i)

  // Flat typed-array view of each gap plus per-vertex incident step lists.
  const gapTop = new Array<Int32Array>(maxLayer)
  const gapBot = new Array<Int32Array>(maxLayer)
  const gapFrom = new Array<Int32Array>(maxLayer)
  const gapTo = new Array<Int32Array>(maxLayer)
  const upSteps: number[][][] = initialRows.map((row) => Array.from({ length: row.length }, () => []))
  const downSteps: number[][][] = initialRows.map((row) => Array.from({ length: row.length }, () => []))
  for (let g = 0; g < maxLayer; g++) {
    const steps = gaps[g]
    const len = steps.length
    const topArr = new Int32Array(len)
    const botArr = new Int32Array(len)
    const fromArr = new Int32Array(len)
    const toArr = new Int32Array(len)
    const topMap = idToLocal[g]
    const botMap = idToLocal[g + 1]
    for (let s = 0; s < len; s++) {
      const step = steps[s]
      const u = topMap.get(step.top)!
      const v = botMap.get(step.bottom)!
      topArr[s] = u
      botArr[s] = v
      fromArr[s] = nodeIntId.get(step.edge.from)!
      toArr[s] = nodeIntId.get(step.edge.to)!
      downSteps[g][u].push(s)
      upSteps[g + 1][v].push(s)
    }
    gapTop[g] = topArr
    gapBot[g] = botArr
    gapFrom[g] = fromArr
    gapTo[g] = toArr
  }

  // Menu prompts own ordered options. Condition branches and automatic
  // continuations may trade places when that removes inversions.
  // Precompute selection parents per (layer, local vertex) for O(1) lock checks.
  const selParent = initialRows.map((row) => new Int32Array(row.length).fill(-1))
  const multiSelParents: (number[] | null)[][] = initialRows.map((row) =>
    Array.from({ length: row.length }, () => null),
  )
  for (let li = 0; li < numLayers; li++) {
    const row = initialRows[li]
    const sp = selParent[li]
    const msp = multiSelParents[li]
    for (let u = 0; u < row.length; u++) {
      const ps = parents.get(row[u])
      if (!ps || !ps.length) continue
      let first = -1
      let multi: number[] | null = null
      for (let k = 0; k < ps.length; k++) {
        const p = ps[k]
        if (nodeById.get(p)?.kind !== 'selection') continue
        const pid = nodeIntId.get(p)!
        if (first === -1) {
          first = pid
        } else {
          if (!multi) multi = [first]
          multi.push(pid)
        }
      }
      if (multi) {
        sp[u] = -2
        msp[u] = multi
      } else if (first !== -1) {
        sp[u] = first
      }
    }
  }

  return {
    mainIds,
    nodeById,
    edges,
    ranks,
    layer,
    maxLayer,
    children,
    parents,
    ranked,
    initialRows,
    gaps,
    edgeStepIndices,
    idToLocal,
    orderRow,
    posRow,
    maxW,
    gapTop,
    gapBot,
    gapFrom,
    gapTo,
    upSteps,
    downSteps,
    selParent,
    multiSelParents,
  }
}

function isLockedPair(state: OrderingState, li: number, u: number, v: number): boolean {
  const sp = state.selParent[li]
  const a = sp[u]
  if (a === -1) return false
  const b = sp[v]
  if (b === -1) return false
  if (a >= 0 && b >= 0) return a === b
  const msp = state.multiSelParents[li]
  if (a >= 0) return msp[v]!.includes(a)
  if (b >= 0) return msp[u]!.includes(b)
  const listA = msp[u]!
  const listB = msp[v]!
  for (let k = 0; k < listA.length; k++) {
    if (listB.includes(listA[k])) return true
  }
  return false
}

function gapCrossingCost(state: OrderingState, g: number): number {
  if (g < 0 || g >= state.maxLayer) return 0
  const top = state.gapTop[g]
  const len = top.length
  if (len <= 1) return 0
  const bot = state.gapBot[g]
  const from = state.gapFrom[g]
  const to = state.gapTo[g]
  const posTop = state.posRow[g]
  const posBot = state.posRow[g + 1]
  let count = 0
  for (let i = 1; i < len; i++) {
    const ti = posTop[top[i]]
    const bi = posBot[bot[i]]
    const fi = from[i]
    const oi = to[i]
    for (let j = 0; j < i; j++) {
      if ((ti - posTop[top[j]]) * (bi - posBot[bot[j]]) < 0) {
        count += crossingWeight(fi, oi, from[j], to[j])
      }
    }
  }
  return count
}

function adjacentSwapDelta(state: OrderingState, li: number, u: number, v: number, up: boolean): number {
  const inc = up ? state.upSteps[li] : state.downSteps[li]
  const su = inc[u]
  const sv = inc[v]
  if (!su.length || !sv.length) return 0
  const g = up ? li - 1 : li
  const adjPos = state.posRow[up ? li - 1 : li + 1]
  const adjEnd = up ? state.gapTop[g] : state.gapBot[g]
  const from = state.gapFrom[g]
  const to = state.gapTo[g]
  let delta = 0
  for (let a = 0; a < su.length; a++) {
    const s1 = su[a]
    const p1 = adjPos[adjEnd[s1]]
    const f1 = from[s1]
    const o1 = to[s1]
    for (let b = 0; b < sv.length; b++) {
      const s2 = sv[b]
      const p2 = adjPos[adjEnd[s2]]
      if (p1 === p2) continue
      const w = crossingWeight(f1, o1, from[s2], to[s2])
      delta += p1 > p2 ? -w : w
    }
  }
  return delta
}

function minimizeCrossings(state: OrderingState): Int32Array[] {
  const { maxLayer, initialRows, orderRow, posRow, maxW, gapTop, gapBot, upSteps, downSteps } = state
  const bestRow = orderRow.map((row) => row.slice())
  // A singleton row separates independent ordering problems. Keep the
  // best arrangement for each interval, including both tie directions.
  const cuts = initialRows.flatMap((row, i) => (row.length === 1 || !i || i === maxLayer ? [i] : []))
  const minima = cuts.map(() => Infinity)
  const bary = new Float64Array(maxW)
  const gapCost = new Int32Array(maxLayer)

  for (let pass = 0; pass < 12; pass++) {
    const down = pass % 2 === 0
    const breakOnTie = !(pass & 2)
    for (let i = 1; i <= maxLayer; i++) {
      const li = down ? i : maxLayer - i
      const row = orderRow[li]
      const pos = posRow[li]
      const rowLen = row.length
      if (rowLen <= 1) continue
      const adjPos = posRow[down ? li - 1 : li + 1]
      const adjEnd = down ? gapTop[li - 1] : gapBot[li]
      const inc = down ? upSteps[li] : downSteps[li]
      for (let p = 0; p < rowLen; p++) {
        const u = row[p]
        const steps = inc[u]
        const deg = steps.length
        if (!deg) {
          bary[u] = p
        } else {
          let sum = 0
          for (let k = 0; k < deg; k++) sum += adjPos[adjEnd[steps[k]]]
          bary[u] = sum / deg
        }
      }
      // Adjacent moves keep even partially overlapping menu groups ordered.
      for (let n = 1; n < rowLen; n++) {
        for (let j = n; j > 0; j--) {
          const u = row[j - 1]
          const v = row[j]
          const bu = bary[u]
          const bv = bary[v]
          if (isLockedPair(state, li, u, v) || bu < bv || (bu === bv && breakOnTie)) break
          row[j - 1] = v
          row[j] = u
          pos[v] = j - 1
          pos[u] = j
        }
      }
    }

    for (let g = 0; g < maxLayer; g++) gapCost[g] = gapCrossingCost(state, g)

    for (let li = 0; li <= maxLayer; li++) {
      const row = orderRow[li]
      const pos = posRow[li]
      const rowLen = row.length
      let score = (li > 0 ? gapCost[li - 1] : 0) + (li < maxLayer ? gapCost[li] : 0)
      if (!score || rowLen <= 1) continue
      const hasUp = li > 0
      const hasDown = li < maxLayer

      for (let j = 1; score && j < rowLen; j++) {
        const u = row[j - 1]
        const v = row[j]
        if (isLockedPair(state, li, u, v)) continue
        const deltaUp = hasUp ? adjacentSwapDelta(state, li, u, v, true) : 0
        const deltaDown = hasDown ? adjacentSwapDelta(state, li, u, v, false) : 0
        const delta = deltaUp + deltaDown
        if (delta < 0) {
          row[j - 1] = v
          row[j] = u
          pos[v] = j - 1
          pos[u] = j
          if (hasUp) gapCost[li - 1] += deltaUp
          if (hasDown) gapCost[li] += deltaDown
          score += delta
          j = 0
        }
      }
    }

    for (let i = 1; i < cuts.length; i++) {
      const start = cuts[i - 1],
        end = cuts[i]
      let score = 0
      for (let g = start; g < end; g++) score += gapCost[g]
      if (score >= minima[i]) continue
      minima[i] = score
      for (let li = start; li <= end; li++) bestRow[li].set(orderRow[li])
    }
    if (minima.slice(1).every((n) => !n)) break
  }

  return bestRow
}

function accumulateBypassGapCrossings(
  state: OrderingState,
  g: number,
  linkIdx: number,
  mode: 'start' | 'end' | 'middle',
  diff: Int32Array,
  prefix: Int32Array,
  stride: number,
): number {
  const topArr = state.gapTop[g]
  const botArr = state.gapBot[g]
  const fromArr = state.gapFrom[g]
  const toArr = state.gapTo[g]
  const posTop = state.posRow[g]
  const posBot = state.posRow[g + 1]
  const x = posTop[topArr[linkIdx]]
  const y = posBot[botArr[linkIdx]]
  const linkFrom = fromArr[linkIdx]
  const linkTo = toArr[linkIdx]
  let original = 0

  for (let s = 0; s < topArr.length; s++) {
    if (s === linkIdx) continue
    const a = posTop[topArr[s]]
    const b = posBot[botArr[s]]
    const w = crossingWeight(fromArr[s], toArr[s], linkFrom, linkTo)
    if ((x - a) * (y - b) < 0) original += w
    if (mode === 'start') {
      if (a === x) continue
      const bp = b > y ? b - 1 : b
      if (a < x) {
        diff[0] += w
        diff[bp + 1] -= w
      } else {
        diff[bp + 1] += w
      }
    } else if (mode === 'end') {
      if (b === y) continue
      const ap = a > x ? a - 1 : a
      if (b < y) {
        diff[0] += w
        diff[ap + 1] -= w
      } else {
        diff[ap + 1] += w
      }
    } else {
      const ap = a > x ? a - 1 : a
      const bp = b > y ? b - 1 : b
      prefix[(ap + 1) * stride + (bp + 1)] += w
    }
  }
  return original
}

function optimizeBypassPlacements(state: OrderingState, bestRow: Int32Array[]): void {
  const {
    edges,
    nodeById,
    layer,
    maxLayer,
    children,
    parents,
    edgeStepIndices,
    idToLocal,
    orderRow,
    posRow,
    maxW,
    upSteps,
  } = state

  // Move a bypass as one unit. Moving a single virtual vertex would add
  // two crossings with the next rail just to get past it. Dynamic programming
  // finds the cheapest insertion in each successive row of the span.
  for (let li = 0; li <= maxLayer; li++) {
    const src = bestRow[li]
    const dst = orderRow[li]
    const pos = posRow[li]
    for (let p = 0; p < src.length; p++) {
      const u = src[p]
      dst[p] = u
      pos[u] = p
    }
  }

  // Precompute multi-gap bypass spans, their step indices, and movable vertex IDs.
  const bypasses: { start: number; end: number; linkSteps: Int32Array; moveVerts: Int32Array }[] = []
  for (const edge of edges) {
    const fromLayer = layer.get(edge.from)!
    const parent = parents.get(edge.from)!
    const extend =
      parent.length === 1 &&
      children.get(edge.from)!.length === 1 &&
      nodeById.get(parent[0])!.kind !== 'selection' &&
      layer.get(parent[0]) === fromLayer - 1
    const start = fromLayer - Number(extend)
    const end = layer.get(edge.to)!
    if (end <= start + 1) continue
    const spanLen = end - start
    const linkSteps = new Int32Array(spanLen)
    const ownSteps = edgeStepIndices.get(edge)!
    let offset = 0
    if (extend) {
      linkSteps[0] = upSteps[fromLayer][idToLocal[fromLayer].get(edge.from)!][0]
      offset = 1
    }
    for (let k = 0; k < ownSteps.length; k++) linkSteps[offset + k] = ownSteps[k]
    const moveVerts = new Int32Array(spanLen - 1)
    for (let li = start + 1; li < end; li++) {
      moveVerts[li - start - 1] = idToLocal[li].get(li === fromLayer ? edge.from : edge.id)!
    }
    bypasses.push({ start, end, linkSteps, moveVerts })
  }

  if (!bypasses.length) return

  const diff = new Int32Array(maxW + 1)
  const prefix = new Int32Array((maxW + 1) * (maxW + 1))
  let prevScore = new Float64Array(maxW)
  let currScore = new Float64Array(maxW)
  const back = new Int32Array(Math.max(1, maxLayer) * Math.max(1, maxW))
  const chosen = new Int32Array(Math.max(1, maxLayer))

  for (let pass = 0; pass < 3; pass++) {
    let changed = false
    for (let bi = 0; bi < bypasses.length; bi++) {
      const { start, end, linkSteps, moveVerts } = bypasses[bi]
      const spanLen = end - start
      let original = 0
      let finalScore = Infinity
      let finalBestI = 0

      for (let g = start; g < end; g++) {
        const linkIdx = linkSteps[g - start]
        const wt = posRow[g].length
        const wb = posRow[g + 1].length

        if (g === start) {
          // First gap: top vertex stays at x; 1D difference array over bottom positions.
          diff.fill(0, 0, wb + 1)
          original += accumulateBypassGapCrossings(state, g, linkIdx, 'start', diff, prefix, 0)
          let running = 0
          for (let j = 0; j < wb; j++) {
            running += diff[j]
            prevScore[j] = running
          }
        } else if (g + 1 === end) {
          // Last gap: bottom vertex stays at y; 1D difference array over top positions.
          diff.fill(0, 0, wt + 1)
          original += accumulateBypassGapCrossings(state, g, linkIdx, 'end', diff, prefix, 0)
          let running = 0
          finalScore = Infinity
          finalBestI = 0
          for (let i = 0; i < wt; i++) {
            running += diff[i]
            const total = prevScore[i] + running
            if (total < finalScore) {
              finalScore = total
              finalBestI = i
            }
          }
        } else {
          // Middle gap: 2D prefix sums over removed-row coordinates (a', b').
          const stride = wb + 1
          prefix.fill(0, 0, (wt + 1) * stride)
          original += accumulateBypassGapCrossings(state, g, linkIdx, 'middle', diff, prefix, stride)
          for (let r = 1; r <= wt; r++) {
            let rowSum = 0
            const rowOff = r * stride
            const prevOff = rowOff - stride
            for (let c = 1; c <= wb; c++) {
              rowSum += prefix[rowOff + c]
              prefix[rowOff + c] = prefix[prevOff + c] + rowSum
            }
          }
          const colOff = wt * stride
          const backOff = (g - start - 1) * maxW
          for (let j = 0; j < wb; j++) {
            const colSum = prefix[colOff + j]
            let bestScore = Infinity
            let bestI = 0
            for (let i = 0; i < wt; i++) {
              const rowOff = i * stride
              const total = prevScore[i] + prefix[rowOff + wb] + colSum - 2 * prefix[rowOff + j]
              if (total < bestScore) {
                bestScore = total
                bestI = i
              }
            }
            currScore[j] = bestScore
            back[backOff + j] = bestI
          }
          const tmp = prevScore
          prevScore = currScore
          currScore = tmp
        }
      }

      if (finalScore >= original) continue
      changed = true
      chosen[spanLen - 2] = finalBestI
      for (let k = spanLen - 2; k > 0; k--) {
        chosen[k - 1] = back[(k - 1) * maxW + chosen[k]]
      }
      for (let k = 0; k < spanLen - 1; k++) {
        const li = start + 1 + k
        const row = orderRow[li]
        const pos = posRow[li]
        const u = moveVerts[k]
        const oldPos = pos[u]
        const newPos = chosen[k]
        if (oldPos === newPos) continue
        if (oldPos < newPos) {
          for (let p = oldPos + 1; p <= newPos; p++) {
            const w = row[p]
            row[p - 1] = w
            pos[w] = p - 1
          }
        } else {
          for (let p = oldPos - 1; p >= newPos; p--) {
            const w = row[p]
            row[p + 1] = w
            pos[w] = p + 1
          }
        }
        row[newPos] = u
        pos[u] = newPos
      }
    }
    if (!changed) break
  }
}

function placeOrderedSlots(state: OrderingState): {
  best: string[][]
  layerIds: string[][]
  slots: Map<string, number>
} {
  const { nodeById, layer, maxLayer, children, parents, initialRows, orderRow } = state
  const best = orderRow.map((row, li) => {
    const names = initialRows[li]
    return Array.from(row, (u) => names[u])
  })
  const rows = best
  const layerIds = best.map((row) => row.filter((id) => nodeById.has(id)))
  for (const kids of children.values()) {
    kids.sort(
      (a, b) =>
        layer.get(a)! - layer.get(b)! || layerIds[layer.get(a)!].indexOf(a) - layerIds[layer.get(b)!].indexOf(b),
    )
  }
  const slots = new Map<string, number>()
  for (const idsInLayer of layerIds) {
    idsInLayer.forEach((id, index) => slots.set(id, index))
  }

  // Rows include bypass rails, so a lone card here separates independent blocks.
  const onSpine = (li: number) => rows[li].length === 1
  const desiredFrom = (useChildren: boolean) => (id: string) => {
    const li = layer.get(id)!
    if (onSpine(li)) return 0
    const neighbours = (useChildren ? children : parents).get(id)!
    if (!neighbours.length) return slots.get(id)!
    if (useChildren) {
      const direct = neighbours.filter((n) => layer.get(n) === li + 1)
      const positions = (direct.length ? direct : neighbours).map((n) => slots.get(n)!)
      return (Math.min(...positions) + Math.max(...positions)) / 2
    }
    if (neighbours.length === 1) {
      // Fan siblings symmetrically around their parent.
      const p = neighbours[0]
      const siblings = children.get(p)!.filter((c) => layer.get(c) === li)
      return slots.get(p)! + siblings.indexOf(id) - (siblings.length - 1) / 2
    }
    // Recompute even forks from all incoming branches, including long edges.
    return mean(neighbours.map((n) => slots.get(n)!))
  }

  // Seed from parents, center roots over their subtrees, then propagate down.
  // Use consistent half-slot precision (divisions = 2) on all rows so 1-to-1
  // continuations never suffer +0.5 upward rounding drift on bypass rows.
  const passes: ('up' | 'down')[] = ['down', 'up', 'down']
  passes.forEach((direction) => {
    const desiredOf = desiredFrom(direction === 'up')
    const layersToVisit =
      direction === 'up'
        ? Array.from({ length: maxLayer + 1 }, (_, index) => maxLayer - index)
        : Array.from({ length: maxLayer + 1 }, (_, index) => index)
    for (const li of layersToVisit) {
      const idsInLayer = layerIds[li]
      const placed = placeSlots([idsInLayer], desiredOf, 2)
      for (const [id, slot] of placed) slots.set(id, slot)
    }
  })

  // Straighten one-to-one chains without moving the shared spine.
  for (let li = maxLayer - 1; li >= 0; li -= 1) {
    if (onSpine(li)) continue
    const idsInLayer = layerIds[li]
    for (let idx = 0; idx < idsInLayer.length; idx += 1) {
      const id = idsInLayer[idx]
      const kids = children.get(id) ?? []
      if (kids.length !== 1) continue
      const kid = kids[0]
      if ((parents.get(kid)?.length ?? 0) !== 1) continue
      const targetSlot = slots.get(kid)
      if (targetSlot === undefined) continue
      const leftBound = idx > 0 ? (slots.get(idsInLayer[idx - 1]) ?? -Infinity) + 1 : -Infinity
      const rightBound = idx + 1 < idsInLayer.length ? (slots.get(idsInLayer[idx + 1]) ?? Infinity) - 1 : Infinity
      if (targetSlot >= leftBound && targetSlot <= rightBound) {
        slots.set(id, targetSlot)
      }
    }
  }

  // Preserve one grid column between adjacent centers.
  for (const idsInLayer of layerIds) {
    let previous = -Infinity
    for (const id of idsInLayer) {
      const slot = Math.max(slots.get(id) ?? 0, previous + 1)
      slots.set(id, slot)
      previous = slot
    }
  }

  // Leave the column below a terminal open. Move the leaf outwards when
  // possible so that a continuing branch can stay on its own spine.
  for (let li = 0; li < maxLayer; li++) {
    const row = layerIds[li]
    for (const [i, id] of row.entries()) {
      if (
        children.get(id)!.length ||
        !layerIds[li + 1].some((next) => children.get(next)!.length && slots.get(next) === slots.get(id))
      )
        continue
      if (i === 0 || i === row.length - 1) slots.set(id, slots.get(id)! + (i === 0 ? -1 : 1))
    }
  }
  return { best, layerIds, slots }
}

function orderComponent(
  ids: string[],
  nodeById: Map<string, GraphNode>,
  order: Map<string, number>,
  edges: Section['edges'],
): OrderedComponent {
  const state = buildOrderingState(ids, nodeById, order, edges)
  const bestRow = minimizeCrossings(state)
  optimizeBypassPlacements(state, bestRow)
  const { best, layerIds, slots } = placeOrderedSlots(state)
  return {
    mainIds: state.mainIds,
    nodeById: state.nodeById,
    edges: state.edges,
    ranks: state.ranks,
    layer: state.layer,
    maxLayer: state.maxLayer,
    children: state.children,
    parents: state.parents,
    ranked: state.ranked,
    gaps: state.gaps,
    best,
    layerIds,
    slots,
  }
}

function adjustRowClearance(
  ordered: OrderedComponent,
  bandHeight: number[],
  cardWidth: number,
  pitch: number,
  compactHeight: number,
): Map<string, number> {
  const { nodeById, best, layerIds } = ordered
  // Width-dependent clearance must not change the order reused for another viewport.
  const slots = new Map(ordered.slots)
  // Anchor successive wide rows to the same leading column on narrow screens.
  // Half-column offsets at the edge would leave a sliver of the next card visible.
  let top = 0
  let leading: number | undefined
  for (const [index, row] of best.entries()) {
    const cards = layerIds[index]
    if (top < compactHeight && cards.length >= 3) {
      leading ??= slots.get(cards[0])!
      for (const id of cards) slots.set(id, leading + Math.max(0, Math.round(slots.get(id)! - leading)))
    }
    top += bandHeight[index] + TRACK_PAD * 2
    let left = -1
    for (const [i, id] of row.entries()) {
      if (!nodeById.has(id)) continue
      if (left >= 0)
        slots.set(
          id,
          Math.max(
            slots.get(id)!,
            slots.get(row[left])! + Math.ceil(((cardWidth + 8 + 5 * (i - left)) / pitch) * 2) / 2,
          ),
        )
      left = i
    }
  }
  return slots
}

function placeBypassRails(
  ordered: OrderedComponent,
  center: (id: string) => number,
  cardWidth: number,
): Map<string, number>[] {
  const { nodeById, edges, layer, best } = ordered
  // Intersect successive free intervals to keep each rail straight as long
  // as possible. The virtual order puts outer spans beyond nested departures.
  const rails = best.map(() => new Map<string, number>())
  const spans = edges.filter((e) => layer.get(e.to)! - layer.get(e.from)! > 1)
  const span = (e: Section['edges'][number]) => layer.get(e.to)! - layer.get(e.from)!
  for (const edge of spans.sort((a, b) => span(b) - span(a))) {
    const end = layer.get(edge.to)!
    let start = layer.get(edge.from)! + 1
    let preferred = center(edge.from)
    while (start < end) {
      let lo = -Infinity,
        hi = Infinity
      let li = start
      for (; li < end; li++) {
        const row = best[li]
        const index = row.indexOf(edge.id)
        let left = lo,
          right = hi
        for (const [j, id] of row.entries()) {
          const card = nodeById.has(id)
          const x = card ? center(id) : rails[li].get(id)
          if (x === undefined) continue
          const clearance = (card ? cardWidth / 2 + 4 : 0) + 5 * Math.abs(index - j)
          if (j < index) left = Math.max(left, x + clearance)
          if (j > index) right = Math.min(right, x - clearance)
        }
        if (left > right) break
        lo = left
        hi = right
      }
      if (li === start) throw new Error('Insufficient rail clearance for ' + edge.id)
      const x = Math.max(lo, Math.min(hi, preferred))
      for (; start < li; start++) rails[start].set(edge.id, x)
      preferred = x
    }
  }
  return rails
}

function routeGapPaths(
  ordered: OrderedComponent,
  rails: Map<string, number>[],
  heights: Map<string, number>,
  bandHeight: number[],
  center: (id: string) => number,
  cardWidth: number,
  compactHeight: number,
): { edges: RoutedEdge[]; layerY: number[]; maxTracks: number } {
  const { nodeById, edges, layer, children, parents, gaps, best } = ordered
  type Step = { edge: Section['edges'][number]; sx: number; tx: number; track: number }
  const pathsById = new Map(edges.map((edge) => [edge.id, [] as Pt[]]))
  const layerY = [0]
  let maxTracks = 0
  for (const [g, links] of gaps.entries()) {
    const port = (link: (typeof links)[number], source: boolean) => {
      const id = source ? link.top : link.bottom
      const li = source ? g : g + 1
      if (!nodeById.has(id)) return rails[li].get(id)!
      const opposite = best[source ? g + 1 : g]
      const rank = (s: typeof link) => opposite.indexOf(source ? s.bottom : s.top)
      const group = links.filter((s) => (source ? s.top : s.bottom) === id).sort((a, b) => rank(a) - rank(b))
      // Reserve the 3px port offset and 2px of edge clearance on each side.
      const span = Math.min(140, cardWidth - 10)
      const step = Math.min(18, Math.floor(span / Math.max(1, group.length - 1)))
      return center(id) + (group.indexOf(link) - (group.length - 1) / 2) * step + (source ? 3 : -3)
    }
    const steps: Step[] = links.map((link) => {
      let sx = port(link, true),
        tx = port(link, false)
      if (Math.abs(sx - tx) < cardWidth / 3) {
        if (children.get(link.top)?.length === 1) sx = tx
        else if (parents.get(link.bottom)?.length === 1) tx = sx
      }
      return { edge: link.edge, sx, tx, track: 0 }
    })
    // Turn the outermost stem first, mirroring the order for rightward
    // moves. Only disjoint horizontal runs can reuse a track.
    const bars = steps
      .filter((s) => s.sx !== s.tx)
      .sort((a, b) => {
        const left = a.sx > a.tx
        if (left !== b.sx > b.tx) return left ? -1 : 1
        return left ? a.sx - b.sx : b.sx - a.sx
      })
    let tracks = 0
    for (const [i, bar] of bars.entries()) {
      for (let j = 0; j < i; j++) {
        const prior = bars[j]
        if (
          Math.min(bar.sx, bar.tx) <= Math.max(prior.sx, prior.tx) &&
          Math.max(bar.sx, bar.tx) >= Math.min(prior.sx, prior.tx)
        ) {
          bar.track = Math.max(bar.track, prior.track + 1)
        }
      }
      tracks = Math.max(tracks, bar.track + 1)
    }
    maxTracks = Math.max(maxTracks, tracks)
    const bottom = layerY[g] + bandHeight[g]
    const minGap = bottom < compactHeight ? TRACK_PAD * 2 : MIN_LAYER_GAP
    layerY.push(bottom + Math.max(minGap, TRACK_PAD * 2 + (tracks - 1) * TRACK_STEP))
    for (const { edge, sx, tx, track } of steps) {
      const points = pathsById.get(edge.id)!
      if (!points.length) points.push({ x: sx, y: layerY[g] + heights.get(edge.from)! })
      if (sx !== tx) {
        const y = bottom + TRACK_PAD + track * TRACK_STEP
        points.push({ x: sx, y }, { x: tx, y })
      }
      if (g + 1 === layer.get(edge.to)) points.push({ x: tx, y: layerY[g + 1] })
    }
  }
  const routedEdges: RoutedEdge[] = edges.map(({ id, from, to }) => ({
    id,
    from,
    to,
    kind: 'flow',
    points: pathsById.get(id)!,
  }))
  return { edges: routedEdges, layerY, maxTracks }
}

function normalizeComponentBounds(rects: ComponentLayout['rects'], paths: RoutedEdge[]): number {
  let minX = Infinity
  let maxX = -Infinity
  for (const rect of rects.values()) {
    minX = Math.min(minX, rect.x)
    maxX = Math.max(maxX, rect.x + rect.width)
  }
  for (const path of paths) {
    for (const point of path.points) {
      minX = Math.min(minX, point.x)
      maxX = Math.max(maxX, point.x)
    }
  }
  if (!Number.isFinite(minX)) {
    minX = 0
    maxX = 0
  }
  // Keep a symmetric 16px canvas inset on both sides. The graph extents can
  // start slightly left of the first card because bypass rails live in the
  // gutter, so the shift is derived from the true extent rather than slot 0.
  const shiftX = 16 - minX
  for (const rect of rects.values()) rect.x += shiftX
  for (const path of paths) for (const point of path.points) point.x += shiftX
  return maxX + shiftX + 16
}

function routeComponent(
  ordered: OrderedComponent,
  heights: Map<string, number>,
  cardWidth: number,
  compactHeight = 0,
): ComponentLayout {
  const { mainIds, nodeById, ranks, layer, maxLayer, ranked, layerIds } = ordered
  const pitch = columnPitch(cardWidth)
  const bandHeight = layerIds.map((row) => Math.max(0, ...row.map((id) => heights.get(id)!)))
  const slots = adjustRowClearance(ordered, bandHeight, cardWidth, pitch, compactHeight)
  const center = (id: string) => slots.get(id)! * pitch + cardWidth / 2
  const rails = placeBypassRails(ordered, center, cardWidth)
  const {
    edges: paths,
    layerY,
    maxTracks,
  } = routeGapPaths(ordered, rails, heights, bandHeight, center, cardWidth, compactHeight)
  const totalHeight = layerY[maxLayer] + bandHeight[maxLayer]

  const rects: ComponentLayout['rects'] = new Map()
  for (const id of mainIds) {
    if (!nodeById.has(id)) continue
    const li = layer.get(id) ?? 0
    rects.set(id, {
      x: (slots.get(id) ?? 0) * pitch,
      y: layerY[li],
      width: cardWidth,
      height: heights.get(id) ?? 56,
      layer: ranks.get(id)!,
      slot: slots.get(id) ?? 0,
    })
  }

  const width = normalizeComponentBounds(rects, paths)

  return {
    ids: mainIds,
    layer: ranks,
    layerIds: ranked,
    slots,
    rects,
    edges: paths,
    width,
    height: totalHeight,
    layerCount: ranked.length,
    trackCount: maxTracks,
  }
}

/* ------------------------------------------------------------------ *
 * Public entry point
 * ------------------------------------------------------------------ */

export function contractHiddenNodes(section: Section): Section {
  const hidden = new Set(section.nodes.filter((node) => node.visibility === 'hidden').map((node) => node.id))
  if (!hidden.size) return section
  const successors = new Map<string, string[]>()
  for (const edge of section.edges.filter(isDrawnEdge)) {
    const children = successors.get(edge.from) ?? []
    children.push(edge.to)
    successors.set(edge.from, children)
  }
  const nodes = section.nodes.filter((node) => !hidden.has(node.id))
  const edges: Section['edges'] = []
  for (const { id: from } of nodes) {
    const pending = [...(successors.get(from) ?? [])]
    const seen = new Set([from])
    for (let i = 0; i < pending.length; i++) {
      const to = pending[i]
      if (seen.has(to)) continue
      seen.add(to)
      if (hidden.has(to)) pending.push(...(successors.get(to) ?? []))
      else edges.push({ id: from + '--' + to, from, to, source: 'direct' })
    }
  }
  return { ...section, nodes, edges }
}

export function computeLayout(input: Section, options: LayoutOptions): LayoutResult {
  return prepareLayout(input)(options)
}

// Ranking, crossing minimization and initial slot placement depend only on the graph.
export function prepareLayout(input: Section) {
  const section = contractHiddenNodes(input)
  const nodeById = new Map<string, GraphNode>()
  const order = new Map<string, number>()
  ;(section.nodes ?? []).forEach((node, index) => {
    if (!node || nodeById.has(node.id)) return
    nodeById.set(node.id, node)
    order.set(node.id, index)
  })

  const ids = Array.from(nodeById.keys())
  const mainIds = ids

  const sectionEdges = (section.edges ?? []).filter((edge) => {
    return edge && isDrawnEdge(edge) && edge.from !== edge.to && nodeById.has(edge.from) && nodeById.has(edge.to)
  })

  // Weakly connected components of the flow graph.
  const dsu = new DisjointSet()
  for (const id of mainIds) dsu.add(id)
  for (const edge of sectionEdges) dsu.union(edge.from, edge.to)
  const componentIds = new Map<string, string[]>()
  for (const id of mainIds) {
    const root = dsu.find(id)
    const list = componentIds.get(root) ?? []
    list.push(id)
    componentIds.set(root, list)
  }
  const components = Array.from(componentIds.values())
  for (const list of components) list.sort((a, b) => order.get(a)! - order.get(b)!)
  components.sort((a, b) => order.get(a[0])! - order.get(b[0])!)

  const edgeByComponent = new Map<number, Section['edges']>(components.map((_, index) => [index, []]))
  const componentOf = new Map<string, number>()
  components.forEach((list, index) => {
    for (const id of list) componentOf.set(id, index)
  })
  for (const edge of sectionEdges) {
    const index = componentOf.get(edge.from)
    if (index !== undefined) edgeByComponent.get(index)!.push(edge)
  }

  const ordered = components.map((list, index) => orderComponent(list, nodeById, order, edgeByComponent.get(index)!))
  return (options: LayoutOptions) => placeLayout(input, options, ordered, nodeById, order, sectionEdges.length)
}

function placeLayout(
  input: Section,
  options: LayoutOptions,
  ordered: ReturnType<typeof orderComponent>[],
  nodeById: Map<string, GraphNode>,
  order: Map<string, number>,
  edgeCount: number,
): LayoutResult {
  const cardWidth = options.cardWidth ?? CARD_W
  const componentGap = options.componentGap ?? COMPONENT_GAP
  const contentOf =
    'contentOf' in options ? options.contentOf : (node: GraphNode) => cardSlots(input, node, options.attribution)
  const measureText = options.measureText ?? fallbackMeasure

  const heights = new Map<string, number>()
  for (const id of nodeById.keys()) {
    heights.set(
      id,
      options.cardHeights?.get(id) ??
        measureCardHeight(contentOf(nodeById.get(id)!), { width: cardWidth, measureText }),
    )
  }

  const laidOut = ordered.map((component) => routeComponent(component, heights, cardWidth, options.compactHeight))

  // Shelf-pack disconnected components in source order.
  let cursorX = 0
  let cursorY = 0
  let rowHeight = 0
  let width = 0
  const componentInfo: LayoutResult['components'] = []
  const placedComponents: { layout: ComponentLayout; x: number; y: number }[] = []
  for (const layout of laidOut) {
    const gap = cursorX === 0 ? 0 : componentGap
    if (cursorX > 0 && cursorX + gap + layout.width > SHELF_WIDTH) {
      cursorY += rowHeight + componentGap
      cursorX = 0
      rowHeight = 0
    }
    if (cursorX > 0) cursorX = Math.ceil((cursorX + componentGap) / 16) * 16
    placedComponents.push({ layout, x: cursorX, y: cursorY })
    componentInfo.push({
      x: cursorX,
      y: cursorY,
      width: layout.width,
      height: layout.height,
      ids: layout.ids,
    })
    cursorX += layout.width
    rowHeight = Math.max(rowHeight, layout.height)
    width = Math.max(width, cursorX)
  }
  if (!placedComponents.length) {
    return {
      width: 0,
      height: 0,
      nodes: {},
      edges: [],
      layers: [],
      components: [],
      stats: {
        nodeCount: 0,
        edgeCount: 0,
        componentCount: 0,
        layerCount: 0,
        trackCount: 0,
      },
    }
  }

  const nodes: Record<string, PlacedNode> = {}
  const edges: RoutedEdge[] = []
  const layers: LayoutResult['layers'] = []
  let trackCount = 0
  placedComponents.forEach((placed, componentIndex) => {
    const { layout, x: offsetX, y: offsetY } = placed
    for (const [id, rect] of layout.rects) {
      nodes[id] = {
        id,
        x: rect.x + offsetX,
        y: rect.y + offsetY,
        width: rect.width,
        height: rect.height,
        layer: rect.layer,
        slot: rect.slot,
        component: componentIndex,
        order: order.get(id) ?? 0,
      }
    }
    for (const edge of layout.edges) {
      edges.push({
        ...edge,
        points: edge.points.map((point) => ({ x: point.x + offsetX, y: point.y + offsetY })),
      })
    }
    for (let li = 0; li < layout.layerIds.length; li += 1) {
      const layerNodeIds = layout.layerIds[li].filter((id) => layout.rects.has(id))
      if (layerNodeIds.length) layers.push({ layer: li, component: componentIndex, ids: layerNodeIds })
    }
    trackCount = Math.max(trackCount, layout.trackCount)
  })

  return {
    width: Math.ceil(width),
    height: Math.ceil(placedComponents.reduce((max, placed) => Math.max(max, placed.y + placed.layout.height), 0)),
    nodes,
    edges,
    layers,
    components: componentInfo,
    stats: {
      nodeCount: Object.keys(nodes).length,
      edgeCount,
      componentCount: ordered.length,
      layerCount: placedComponents.reduce((max, placed) => Math.max(max, placed.layout.layerCount), 0),
      trackCount,
    },
  }
}

/* ------------------------------------------------------------------ *
 * SVG helpers (used by chart.tsx)
 * ------------------------------------------------------------------ */

export function roundedPath(points: Pt[], radius = CORNER_RADIUS): string {
  if (!points.length) return ''
  const fmt = (value: number) => {
    const rounded = Math.round(value * 10) / 10
    return Number.isInteger(rounded) ? String(rounded) : rounded.toFixed(1)
  }
  if (points.length === 1) return `M${fmt(points[0].x)} ${fmt(points[0].y)}`
  let d = `M${fmt(points[0].x)} ${fmt(points[0].y)}`
  for (let index = 1; index < points.length; index += 1) {
    const previous = points[index - 1]
    const current = points[index]
    if (index === points.length - 1) {
      d += ` L${fmt(current.x)} ${fmt(current.y)}`
      continue
    }
    const next = points[index + 1]
    const inLength = Math.hypot(current.x - previous.x, current.y - previous.y)
    const outLength = Math.hypot(next.x - current.x, next.y - current.y)
    const r = Math.max(0, Math.min(radius, inLength / 2, outLength / 2))
    if (r < 0.5) {
      d += ` L${fmt(current.x)} ${fmt(current.y)}`
      continue
    }
    const before = {
      x: current.x - ((current.x - previous.x) / (inLength || 1)) * r,
      y: current.y - ((current.y - previous.y) / (inLength || 1)) * r,
    }
    const after = {
      x: current.x + ((next.x - current.x) / (outLength || 1)) * r,
      y: current.y + ((next.y - current.y) / (outLength || 1)) * r,
    }
    d += ` L${fmt(before.x)} ${fmt(before.y)} Q${fmt(current.x)} ${fmt(current.y)} ${fmt(after.x)} ${fmt(after.y)}`
  }
  return d
}
