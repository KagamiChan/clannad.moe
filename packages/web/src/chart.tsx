import { jumpTargetTitle } from './manifest'
import { isReplay, plannerState, type CardKind } from './node-schema'
import { displayKinds } from './presentation'
import {
  memo,
  useCallback,
  useEffectEvent,
  useId,
  useImperativeHandle,
  useLayoutEffect,
  useMemo,
  useRef,
  useState,
} from 'react'
import { useMediaQuery } from './use-media-query'
import { ChartEdges } from './chart-edges'
import { ChartMinimap } from './chart-minimap'
import { ChartZoomControls } from './chart-zoom-controls'
import { useAnnounce } from '@/components/ui/live-announcer'
import type { PathOverlay } from '@clannad/core/planner-types'
import type { GraphNode, Section } from '@clannad/core/types'
import { coreValue, m, type Lang } from './i18n'
import { FlowchartNodeCard } from './flowchart-node-card'
import type { OptionAttribution } from '@clannad/core/option-events'
import { cardSlots, type CardSlots } from './card-slots'
import {
  CARD_W,
  MIN_CARD_W,
  fitCardWidth,
  prepareLayout,
  type LayoutResult,
  roundedPath,
  type PlacedNode,
  type Pt,
} from './layout'

type LayoutPath = {
  id: string
  d: string
  kind?: 'flow'
  from?: string
  to?: string
  points?: Pt[]
  dataPoints?: string
}

export type ChartLayout = {
  width: number
  height: number
  nodes: Record<
    string,
    Pt & {
      width: number
      height: number
      layer?: number
      order?: number
      component?: number
      kind: CardKind
    }
  >
  opening: ReturnType<typeof openingFrame>
  paths: LayoutPath[]
}

function keyboardTarget({ nodes, paths }: ChartLayout, ids: string[], id: string, key: string) {
  if (key === 'Home') return ids[0]
  if (key === 'End') return ids.at(-1)

  const origin = nodes[id]
  const vertical = key === 'ArrowDown' || key === 'ArrowUp'
  const step = key === 'ArrowDown' || key === 'ArrowRight' ? 1 : -1
  // Routed edges already contract hidden nodes and omit retries and menu variants.
  if (vertical) {
    const neighbors = paths.flatMap(({ from, to }) => {
      const next = step > 0 ? from === id && to : to === id && from
      return next && step * (nodes[next].y - origin.y) > 0 ? [next] : []
    })
    if (neighbors.length)
      return neighbors.sort(
        (a, b) =>
          step * (nodes[a].y - nodes[b].y) ||
          Math.abs(nodes[a].x - origin.x) - Math.abs(nodes[b].x - origin.x) ||
          nodes[a].x - nodes[b].x,
      )[0]
  } else {
    const row = ids.filter((next) => nodes[next].y === origin.y && step * (nodes[next].x - origin.x) > 0)
    return row.sort((a, b) => step * (nodes[a].x - nodes[b].x))[0]
  }

  let best: string | undefined
  let distance = Infinity
  for (const candidate of ids) {
    const node = nodes[candidate]
    const dx = node.x - origin.x + (node.width - origin.width) / 2
    const dy = node.y - origin.y + (node.height - origin.height) / 2
    const forward = step * dy
    const offset = Math.abs(dx)
    // Ignore overlapping rows and favor aligned neighbors.
    const extent = node.height + origin.height
    if (forward < extent / 2) continue
    const score = forward + 2 * offset
    if (score < distance) {
      distance = score
      best = candidate
    }
  }
  return best
}

const CANVAS_LEFT = 28
const CANVAS_TOP = 18

const MIN_OPENING_ZOOM = 0.85

// Grow the frame from the entry outwards. When a row is wider than
// the readable viewport, keep complete cards and pan for the rest.
function openingFrame(
  { layers, nodes }: LayoutResult,
  height: number,
  available = Infinity,
  kinds?: ReadonlyMap<string, CardKind>,
) {
  const entry = nodes[layers[0].ids[0]]
  const compact = entry.width === MIN_CARD_W
  const availableHeight = (height - CANVAS_TOP) / MIN_OPENING_ZOOM
  let bottom = entry.y + entry.height
  let reachedOptions = false
  let left = entry.x
  let right = left + entry.width
  for (const layer of layers) {
    if (layer.component !== entry.component) break
    const row = layer.ids.map((id) => nodes[id])
    if (row[0].y >= availableHeight) break
    // Keep the leftmost path when a wide row needs horizontal scrolling.
    const center = (left + right) / 2
    const distance = (node: PlacedNode) => Math.abs(node.x + node.width / 2 - center)
    row.sort(compact ? (a, b) => a.x - b.x : (a, b) => distance(a) - distance(b) || b.x - a.x)
    const wideRow = (row.at(-1)!.x + entry.width - row[0].x) * MIN_OPENING_ZOOM > available
    const fitRow = compact && (!reachedOptions || wideRow)
    for (const card of row) {
      const start = Math.min(left, card.x)
      const end = Math.max(right, card.x + card.width)
      if ((end - start) * MIN_OPENING_ZOOM > available) continue
      // Fit the leading card and playable answers, without shrinking for a
      // shorter secondary branch when the main path still needs scrolling.
      if (fitRow && (card === row[0] || kinds?.get(card.id) === 'option') && card.y + card.height <= availableHeight)
        bottom = Math.max(bottom, card.y + card.height)
      left = start
      right = end
    }
    if (row.some((card) => kinds?.get(card.id) === 'option')) reachedOptions = true
  }
  return { width: right - left, x: (left + right) / 2, bottom }
}

function toChartLayout(
  layout: LayoutResult,
  kindById: ReadonlyMap<string, CardKind>,
  height: number,
  available?: number,
): ChartLayout {
  const nodes: ChartLayout['nodes'] = {}
  for (const node of Object.values(layout.nodes) as PlacedNode[]) {
    nodes[node.id] = {
      x: node.x,
      y: node.y,
      width: node.width,
      height: node.height,
      layer: node.layer,
      order: node.order,
      component: node.component,
      kind: kindById.get(node.id)!,
    }
  }
  return {
    opening: openingFrame(layout, height, available, kindById),
    width: layout.width,
    height: layout.height,
    nodes,
    paths: layout.edges.map((edge) => ({
      id: edge.id,
      d: roundedPath(edge.points),
      kind: edge.kind,
      from: edge.from,
      to: edge.to,
      points: edge.points,
      dataPoints: edge.points
        ? edge.points.map((point) => Math.round(point.x * 10) / 10 + ',' + Math.round(point.y * 10) / 10).join(';')
        : undefined,
    })),
  }
}

export function canvasOrigin(element: HTMLElement) {
  const bounds = element.getBoundingClientRect()
  const canvas = element.querySelector('.canvas')!.getBoundingClientRect()
  return { x: canvas.left - bounds.left + element.scrollLeft, y: canvas.top - bounds.top + element.scrollTop }
}

// Allow even the first row and outer columns to reach the viewport center.
// Compensate for the new gutters before starting the animated scroll.
function setCameraGutters(element: HTMLElement, x: number, y: number) {
  const content = element.firstElementChild as HTMLElement
  const padding = x || y ? `${y}px ${x}px 0px` : ''
  if (content.style.padding === padding) return
  const before = canvasOrigin(element)
  const left = element.scrollLeft - before.x
  const top = element.scrollTop - before.y
  content.style.padding = padding
  const after = canvasOrigin(element)
  element.scrollTo({ left: left + after.x, top: top + after.y, behavior: 'instant' })
}

// Wait until the view fits without the gutters. Removing them on pointer
// down would clamp the scroll position before the user has moved.
function releaseCameraGutters(element: HTMLElement) {
  const content = element.firstElementChild as HTMLElement
  if (!content.style.padding) return
  const x = parseFloat(content.style.paddingLeft)
  const y = parseFloat(content.style.paddingTop)
  // The overlay spacer already spans the full scroll range without Locate padding.
  const width = content.nextElementSibling?.clientWidth ?? content.clientWidth - 2 * x
  const left = element.scrollLeft - x
  if (left >= 0 && left + element.clientWidth <= width && element.scrollTop >= y) setCameraGutters(element, 0, 0)
}

export type ChartView = { left: number; top: number; zoom: number }

export function Chart({
  data,
  attribution,
  focus,
  focusSeq = 0,
  locateSeq = 0,
  sheet,
  detailOpen = false,
  mode = 'jump',
  zoom,
  onZoomChange,
  onReadingNode,
  readView,
  returnView,
  selection,
  onSelect,
  onJump,
  visited,
  met,
  lang,
  embedded = false,
  overlay,
  saveBadges,
}: {
  data: Section
  attribution: OptionAttribution
  focus: string
  focusSeq?: number
  locateSeq?: number
  sheet?: HTMLElement | null
  detailOpen?: boolean
  mode?: 'jump' | 'select'
  zoom: number
  onZoomChange: (next: number) => void
  onReadingNode?: (id: string | undefined) => void
  readView?: React.Ref<() => ChartView>
  returnView?: ChartView
  selection?: ChartView
  onSelect: (n: GraphNode, view: ChartView) => void
  onJump: (target: { sectionId: string; nodeId: string }) => void
  visited: string[]
  met: string[]
  lang: Lang
  embedded?: boolean
  overlay?: PathOverlay
  saveBadges?: ReadonlyMap<string, boolean>
}) {
  const keyboardHintId = useId()
  const [fitMode, setFitMode] = useState<'full' | 'width'>('full')
  const [fitZoom, setFitZoom] = useState<number | null>(null)
  const desktopSheet = useMediaQuery('(min-width: 761px)')
  const [autoFit, setAutoFit] = useState(!focus)
  const [overlaySpaceHeld, setOverlaySpaceHeld] = useState(false)
  useLayoutEffect(() => {
    setFitZoom(null)
    setOverlaySpaceHeld(false)
  }, [data.sectionId])
  useLayoutEffect(() => {
    if (focus && !desktopSheet) {
      setAutoFit(false)
      setFitZoom(null)
    }
  }, [focus, focusSeq, desktopSheet])

  const [hovered, setHovered] = useState('')
  const pane = useRef<HTMLDivElement>(null)
  const drag = useRef<{ x: number; y: number; left: number; top: number } | null>(null)
  const announce = useAnnounce()

  // The server estimates sizes. Once mounted, use unscaled border boxes so
  // font loading, localized wrapping and progress marks also move the edges.
  const [cardHeights, setCardHeights] = useState<ReadonlyMap<string, number>>()
  useLayoutEffect(() => {
    const cards = pane.current?.querySelectorAll<HTMLElement>('.node[data-node]')
    if (!cards?.length) return
    const observer = new ResizeObserver(() => {
      const measured = Array.from(cards, (card) => [card.dataset.node!, card.offsetHeight] as const)
      setCardHeights((previous) =>
        previous?.size === measured.length && measured.every(([id, height]) => previous.get(id) === height)
          ? previous
          : new Map(measured),
      )
    })
    for (const card of cards) observer.observe(card, { box: 'border-box' })
    return () => observer.disconnect()
  }, [data])
  const kindById = useMemo(() => displayKinds(data), [data])

  const contentOf = useMemo(() => {
    const slots = new Map(
      data.nodes.map((node) => [
        node.id,
        cardSlots(data, node, attribution, {
          save: saveBadges?.has(node.id) ?? false,
          ui: (key) => m[key]({}, { locale: lang }),
          event: (mark) => coreValue(lang, 'event.' + mark + '.label', mark),
          count: (count) => m.ui_event_count({ count }, { locale: lang }),
          sectionTitle: (id) => jumpTargetTitle(id, lang),
          lang,
        }),
      ]),
    )
    return (node: GraphNode) => slots.get(node.id)!
  }, [data, lang, attribution, saveBadges])

  const wide = useMediaQuery('(min-width: 960px)')
  const mobile = !wide
  const [paneWidth, setPaneWidth] = useState(0)
  const [paneHeight, setPaneHeight] = useState(0)
  const mobilePaneWidth = mobile && !embedded ? paneWidth : 0
  const place = useMemo(() => {
    try {
      return prepareLayout(data)
    } catch (cause) {
      console.error('custom layout failed', cause)
      return null
    }
  }, [data])
  // Choose a stable width from estimated heights. Feeding narrower measured
  // cards back into this decision can alternate between two column counts.
  const cardWidth = useMemo(() => {
    if (!place || !mobilePaneWidth) return CARD_W
    const normal = place({ contentOf })
    return fitCardWidth(mobilePaneWidth - 24, openingFrame(normal, paneHeight).width)
  }, [place, mobilePaneWidth, contentOf, paneHeight])
  const layout = useMemo(() => {
    if (!place) return null
    try {
      const options = cardHeights ? { attribution, cardHeights } : { contentOf }
      const placed = place({
        ...options,
        cardWidth,
        compactHeight: cardWidth === MIN_CARD_W ? (paneHeight - CANVAS_TOP) / MIN_OPENING_ZOOM : 0,
      })
      return toChartLayout(placed, kindById, paneHeight, mobilePaneWidth ? mobilePaneWidth - 24 : undefined)
    } catch (cause) {
      console.error('custom layout failed', cause)
      return null
    }
  }, [place, cardWidth, cardHeights, contentOf, attribution, kindById, mobilePaneWidth, paneHeight])

  const [showMap, setShowMap] = useState(false)
  const lastLocate = useRef(locateSeq)
  const pendingFocus = useRef<{
    id: string
    smooth: boolean
    select: boolean
    locate: boolean
    view?: ChartView
  } | null>(null)
  const readingOrder = useMemo(() => {
    if (!layout) return []
    return Object.keys(layout.nodes).sort((left, right) => {
      const a = layout.nodes[left]
      const b = layout.nodes[right]
      return (a.layer ?? 0) - (b.layer ?? 0) || (a.order ?? 0) - (b.order ?? 0) || a.y - b.y || a.x - b.x
    })
  }, [layout])
  const dates = useMemo(() => {
    const cards = new Map(
      data.nodes.filter((node) => node.kind === 'date' && node.dateRole !== 'exit').map((node) => [node.id, node.text]),
    )
    return readingOrder.filter((id) => cards.has(id)).map((id) => ({ id, label: cards.get(id)! }))
  }, [data, readingOrder])
  const firstNode = readingOrder[0]
  const initialZoom =
    layout && mobile && paneWidth && autoFit && zoom === 1
      ? Math.max(
          MIN_OPENING_ZOOM,
          Math.min(1, (paneWidth - 24) / layout.opening.width, (paneHeight - CANVAS_TOP) / layout.opening.bottom),
        )
      : zoom
  const effectiveZoom = embedded ? 1 : (fitZoom ?? initialZoom)
  const initialNode = layout?.nodes[focus] ? focus : firstNode
  const [activeNodeId, setActiveNodeId] = useState(initialNode)
  useLayoutEffect(() => {
    if (focus) setActiveNodeId(focus)
  }, [focus, focusSeq])
  const visitedSet = useMemo(() => new Set(visited), [visited])
  const metSet = useMemo(() => new Set(met), [met])

  const onSelectRef = useRef({ onSelect, effectiveZoom })
  const onJumpRef = useRef(onJump)
  useLayoutEffect(() => {
    onSelectRef.current = { onSelect, effectiveZoom }
    onJumpRef.current = onJump
  }, [onSelect, onJump, effectiveZoom])

  const currentView = useCallback(() => {
    const el = pane.current!
    return { left: el.scrollLeft, top: el.scrollTop, zoom: onSelectRef.current.effectiveZoom }
  }, [])
  useImperativeHandle(readView, () => currentView, [currentView])
  const handleSelect = useCallback(
    (node: GraphNode) => {
      onSelectRef.current.onSelect(node, currentView())
    },
    [currentView],
  )
  const handleJump = useCallback((target: { sectionId: string; nodeId: string }) => onJumpRef.current(target), [])
  const handleHoverStart = useCallback((id: string) => setHovered(id), [])
  const handleHoverEnd = useCallback((id: string) => setHovered((cur) => (cur === id ? '' : cur)), [])

  const mounted = useRef(false)
  const zoomAnchor = useRef<Pt | null>(null)
  const mobileReturn = useRef<ChartView | undefined>(undefined)
  const cancelFocus = useCallback(() => {
    mobileReturn.current = undefined
    if (pendingFocus.current?.smooth) {
      const el = pane.current
      el?.scrollTo({ top: el.scrollTop, left: el.scrollLeft, behavior: 'instant' })
    }
    pendingFocus.current = null
  }, [])

  // History state can change before the closing drawer releases its node.
  // Read the mode and breakpoint with each focus request, without treating it as another jump.
  const focusContext = useEffectEvent(() => ({ mode, desktopSheet, selection, returnView }))

  useLayoutEffect(() => {
    const { mode, desktopSheet, selection, returnView } = focusContext()
    const locate = locateSeq !== lastLocate.current
    lastLocate.current = locateSeq
    const initial = !mounted.current
    mounted.current = true
    // A mobile sheet can move the selected card into its uncovered area.
    // Return to the original chart on dismissal unless the player moved it.
    const selected = mode === 'select' && !locate ? selection : undefined
    const view = returnView ?? (desktopSheet ? selected : !focus ? mobileReturn.current : undefined)
    mobileReturn.current = !desktopSheet && focus ? selected : undefined
    if (view) setFitZoom(view.zoom)
    const restored = desktopSheet
      ? undefined
      : pane.current?.querySelector<HTMLElement>('[data-node]:focus-within')?.dataset.node
    const id = focus || (initial || view ? firstNode : restored)
    pendingFocus.current = id
      ? {
          id,
          view,
          locate,
          smooth:
            Boolean(focus) &&
            !initial &&
            (locate || mode === 'jump') &&
            !matchMedia('(prefers-reduced-motion: reduce)').matches,
          select: !locate && !initial && (!focus || mode === 'select'),
        }
      : null
  }, [focus, focusSeq, locateSeq, lang, firstNode])

  const visibleWidth = useCallback(
    (element: HTMLElement) =>
      desktopSheet && sheet ? Math.max(0, element.clientWidth - sheet.offsetWidth) : element.clientWidth,
    [sheet, desktopSheet],
  )

  const visibleHeight = useCallback(
    (element: HTMLElement) => {
      if (desktopSheet || !sheet) return element.clientHeight
      return Math.max(0, window.innerHeight - sheet.offsetHeight - element.getBoundingClientRect().top)
    },
    [sheet, desktopSheet],
  )

  const anchorZoom = useCallback(
    (next: number) => {
      const el = pane.current
      if (!el || !layout || next === effectiveZoom) return
      cancelFocus()
      const origin = canvasOrigin(el)
      zoomAnchor.current = {
        x: (el.scrollLeft + visibleWidth(el) / 2 - origin.x) / effectiveZoom,
        y: (el.scrollTop + visibleHeight(el) / 2 - origin.y) / effectiveZoom,
      }
    },
    [layout, effectiveZoom, cancelFocus, visibleWidth, visibleHeight],
  )

  const changeZoom = useCallback(
    (next: number) => {
      anchorZoom(next)
      setFitZoom(null)
      setAutoFit(false)
      onZoomChange(next)
    },
    [anchorZoom, onZoomChange],
  )

  useLayoutEffect(() => {
    const el = pane.current
    if (embedded || !el || !layout) return
    const center = () => {
      const request = pendingFocus.current
      const splitSelection = desktopSheet && request?.select && focus && sheet?.dataset.split === 'true'
      if (request?.view && !splitSelection) {
        const { left, top } = request.view
        el.scrollTo({ left, top, behavior: 'instant' })
        return
      }
      const node = request && layout.nodes[request.id]
      const anchor = zoomAnchor.current
      if (!anchor && !node) return
      // A second sheet can cover the selected card. Keep single-sheet pointer selection fixed.
      if (request?.select && desktopSheet && !splitSelection) return
      if (!request?.locate) setCameraGutters(el, 0, 0)
      const width = visibleWidth(el)
      const height = visibleHeight(el)
      if (!width || !height) return
      const opening = !focus && mobile && autoFit && !anchor && zoom === 1 ? layout.opening : undefined
      const x = opening ? opening.x : anchor ? anchor.x : node!.x + node!.width / 2
      const y = anchor ? anchor.y : node!.y + node!.height / 2
      if (request?.locate) {
        const overlay = el.clientWidth - width
        const edge = Math.min(x, layout.width - x) * effectiveZoom
        setCameraGutters(
          el,
          Math.max(0, width / 2 + overlay - edge - CANVAS_LEFT),
          Math.max(0, height / 2 - y * effectiveZoom - CANVAS_TOP),
        )
      }
      const origin = canvasOrigin(el)
      const centered = x * effectiveZoom + origin.x - width / 2
      // Keep the left inset when the target fits on the first screen.
      // Wide chapters can start several columns away from the origin.
      const left =
        wide &&
        !anchor &&
        !request?.locate &&
        effectiveZoom === 1 &&
        node &&
        origin.x + node.x + node.width + CANVAS_LEFT <= width
          ? 0
          : Math.max(0, centered)
      const top = opening ? 0 : y * effectiveZoom + origin.y - height / 2
      zoomAnchor.current = null
      const margin = focus ? 0 : 12
      if (
        request?.select &&
        node &&
        Math.abs(centered - el.scrollLeft) + (node.width * effectiveZoom) / 2 <= width / 2 - margin &&
        Math.abs(top - el.scrollTop) + (node.height * effectiveZoom) / 2 <= height / 2 - margin
      )
        return
      el.scrollTo({ left, top, behavior: request?.smooth ? 'smooth' : 'instant' })
    }
    center()
    const frame = requestAnimationFrame(center)
    const observer = new ResizeObserver(center)
    observer.observe(el)
    if (sheet) observer.observe(sheet)
    return () => {
      cancelAnimationFrame(frame)
      observer.disconnect()
    }
  }, [
    layout,
    effectiveZoom,
    embedded,
    focus,
    focusSeq,
    locateSeq,
    lang,
    sheet,
    visibleHeight,
    visibleWidth,
    desktopSheet,
    wide,
    mobile,
    autoFit,
    zoom,
  ])

  useLayoutEffect(() => {
    if (embedded) return
    const element = pane.current
    if (!element || !layout) return
    const updateScroll = () => {
      if (!pendingFocus.current && !drag.current) releaseCameraGutters(element)
      // Keep the spacer through the close render, even if Escape precedes the next scroll frame.
      // The content width includes any Locate gutters still needed by the camera.
      const naturalRight = Math.max(0, element.firstElementChild!.clientWidth - element.clientWidth)
      setOverlaySpaceHeld(desktopSheet && (!!sheet || element.scrollLeft > naturalRight + 0.5))
      if (onReadingNode && overlay) {
        const top = (element.scrollTop - canvasOrigin(element).y) / effectiveZoom
        onReadingNode(
          readingOrder.find((id) => {
            const node = layout.nodes[id]
            return node.y + node.height > top && overlay.nodes.has(id)
          }),
        )
      }
    }
    const updateResize = () => {
      setPaneWidth(element.clientWidth)
      // Keep fractional pixels for opening zoom, since card heights are already rounded.
      setPaneHeight(element.getBoundingClientRect().height)
      setFitMode((element.clientHeight - 48) / layout.height >= 0.45 ? 'full' : 'width')
      updateScroll()
    }
    updateResize()
    let scrollFrame = 0
    let resizeFrame = 0
    const onScroll = () => {
      cancelAnimationFrame(scrollFrame)
      scrollFrame = requestAnimationFrame(updateScroll)
    }
    const onResize = () => {
      cancelAnimationFrame(resizeFrame)
      resizeFrame = requestAnimationFrame(updateResize)
    }
    element.addEventListener('scroll', onScroll, { passive: true })
    const observer = new ResizeObserver(onResize)
    observer.observe(element)
    if (sheet) observer.observe(sheet)
    return () => {
      cancelAnimationFrame(scrollFrame)
      cancelAnimationFrame(resizeFrame)
      element.removeEventListener('scroll', onScroll)
      observer.disconnect()
    }
  }, [layout, effectiveZoom, embedded, focus, sheet, desktopSheet, overlay, onReadingNode, readingOrder])

  const fitChart = useCallback(() => {
    const element = pane.current
    if (!element || !layout) return
    const widthFit = Math.min((element.clientWidth - 56) / layout.width, 1)
    const heightFit = Math.min((element.clientHeight - 48) / layout.height, 1)
    const next = fitMode === 'full' ? Math.min(widthFit, heightFit) : Math.max(widthFit, 0.35)
    anchorZoom(next)
    if (!sheet) setOverlaySpaceHeld(false)
    setFitZoom(next)
    const percent = Math.round(next * 100)
    announce((fitMode === 'width' ? m.ui_zoom_fit_width_status : m.ui_zoom_fit_status)({ percent }, { locale: lang }))
  }, [layout, fitMode, anchorZoom, sheet, announce, lang])

  const centerChart = useCallback(
    (graphX: number, graphY: number, behavior: ScrollBehavior = 'auto') => {
      const element = pane.current
      if (!element || !layout) return
      cancelFocus()
      const origin = canvasOrigin(element)
      element.scrollTo({
        left: graphX * effectiveZoom + origin.x - visibleWidth(element) / 2,
        top: graphY * effectiveZoom + origin.y - visibleHeight(element) / 2,
        behavior,
      })
    },
    [layout, cancelFocus, effectiveZoom, visibleWidth, visibleHeight],
  )

  const handleDate = useCallback(
    (id: string) => {
      if (!layout) return
      const node = layout.nodes[id]
      if (!node) return
      setActiveNodeId(id)
      centerChart(
        node.x + node.width / 2,
        node.y + node.height / 2,
        matchMedia('(prefers-reduced-motion: reduce)').matches ? 'instant' : 'smooth',
      )
      const label = dates.find((d) => d.id === id)?.label
      if (label) announce(m.ui_date_jumped({ date: label }, { locale: lang }))
    },
    [layout, centerChart, dates, announce, lang],
  )

  if (!layout) return <p role="alert">{m.ui_load_failed({}, { locale: lang })}</p>
  const canvasWidth = layout.width * effectiveZoom + 2 * CANVAS_LEFT
  return (
    <div
      className={
        embedded
          ? 'chart-shell motion-content relative w-full'
          : 'chart-shell motion-content relative flex min-h-0 flex-1 flex-col'
      }
      data-engine="custom"
    >
      <span
        id={keyboardHintId}
        className={embedded ? 'sr-only top-0 left-0' : 'chart-keyboard-hint sr-only top-0 left-0'}
      >
        {m.ui_chart_keyboard_hint({}, { locale: lang })}
      </span>
      <div
        className={
          embedded
            ? 'viewport chart-canvas-bg w-full overflow-x-auto'
            : 'viewport chart-canvas-bg min-h-0 flex-1 select-none cursor-grab overflow-auto overscroll-contain active:cursor-grabbing'
        }
        ref={pane}
        role="region"
        aria-label={m.ui_chart_aria({}, { locale: lang })}
        aria-describedby={keyboardHintId}
        tabIndex={embedded ? undefined : 0}
        onFocus={(event) => {
          cancelFocus()
          const id = event.target.closest<HTMLElement>('[data-node]')?.dataset.node
          if (id) setActiveNodeId(id)
        }}
        onWheel={cancelFocus}
        onTouchMove={cancelFocus}
        onKeyDown={(event) => {
          if (/^(Arrow|Page|Home|End| )/.test(event.key)) cancelFocus()
          if (
            event.altKey ||
            event.ctrlKey ||
            event.metaKey ||
            event.shiftKey ||
            !/^(Arrow(Down|Up|Left|Right)|Home|End)$/.test(event.key)
          )
            return
          const id = (event.target as Element).closest<HTMLElement>('[data-node]')?.dataset.node
          if (!id) return
          event.preventDefault()
          event.stopPropagation()
          const next = keyboardTarget(layout, readingOrder, id, event.key)
          if (!next) return
          const viewport = event.currentTarget
          const button = viewport.querySelector<HTMLButtonElement>(`[data-node="${CSS.escape(next)}"] .node-main`)!
          button.focus({ preventScroll: true })
          if (embedded) {
            button.scrollIntoView({ block: 'nearest', inline: 'center' })
            return
          }
          const bounds = viewport.getBoundingClientRect()
          const zoomRect = viewport.parentElement?.querySelector('.zoom')?.getBoundingClientRect()
          let height = visibleHeight(viewport)
          if (zoomRect && zoomRect.height > 0) height = Math.min(height, zoomRect.top - bounds.top)
          const rect = button.getBoundingClientRect()
          viewport.scrollBy({
            left: rect.left + rect.width / 2 - bounds.left - visibleWidth(viewport) / 2,
            top: rect.top + rect.height / 2 - bounds.top - height / 2,
            behavior: 'instant',
          })
        }}
        onPointerDown={(e) => {
          if ((e.target as Element).closest('.node, button')) return
          cancelFocus()
          if (embedded || e.pointerType !== 'mouse' || e.button !== 0) return
          const element = e.currentTarget
          drag.current = {
            x: e.clientX,
            y: e.clientY,
            left: element.scrollLeft,
            top: element.scrollTop,
          }
          element.setPointerCapture(e.pointerId)
        }}
        onPointerMove={(e) => {
          const current = drag.current
          if (current) {
            e.currentTarget.scrollLeft = current.left + current.x - e.clientX
            e.currentTarget.scrollTop = current.top + current.y - e.clientY
          }
        }}
        onLostPointerCapture={(event) => {
          if (drag.current) releaseCameraGutters(event.currentTarget)
          drag.current = null
        }}
      >
        <div
          style={{
            boxSizing: 'content-box',
            width: canvasWidth,
            marginInline: 'auto',
            overflow: 'clip',
            height: embedded
              ? layout.height + 40
              : `calc(${layout.height * effectiveZoom + CANVAS_TOP}px + 50% + var(--sheet-space, 0px))`,
            position: 'relative',
          }}
        >
          <div
            className="canvas relative top-[18px] left-[28px] origin-top-left"
            style={{
              width: layout.width,
              height: layout.height,
              transform: 'scale(' + effectiveZoom + ')',
            }}
          >
            <ChartEdges layout={layout} activeNode={hovered || focus} overlay={overlay} />
            {data.nodes.map((node) => {
              const point = layout.nodes[node.id]
              if (!point) return null
              const isFocused = focus === node.id
              return (
                <ChartNodeItem
                  key={node.id}
                  node={node}
                  point={point}
                  slots={contentOf(node)}
                  lang={lang}
                  tabIndex={node.id === activeNodeId ? 0 : -1}
                  visited={visitedSet.has(node.id)}
                  met={metSet.has(node.id)}
                  focused={isFocused}
                  focusSeq={isFocused ? focusSeq + locateSeq : undefined}
                  detailOpen={isFocused && detailOpen}
                  planner={plannerState(point.kind, node.id, overlay)}
                  onSelect={handleSelect}
                  onJump={handleJump}
                  onHoverStart={handleHoverStart}
                  onHoverEnd={handleHoverEnd}
                />
              )
            })}
          </div>
        </div>
        {/* Give the rightmost column room to scroll past the overlay without moving the centered canvas. */}
        {!embedded && desktopSheet && (sheet || overlaySpaceHeld) && (
          <div
            aria-hidden
            style={{ width: `calc(max(100%, ${canvasWidth}px) + var(--sheet-width))`, height: 1, marginTop: -1 }}
          />
        )}
      </div>
      {!embedded && (
        <>
          <ChartZoomControls
            lang={lang}
            zoom={effectiveZoom}
            changeZoom={changeZoom}
            onFit={fitChart}
            fitMode={fitMode}
            dates={dates}
            onDate={handleDate}
            showMap={showMap}
            setShowMap={setShowMap}
          />
          <ChartMinimap
            lang={lang}
            layout={layout}
            focus={focus}
            effectiveZoom={effectiveZoom}
            sheet={sheet}
            visibleWidth={visibleWidth}
            visibleHeight={visibleHeight}
            showMap={showMap}
            pane={pane}
            cancelFocus={cancelFocus}
            onCenter={centerChart}
          />
        </>
      )}
    </div>
  )
}

const ChartNodeItem = memo(function ChartNodeItem({
  node,
  point,
  slots,
  lang,
  tabIndex,
  visited,
  met,
  focused,
  focusSeq,
  detailOpen,
  planner,
  onSelect,
  onJump,
  onHoverStart,
  onHoverEnd,
}: {
  node: GraphNode
  point: ChartLayout['nodes'][string]
  slots: CardSlots
  lang: Lang
  tabIndex: number
  visited: boolean
  met: boolean
  focused: boolean
  focusSeq?: number
  detailOpen: boolean
  planner?: ReturnType<typeof plannerState>
  onSelect: (n: GraphNode) => void
  onJump: (target: { sectionId: string; nodeId: string }) => void
  onHoverStart: (id: string) => void
  onHoverEnd: (id: string) => void
}) {
  const isDateExit = node.kind === 'date' && node.dateRole === 'exit'
  const jump = node.jumps?.find((link) => link.kind !== 'retry')
  const jumpsDirectly = Boolean(jump && isDateExit && node.jumps.length === 1)
  const replay = isReplay(node)

  const onPrimary = useCallback(() => {
    if (jumpsDirectly && jump) onJump(jump.target)
    else onSelect(node)
  }, [jumpsDirectly, jump, onJump, onSelect, node])

  const onComment = useCallback(() => onSelect(node), [onSelect, node])
  const onMouseEnter = useCallback(() => onHoverStart(node.id), [onHoverStart, node.id])
  const onMouseLeave = useCallback(() => onHoverEnd(node.id), [onHoverEnd, node.id])

  const style = useMemo(
    () => ({
      left: point.x,
      top: point.y,
      width: point.width,
    }),
    [point.x, point.y, point.width],
  )

  const data = useMemo(
    () => ({
      node: node.id,
      layer: point.layer,
      order: point.order,
      component: point.component,
      met,
    }),
    [node.id, point.layer, point.order, point.component, met],
  )

  return (
    <FlowchartNodeCard
      slots={slots}
      tabIndex={tabIndex}
      kind={point.kind}
      lang={lang}
      dateExit={isDateExit}
      replay={replay}
      visited={visited}
      met={met}
      focusSeq={focusSeq}
      focused={focused}
      expanded={jumpsDirectly ? undefined : detailOpen}
      planner={planner}
      onPrimary={onPrimary}
      onJump={onJump}
      onComment={onComment}
      onMouseEnter={onMouseEnter}
      onMouseLeave={onMouseLeave}
      style={style}
      data={data}
    />
  )
})
