import { activeSavePointForMenu, type ActiveSavePoints } from './save-points'
import type { CardKind } from './node-schema'
import { displayKinds } from './presentation'
import { useCallback, useId, useLayoutEffect, useMemo, useRef, useState } from 'react'
import { useMediaQuery } from './use-media-query'
import { ChartEdges } from './chart-edges'
import { ChartMinimap } from './chart-minimap'
import { ChartZoomControls } from './chart-zoom-controls'
import type { PathOverlay } from './planner-types'
import type { GraphNode, Pt, Section } from './types'
import { coreValue, m, type Lang } from './i18n'
import { FlowchartNodeCard } from './flowchart-node-card'
import { type OptionAttribution, hasRemainingCommentBody } from './option-events'
import {
  CARD_W,
  fitCardWidth,
  computeLayout,
  roundedPath,
  type CardContent,
  type PlacedNode,
} from './layout'

type LayoutPath = {
  id: string
  d: string
  kind?: 'flow'
  from?: string
  to?: string
  points?: Pt[]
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
      const next = step > 0 ? (from === id && to) : (to === id && from)
      return next && step * (nodes[next].y - origin.y) > 0 ? [next] : []
    })
    if (neighbors.length) return neighbors.sort((a, b) =>
      step * (nodes[a].y - nodes[b].y) ||
      Math.abs(nodes[a].x - origin.x) - Math.abs(nodes[b].x - origin.x) ||
      nodes[a].x - nodes[b].x)[0]
  } else {
    const row = ids.filter(next => nodes[next].y === origin.y && step * (nodes[next].x - origin.x) > 0)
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
  return best ?? ids[ids.indexOf(id) + step]
}

const CANVAS_LEFT = 28
const CANVAS_TOP = 18

// Keep the entry and first automatic fork in horizontal view even when
// the first playable menu is farther down a different column.
function openingFrame({ layers, nodes, edges }: ReturnType<typeof computeLayout>, kinds: ReadonlyMap<string, CardKind>) {
  const entry = nodes[layers[0].ids[0]]
  const fork = layers.find(layer => layer.ids.length > 1)
  const menu = Object.values(nodes).filter(node => kinds.get(node.id) === 'selection')
    .sort((a, b) => a.y - b.y || a.x - b.x)[0]
  const choices = menu ? [menu, ...edges.filter(edge => edge.from === menu.id).map(edge => nodes[edge.to])] : [entry]
  const cards = [entry, ...(fork?.ids ?? []).map(id => nodes[id]), ...choices]
  const left = Math.min(...cards.map(card => card.x))
  const right = Math.max(...cards.map(card => card.x + card.width))
  const bottom = Math.max(...choices.map(card => card.y + card.height))
  return { width: right - left, x: (left + right) / 2, y: (choices[0].y + bottom) / 2, bottom }
}

function toChartLayout(
  layout: ReturnType<typeof computeLayout>,
  kindById: ReadonlyMap<string, CardKind>,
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
    opening: openingFrame(layout, kindById),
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
    })),
  }
}

function canvasOrigin(element: HTMLElement) {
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
  const right = element.scrollWidth - element.clientWidth - element.scrollLeft
  if (element.scrollLeft >= x && right >= x && element.scrollTop >= y) setCameraGutters(element, 0, 0)
}

export function Chart({
  data,
  attribution,
  focus,
  focusSeq = 0,
  locateSeq = 0,
  bottomSheet,
  mode = 'jump',
  zoom,
  onZoomChange,
  onSelect,
  onJump,
  jumpLabel,
  onConditionRef,
  conditionRefLabel,
  visited,
  met,
  textOf,
  badgeLabel,
  lang,
  embedded = false,
  overlay,
  savePoints,
}: {
  data: Section
  attribution: OptionAttribution
  focus: string
  focusSeq?: number
  locateSeq?: number
  bottomSheet?: HTMLElement | null
  mode?: 'jump' | 'select'
  zoom: number
  onZoomChange: (next: number) => void
  onSelect: (n: GraphNode) => void
  onJump: (j: GraphNode['jumps'][number]) => void
  jumpLabel: (j: GraphNode['jumps'][number]) => string
  onConditionRef?: (ref: { sectionId: string; nodeId: string }) => void
  conditionRefLabel?: (ref: { sectionId: string; nodeId: string }) => string
  visited: string[]
  met: string[]
  badgeLabel: (key: string, text: string) => string
  textOf: (node: GraphNode) => string
  lang: Lang
  embedded?: boolean
  overlay?: PathOverlay
  savePoints?: ActiveSavePoints
}) {
  const keyboardHintId = useId()
  const [fitMode, setFitMode] = useState<'full' | 'width'>('full')
  const [fitZoom, setFitZoom] = useState<number | null>(null)
  const [autoFit, setAutoFit] = useState(!focus)
  useLayoutEffect(() => setFitZoom(null), [data.sectionId])
  useLayoutEffect(() => {
    if (focus) {
      setAutoFit(false)
      setFitZoom(null)
    }
  }, [focus, focusSeq])

  const [hovered, setHovered] = useState('')
  const [view, setView] = useState({ x: 0, y: 0, width: 0, height: 0 })
  const pane = useRef<HTMLDivElement>(null)
  const drag = useRef<{ x: number; y: number; left: number; top: number } | null>(null)

  // The server estimates sizes. Once mounted, use unscaled border boxes so
  // font loading, localized wrapping and progress marks also move the edges.
  const [cardHeights, setCardHeights] = useState<ReadonlyMap<string, number>>()
  useLayoutEffect(() => {
    const cards = pane.current?.querySelectorAll<HTMLElement>('.node[data-node]')
    if (!cards?.length) return
    const observer = new ResizeObserver(() => {
      setCardHeights(new Map(Array.from(cards, card => [card.dataset.node!, card.offsetHeight])))
    })
    for (const card of cards) observer.observe(card, { box: 'border-box' })
    return () => observer.disconnect()
  }, [data])
  const nodeEvents = attribution.eventMarksByNode
  const kindById = useMemo(() => displayKinds(data), [data])

  const contentOf = useCallback(
    (node: GraphNode): CardContent => {
      const badges: CardContent['badges'] = []
      if (node.skipBadge) badges.push({ kind: 'untrigger', label: m[node.skipBadge]({}, { locale: lang }) })
      for (const badge of node.routeBadges) {
        const fallback = { enter: m.ui_enter, exit: m.ui_exit, untrigger: m.ui_untrigger }[badge.effect]
        badges.push({ kind: badge.effect, label: badgeLabel(badge.key, badge.label || fallback({}, { locale: lang })) })
      }
      const events = nodeEvents.get(node.id) ?? []
      for (const mark of events.slice(0, 2)) {
        badges.push({ kind: 'event', label: coreValue(lang, 'event.' + mark + '.label', mark).split(' / ')[0] })
      }
      if (events.length > 2) badges.push({ kind: 'count', label: m.ui_event_count({ count: events.length - 2 }, { locale: lang }) })
      const isDateExit = node.kind === 'date' && node.dateRole === 'exit'
      const showComment = hasRemainingCommentBody(
        node,
        attribution.pathGroupsByParent.get(node.id) ?? [],
      )
      const actions = [
        ...(activeSavePointForMenu(savePoints, node.id) ? [m.ui_save_pill({}, { locale: lang })] : []),
        ...(showComment && node.comment
          ? [m.ui_note_short({}, { locale: lang })]
          : []),
        ...(node.conditionRef && conditionRefLabel ? [conditionRefLabel(node.conditionRef)] : []),
        ...(node.returnsToReducedMenu ? [m.ui_reduced_return({}, { locale: lang })] : []),
        ...(isDateExit ? [] : (node.jumps ?? []).map((jump) => jumpLabel(jump))),
      ]
      return {
        hasIcon: true,
        title: textOf(node),
        badges,
        actions,
      }
    },
    [lang, textOf, badgeLabel, jumpLabel, conditionRefLabel, nodeEvents, attribution, savePoints],
  )

  const wide = useMediaQuery('(min-width: 960px)')
  const mobile = useMediaQuery('(max-width: 760px)')
  const [paneWidth, setPaneWidth] = useState(0)
  const mobilePaneWidth = mobile && !embedded ? paneWidth : 0
  const layout = useMemo(() => {
    try {
      const options = { contentOf, cardHeights }
      const normal = computeLayout(data, options)
      if (mobilePaneWidth) {
        const cardWidth = fitCardWidth(mobilePaneWidth - 24, openingFrame(normal, kindById).width)
        if (cardWidth < CARD_W) return toChartLayout(computeLayout(data, { ...options, cardWidth }), kindById)
      }
      return toChartLayout(normal, kindById)
    } catch (cause) {
      console.error('custom layout failed', cause)
      return null
    }
  }, [data, contentOf, cardHeights, kindById, mobilePaneWidth])

  const [showMap, setShowMap] = useState(false)
  const lastLocate = useRef(locateSeq)
  const pendingFocus = useRef<{ id: string; smooth: boolean; select: boolean; locate: boolean } | null>(null)
  const readingOrder = useMemo(() => {
    if (!layout) return []
    return Object.keys(layout.nodes).sort((left, right) => {
      const a = layout.nodes[left]
      const b = layout.nodes[right]
      return (a.layer ?? 0) - (b.layer ?? 0) || (a.order ?? 0) - (b.order ?? 0) || a.y - b.y || a.x - b.x
    })
  }, [layout])
  const dates = useMemo(() => {
    const cards = new Map(data.nodes.filter(node => node.kind === 'date' && node.dateRole !== 'exit')
      .map(node => [node.id, textOf(node)]))
    return readingOrder.filter(id => cards.has(id)).map(id => ({ id, label: cards.get(id)! }))
  }, [data, readingOrder, textOf])
  const firstNode = readingOrder[0]
  // Only scale when even the narrowest cards cannot fit the opening row.
  const initialZoom = layout && mobile && paneWidth && autoFit && zoom === 1
    ? Math.min(1, (paneWidth - 24) / layout.opening.width) : zoom
  const effectiveZoom = embedded ? 1 : (fitZoom ?? initialZoom)
  const initialNode = layout?.nodes[focus] ? focus : firstNode
  const [activeNodeId, setActiveNodeId] = useState(initialNode)
  useLayoutEffect(() => {
    if (focus) setActiveNodeId(focus)
  }, [focus, focusSeq])
  const mounted = useRef(false)
  const zoomAnchor = useRef<Pt | null>(null)
  const cancelFocus = () => {
    if (pendingFocus.current?.smooth) {
      const el = pane.current
      el?.scrollTo({ top: el.scrollTop, left: el.scrollLeft, behavior: 'instant' })
    }
    pendingFocus.current = null
  }

  // A closing sheet restores focus before the chart reflows to its new width.
  useLayoutEffect(() => {
    const locate = locateSeq !== lastLocate.current
    lastLocate.current = locateSeq
    const initial = !mounted.current
    mounted.current = true
    const restored = pane.current?.querySelector<HTMLElement>('[data-node]:focus-within')?.dataset.node
    const id = focus || (initial ? firstNode : restored)
    pendingFocus.current = id ? {
      id,
      locate,
      smooth: Boolean(focus) && !initial && (locate || mode === 'jump') && !matchMedia('(prefers-reduced-motion: reduce)').matches,
      select: !locate && !initial && (!focus || mode === 'select'),
    } : null
  }, [focus, focusSeq, locateSeq, mode, lang, firstNode])

  const visibleHeight = useCallback((element: HTMLElement) => {
    if (!bottomSheet) return element.clientHeight
    return Math.max(0, bottomSheet.getBoundingClientRect().top - element.getBoundingClientRect().top)
  }, [bottomSheet])

  function anchorZoom(next: number) {
    const el = pane.current
    if (!el || !layout || next === effectiveZoom) return
    cancelFocus()
    const origin = canvasOrigin(el)
    zoomAnchor.current = {
      x: (el.scrollLeft + el.clientWidth / 2 - origin.x) / effectiveZoom,
      y: (el.scrollTop + visibleHeight(el) / 2 - origin.y) / effectiveZoom,
    }
  }

  function changeZoom(next: number) {
    anchorZoom(next)
    setFitZoom(null)
    setAutoFit(false)
    onZoomChange(next)
  }

  useLayoutEffect(() => {
    const el = pane.current
    if (embedded || !el || !layout) return
    const center = () => {
      const request = pendingFocus.current
      const node = request && layout.nodes[request.id]
      const anchor = zoomAnchor.current
      if (!request?.locate) setCameraGutters(el, 0, 0)
      if (!anchor && !node) return
      const width = el.clientWidth
      const height = visibleHeight(el)
      if (!width || !height) return
      const opening = mobile && autoFit && !anchor && zoom === 1 ? layout.opening : undefined
      const x = opening ? opening.x : anchor ? anchor.x : node!.x + node!.width / 2
      const y = anchor ? anchor.y : node!.y + node!.height / 2
      if (request?.locate) {
        const edge = Math.min(x, layout.width - x) * effectiveZoom
        setCameraGutters(el,
          Math.max(0, width / 2 - edge - CANVAS_LEFT),
          Math.max(0, height / 2 - y * effectiveZoom - CANVAS_TOP),
        )
      }
      const origin = canvasOrigin(el)
      const centered = x * effectiveZoom + origin.x - width / 2
      // Keep the left inset when the target fits on the first screen.
      // Wide chapters can start several columns away from the origin.
      const left = wide && !anchor && !request?.locate && effectiveZoom === 1 && node &&
        origin.x + node.x + node.width + CANVAS_LEFT <= width ? 0 : Math.max(0, centered)
      // Preserve the top of the chapter when the choices clear the zoom controls.
      const top = opening && opening.bottom * effectiveZoom + CANVAS_TOP <= height - 64
        ? 0 : (opening?.y ?? y) * effectiveZoom + origin.y - height / 2
      zoomAnchor.current = null
      const margin = focus ? 0 : 12
      if (request?.select && node &&
          Math.abs(centered - el.scrollLeft) + node.width * effectiveZoom / 2 <= width / 2 - margin &&
          Math.abs(top - el.scrollTop) + node.height * effectiveZoom / 2 <= height / 2 - margin) return
      el.scrollTo({ left, top, behavior: request?.smooth ? 'smooth' : 'instant' })
    }
    center()
    const frame = requestAnimationFrame(center)
    const observer = new ResizeObserver(center)
    observer.observe(el)
    if (bottomSheet) observer.observe(bottomSheet)
    return () => {
      cancelAnimationFrame(frame)
      observer.disconnect()
    }
  }, [layout, effectiveZoom, embedded, focus, focusSeq, locateSeq, mode, lang, bottomSheet, visibleHeight, wide, mobile, autoFit, zoom])

  useLayoutEffect(() => {
    if (embedded) return
    const element = pane.current
    if (!element || !layout) return
    const update = () => {
      if (!pendingFocus.current && !drag.current) releaseCameraGutters(element)
      setPaneWidth(element.clientWidth)
      const origin = canvasOrigin(element)
      const left = (element.scrollLeft - origin.x) / effectiveZoom
      const top = (element.scrollTop - origin.y) / effectiveZoom
      const width = element.clientWidth / effectiveZoom
      const height = visibleHeight(element) / effectiveZoom
      setFitMode((element.clientHeight - 48) / layout.height >= 0.45 ? 'full' : 'width')
      const x0 = Math.max(0, left)
      const y0 = Math.max(0, top)
      const x1 = Math.min(layout.width, left + width)
      const y1 = Math.min(layout.height, top + height)
      setView({
        x: x0,
        y: y0,
        width: Math.max(0, x1 - x0),
        height: Math.max(0, y1 - y0),
      })
    }
    update()
    let frame = 0
    const onScroll = () => {
      cancelAnimationFrame(frame)
      frame = requestAnimationFrame(update)
    }
    element.addEventListener('scroll', onScroll, { passive: true })
    const observer = new ResizeObserver(onScroll)
    observer.observe(element)
    if (bottomSheet) observer.observe(bottomSheet)
    return () => {
      cancelAnimationFrame(frame)
      element.removeEventListener('scroll', onScroll)
      observer.disconnect()
    }
  }, [layout, effectiveZoom, embedded, focus, bottomSheet, visibleHeight])

  function fitChart() {
    const element = pane.current
    if (!element || !layout) return
    const widthFit = Math.min((element.clientWidth - 56) / layout.width, 1)
    const heightFit = Math.min((element.clientHeight - 48) / layout.height, 1)
    const next = fitMode === 'full' ? Math.min(widthFit, heightFit) : Math.max(widthFit, 0.35)
    anchorZoom(next)
    setFitZoom(next)
  }

  function centerChart(graphX: number, graphY: number, behavior: ScrollBehavior = 'auto') {
    const element = pane.current
    if (!element || !layout) return
    cancelFocus()
    const origin = canvasOrigin(element)
    element.scrollTo({
      left: graphX * effectiveZoom + origin.x - element.clientWidth / 2,
      top: graphY * effectiveZoom + origin.y - visibleHeight(element) / 2,
      behavior,
    })
  }

  if (!layout) return <p role="alert">{m.ui_load_failed({}, { locale: lang })}</p>
  return (
    <div
      className={embedded ? 'chart-shell motion-content relative w-full' : 'chart-shell motion-content relative flex min-h-0 flex-1 flex-col'}
      data-engine="custom"
    >
      <span id={keyboardHintId} className={embedded ? 'sr-only top-0 left-0' : 'chart-keyboard-hint sr-only top-0 left-0'}>
        {m.ui_chart_keyboard_hint({}, { locale: lang })}
      </span>
      <div
        className={
          embedded
            ? 'viewport chart-canvas-bg w-full overflow-x-auto'
            : 'viewport chart-canvas-bg size-full select-none cursor-grab overflow-auto overscroll-contain active:cursor-grabbing'
        }
        ref={pane}
        role="region"
        aria-label={m.ui_chart_aria({}, { locale: lang })}
        aria-describedby={keyboardHintId}
        tabIndex={embedded ? undefined : 0}
        onFocus={event => {
          cancelFocus()
          const id = event.target.closest<HTMLElement>('[data-node]')?.dataset.node
          if (id) setActiveNodeId(id)
        }}
        onWheel={cancelFocus}
        onTouchMove={cancelFocus}
        onKeyDown={event => {
          if (/^(Arrow|Page|Home|End| )/.test(event.key)) cancelFocus()
          if (event.altKey || event.ctrlKey || event.metaKey || event.shiftKey ||
              !/^(Arrow(Down|Up|Left|Right)|Home|End)$/.test(event.key)) return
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
            left: rect.left + rect.width / 2 - bounds.left - viewport.clientWidth / 2,
            top: rect.top + rect.height / 2 - bounds.top - height / 2,
            behavior: 'instant',
          })
        }}
        onPointerDown={(e) => {
          cancelFocus()
          if (
            embedded ||
            e.pointerType !== 'mouse' ||
            e.button !== 0 ||
            (e.target as Element).closest('.node, button')
          )
            return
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
        onLostPointerCapture={event => {
          if (drag.current) releaseCameraGutters(event.currentTarget)
          drag.current = null
        }}
      >
        <div
          style={{
            boxSizing: 'content-box',
            width: layout.width * effectiveZoom + 56,
            marginInline: 'auto',
            overflow: 'clip',
            height: embedded ? layout.height + 40 : `calc(${layout.height * effectiveZoom + CANVAS_TOP}px + 50% + var(--sheet-space, 0px))`,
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
              const primary = () => {
                const jump = node.jumps?.find((link) => link.kind !== 'retry')
                if (jump && isDateExit && node.jumps.length === 1) onJump(jump)
                else onSelect(node)
              }
              const isDateExit = node.kind === 'date' && node.dateRole === 'exit'
              const isVisited = visited.includes(node.id)
              const isMet = met.includes(node.id)
              const showComment = hasRemainingCommentBody(
                node,
                attribution.pathGroupsByParent.get(node.id) ?? [],
              )
              return (
                <FlowchartNodeCard
                  savePoint={Boolean(activeSavePointForMenu(savePoints, node.id))}
                  key={node.id}
                  tabIndex={node.id === activeNodeId ? 0 : -1}
                  title={textOf(node)}
                  kind={point.kind}
                  lang={lang}
                  dateExit={isDateExit}
                  replay={node.returnsToReducedMenu || node.jumps.some(jump => jump.kind === 'menuReturn')}
                  skipBadge={node.skipBadge}
                  visited={isVisited}
                  met={isMet}
                  focusSeq={focusSeq + locateSeq}
                  focused={focus === node.id}
                  planner={point.kind === 'option' && overlay?.critical.has(node.id) ? 'critical'
                    : overlay?.nodes.has(node.id) ? 'path' : overlay?.traps.has(node.id) ? 'trap' : undefined}
                  badges={node.routeBadges.map((badge) => ({
                    ...badge,
                    label: badgeLabel(badge.key, badge.label),
                  }))}
                  events={nodeEvents.get(node.id)}
                  hasComment={showComment}
                  sourceLink={
                    node.conditionRef && onConditionRef && conditionRefLabel
                      ? {
                          label: conditionRefLabel(node.conditionRef),
                          onJump: () => onConditionRef(node.conditionRef!),
                        }
                      : undefined
                  }
                  jumps={[
                    ...node.jumps.map(jump => ({ label: jumpLabel(jump), onJump: () => onJump(jump) })),
                    ...(node.returnsToReducedMenu ? [{
                      label: m.ui_reduced_return({}, { locale: lang }),
                      onJump: () => onJump({
                        kind: 'menuReturn', internal: true,
                        target: { sectionId: data.sectionId, nodeId: data.edges.find(e => e.to === node.id)!.from },
                      }),
                    }] : []),
                  ]}
                  onPrimary={primary}
                  onComment={showComment && node.comment ? () => onSelect(node) : undefined}
                  onMouseEnter={() => setHovered(node.id)}
                  onMouseLeave={() => setHovered((cur) => (cur === node.id ? '' : cur))}
                  style={{
                    left: point.x,
                    top: point.y,
                    width: point.width,
                  }}
                  data={{
                    node: node.id,
                    layer: point.layer,
                    order: point.order,
                    component: point.component,
                    met: isMet,
                  }}
                />
              )
            })}
          </div>
        </div>
      </div>
      {!embedded && (
        <>
          <ChartZoomControls lang={lang} zoom={effectiveZoom} changeZoom={changeZoom} onFit={fitChart}
            fitMode={fitMode} dates={dates} onDate={id => {
              const node = layout.nodes[id]
              setActiveNodeId(id)
              centerChart(node.x + node.width / 2, node.y + node.height / 2,
                matchMedia('(prefers-reduced-motion: reduce)').matches ? 'instant' : 'smooth')
            }}
            showMap={showMap} setShowMap={setShowMap} />
          <ChartMinimap lang={lang} layout={layout} focus={focus} view={view} showMap={showMap}
            pane={pane} cancelFocus={cancelFocus} onCenter={centerChart} />
        </>
      )}
    </div>
  )
}
