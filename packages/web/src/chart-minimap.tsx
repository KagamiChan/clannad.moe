import { memo, useId, useLayoutEffect, useRef, useState, type RefObject } from 'react'
import { m, type Lang } from './i18n'
import { canvasOrigin, type ChartLayout } from './chart'

const KIND_FILL: Record<string, string> = {
  date: '#254d73',
  quit: '#7c3548',
  condition: '#f7e2b0',
  condition_branch: '#faf0d4',
  block: '#e5ddf5',
  selection: '#d8ebf9',
  option: '#e7f4ec',
  event: '#e2e8f0',
  orb: '#fce3a0',
}

function minimapFill(kind: string): string {
  return KIND_FILL[kind] ?? '#e8f1f8'
}

const MinimapStaticLayer = memo(function MinimapStaticLayer({ layout }: { layout: ChartLayout }) {
  return (
    <>
      {layout.paths.map((edge, index) => (
        <path
          key={'mini-' + edge.id + '-' + index}
          d={edge.d}
          fill="none"
          stroke="var(--chart-edge)"
          strokeWidth="1"
          vectorEffect="non-scaling-stroke"
          opacity="1"
        />
      ))}
      {Object.values(layout.nodes).map((node) => (
        <rect
          key={'mini-' + node.x + '-' + node.y}
          x={node.x}
          y={node.y}
          width={node.width}
          height={node.height}
          rx="4"
          fill={minimapFill(node.kind ?? '')}
          stroke="#7f97ad"
          strokeWidth="0.6"
          vectorEffect="non-scaling-stroke"
        />
      ))}
    </>
  )
})

const MinimapDynamicLayer = memo(function MinimapDynamicLayer({
  layout,
  focus,
  pane,
  effectiveZoom,
  sheet,
  visibleWidth,
  visibleHeight,
}: {
  layout: ChartLayout
  focus: string
  pane: RefObject<HTMLDivElement | null>
  effectiveZoom: number
  sheet?: HTMLElement | null
  visibleWidth: (element: HTMLElement) => number
  visibleHeight: (element: HTMLElement) => number
}) {
  const [view, setView] = useState({ x: 0, y: 0, width: 0, height: 0 })

  useLayoutEffect(() => {
    const element = pane.current
    if (!element) return
    const update = () => {
      const origin = canvasOrigin(element)
      const left = (element.scrollLeft - origin.x) / effectiveZoom
      const top = (element.scrollTop - origin.y) / effectiveZoom
      const width = visibleWidth(element) / effectiveZoom
      const height = visibleHeight(element) / effectiveZoom
      const x0 = Math.max(0, left)
      const y0 = Math.max(0, top)
      const x1 = Math.min(layout.width, left + width)
      const y1 = Math.min(layout.height, top + height)
      const w = Math.max(0, x1 - x0)
      const h = Math.max(0, y1 - y0)
      setView((previous) =>
        previous.x === x0 && previous.y === y0 && previous.width === w && previous.height === h
          ? previous
          : { x: x0, y: y0, width: w, height: h },
      )
    }
    update()
    let frame = 0
    const schedule = () => {
      cancelAnimationFrame(frame)
      frame = requestAnimationFrame(update)
    }
    element.addEventListener('scroll', schedule, { passive: true })
    const observer = new ResizeObserver(schedule)
    observer.observe(element)
    if (sheet) observer.observe(sheet)
    return () => {
      cancelAnimationFrame(frame)
      element.removeEventListener('scroll', schedule)
      observer.disconnect()
    }
  }, [pane, layout, effectiveZoom, focus, sheet, visibleWidth, visibleHeight])

  const marker = layout.nodes[focus]
  return (
    <>
      <rect
        className="minimap-view"
        x={view.x}
        y={view.y}
        width={view.width}
        height={view.height}
        fill="#c47f1722"
        stroke="var(--chart-edge-active)"
        strokeWidth="1.6"
        vectorEffect="non-scaling-stroke"
      />
      {marker && (
        <circle
          cx={marker.x + marker.width / 2}
          cy={marker.y + marker.height / 2}
          r={Math.max(layout.width / 160, layout.height / 118) * 5}
          fill="#ffad00"
          stroke="#1b5386"
          strokeWidth="2"
          vectorEffect="non-scaling-stroke"
        />
      )}
    </>
  )
})

export const ChartMinimap = memo(function ChartMinimap({
  layout,
  focus,
  effectiveZoom,
  sheet,
  visibleWidth,
  visibleHeight,
  lang,
  showMap,
  pane,
  cancelFocus,
  onCenter,
}: {
  layout: ChartLayout
  focus: string
  effectiveZoom: number
  sheet?: HTMLElement | null
  visibleWidth: (element: HTMLElement) => number
  visibleHeight: (element: HTMLElement) => number
  lang: Lang
  showMap: boolean
  pane: RefObject<HTMLDivElement | null>
  cancelFocus: () => void
  onCenter: (x: number, y: number) => void
}) {
  const minimap = useRef<SVGSVGElement>(null)
  const keyboardHintId = useId()
  const focusMinimap = (clientX: number, clientY: number) => {
    const svg = minimap.current
    if (!svg) return
    const matrix = svg.getScreenCTM()
    if (!matrix) return
    const { x: graphX, y: graphY } = new DOMPoint(clientX, clientY).matrixTransform(matrix.inverse())
    onCenter(graphX, graphY)
  }

  return (
    <div
      className="minimap absolute right-4 bottom-4 z-[2] h-[138px] w-[182px] cursor-crosshair touch-none rounded-xl border border-[var(--border-interactive)] bg-white/92 p-1 shadow-[var(--shadow-float)] backdrop-blur-md focus-visible:outline-[2.5px] focus-visible:outline-offset-2 focus-visible:outline-[var(--focus-ring)] focus-visible:shadow-[0_0_0_2px_var(--focus-halo),var(--shadow-float)] guide-mobile:right-2.5 guide-mobile:bottom-2.5 guide-mobile:h-[96px] guide-mobile:w-[126px] max-[420px]:h-[78px] max-[420px]:w-[100px]"
      data-mobile-open={showMap}
      role="region"
      aria-label={m.ui_minimap_label({}, { locale: lang })}
      aria-roledescription={m.ui_minimap_role({}, { locale: lang })}
      aria-describedby={keyboardHintId}
      tabIndex={0}
      onPointerDown={(event) => {
        if (event.pointerType === 'mouse' && event.button !== 0) return
        event.currentTarget.setPointerCapture(event.pointerId)
        focusMinimap(event.clientX, event.clientY)
      }}
      onPointerMove={(event) => {
        if (event.currentTarget.hasPointerCapture(event.pointerId)) focusMinimap(event.clientX, event.clientY)
      }}
      onPointerUp={(event) => {
        if (event.currentTarget.hasPointerCapture(event.pointerId))
          event.currentTarget.releasePointerCapture(event.pointerId)
      }}
      onKeyDown={(event) => {
        const element = pane.current
        if (!element) return
        const step = event.shiftKey ? 240 : 80
        const moves: Record<string, [number, number]> = {
          ArrowUp: [0, -step],
          ArrowDown: [0, step],
          ArrowLeft: [-step, 0],
          ArrowRight: [step, 0],
          PageUp: [0, -step * 3],
          PageDown: [0, step * 3],
          Home: [-element.scrollLeft, -element.scrollTop],
        }
        const move = moves[event.key]
        if (!move) return
        event.preventDefault()
        cancelFocus()
        element.scrollBy({ left: move[0], top: move[1], behavior: 'auto' })
      }}
    >
      <span id={keyboardHintId} className="sr-only">
        {m.ui_minimap_keyboard_hint({}, { locale: lang })}
      </span>
      <svg
        ref={minimap}
        className="block size-full rounded-lg"
        viewBox={'0 0 ' + layout.width + ' ' + layout.height}
        preserveAspectRatio="xMidYMid meet"
        aria-hidden="true"
      >
        <MinimapStaticLayer layout={layout} />
        <MinimapDynamicLayer
          layout={layout}
          focus={focus}
          pane={pane}
          effectiveZoom={effectiveZoom}
          sheet={sheet}
          visibleWidth={visibleWidth}
          visibleHeight={visibleHeight}
        />
      </svg>
    </div>
  )
})
