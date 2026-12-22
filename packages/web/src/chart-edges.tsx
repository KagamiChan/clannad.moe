import { useId } from 'react'
import type { ChartLayout } from './chart'
import type { PathOverlay } from '@clannad/core/planner-types'

export function ChartEdges({
  layout,
  activeNode,
  overlay,
}: {
  layout: ChartLayout
  activeNode: string
  overlay?: PathOverlay
}) {
  const markerPrefix = useId().replace(/:/g, '')
  const arrowId = markerPrefix + '-arrow'
  const arrowActiveId = markerPrefix + '-arrow-active'
  const arrowPlanId = markerPrefix + '-arrow-plan'
  const arrowTrapId = markerPrefix + '-arrow-trap'
  return (
    <svg
      className="pointer-events-none absolute inset-0 overflow-visible"
      width={layout.width}
      height={layout.height}
      aria-hidden="true"
    >
      <defs>
        <marker id={arrowId} markerWidth="7" markerHeight="7" refX="6" refY="3.5" orient="auto">
          <path d="M0.5 0.7 L6 3.5 L0.5 6.3 Z" fill="var(--chart-edge)" />
        </marker>
        {overlay && (
          <>
            <marker id={arrowPlanId} markerWidth="7" markerHeight="7" refX="6" refY="3.5" orient="auto">
              <path d="M0.5 0.7 L6 3.5 L0.5 6.3 Z" fill="#31745b" />
            </marker>
            <marker id={arrowTrapId} markerWidth="7" markerHeight="7" refX="6" refY="3.5" orient="auto">
              <path d="M0.5 0.7 L6 3.5 L0.5 6.3 Z" fill="#af5163" />
            </marker>
          </>
        )}
        <marker id={arrowActiveId} markerWidth="7" markerHeight="7" refX="6" refY="3.5" orient="auto">
          <path d="M0.5 0.7 L6 3.5 L0.5 6.3 Z" fill="var(--chart-edge-active)" />
        </marker>
      </defs>
      {layout.paths.map((edge, index) => {
        const highlighted = !!activeNode && (edge.from === activeNode || edge.to === activeNode)
        const onPath = overlay?.edges.has(edge.id)
        const trap = !onPath && overlay?.trapEdges.has(edge.id)
        return (
          <path
            key={edge.id + '-' + index}
            data-edge={edge.id}
            data-planner-edge={onPath ? 'path' : trap ? 'trap' : undefined}
            data-kind="flow"
            data-from={edge.from}
            data-to={edge.to}
            data-points={
              edge.points
                ? edge.points
                    .map((point) => Math.round(point.x * 10) / 10 + ',' + Math.round(point.y * 10) / 10)
                    .join(';')
                : undefined
            }
            d={edge.d}
            className={
              (highlighted ? 'edge-path is-highlighted' : 'edge-path') +
              ' transition-[stroke,stroke-width] duration-150'
            }
            shapeRendering="geometricPrecision"
            stroke={
              onPath ? '#31745b' : trap ? '#af5163' : highlighted ? 'var(--chart-edge-active)' : 'var(--chart-edge)'
            }
            strokeWidth={onPath || trap ? '2.8' : highlighted ? '2.2' : '1.6'}
            strokeDasharray={trap ? '5 4' : undefined}
            fill="none"
            markerEnd={`url(#${onPath ? arrowPlanId : trap ? arrowTrapId : highlighted ? arrowActiveId : arrowId})`}
          />
        )
      })}
    </svg>
  )
}
