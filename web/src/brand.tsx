import { useId } from 'react'
import { cn } from '@/lib/utils'

/**
 * Delicate vector Light Orb (光の玉) emblem inspired by CLANNAD's iconic
 * floating orbs of light.
 */
export function LightOrbMark({
  size = 22,
  className,
}: {
  size?: number
  className?: string
}) {
  const id = useId().replace(/:/g, '')
  return <LightOrbSvg id={id} size={size} className={className} />
}

export function LightOrbSvg({ id, size, className }: { id: string; size: number; className?: string }) {
  const haloId = `orb-halo-${id}`
  const coreId = `orb-core-${id}`

  return (
    <svg
      width={size}
      height={size}
      viewBox="0 0 28 28"
      fill="none"
      aria-hidden="true"
      className={cn('shrink-0', className)}
    >
      <defs>
        <radialGradient id={haloId} cx="50%" cy="50%" r="50%">
          <stop offset="0%" stopColor="#fde69a" stopOpacity="0.95" />
          <stop offset="48%" stopColor="#f3be4f" stopOpacity="0.42" />
          <stop offset="100%" stopColor="#f3be4f" stopOpacity="0" />
        </radialGradient>
        <radialGradient id={coreId} cx="38%" cy="35%" r="65%">
          <stop offset="0%" stopColor="#ffffff" />
          <stop offset="55%" stopColor="#fff4cf" />
          <stop offset="100%" stopColor="#e8a735" />
        </radialGradient>
      </defs>
      <circle cx="14" cy="14" r="13" fill={`url(#${haloId})`} />
      <circle
        cx="14"
        cy="14"
        r="6.2"
        fill={`url(#${coreId})`}
        stroke="#d89727"
        strokeOpacity="0.45"
        strokeWidth="0.75"
      />
      <circle cx="12.1" cy="11.9" r="1.7" fill="#ffffff" fillOpacity="0.92" />
    </svg>
  )
}

export function DangoMark({ size = 22, className }: { size?: number; className?: string }) {
  const id = useId().replace(/:/g, '')
  return <DangoSvg id={id} size={size} className={className} />
}

const dangoColors = {
  sakura: { fill: '#f5c6d6', blush: '#eb90ad', blushOpacity: 0.6 },
  sky: { fill: '#bce0f7', blush: '#eb98b4', blushOpacity: 0.45 },
  cream: { fill: '#f7e2a0', blush: '#eb98b4', blushOpacity: 0.5 },
}

export function DangoSvg({
  id, size, className, tone = 'sakura', facing = 'right',
}: {
  id: string
  size: number
  className?: string
  tone?: keyof typeof dangoColors
  facing?: 'right' | 'left'
}) {
  const { fill, blush, blushOpacity } = dangoColors[tone]
  return (
    <svg
      id={`dango-${id}`}
      width={size}
      height={size}
      viewBox="0 0 32 32"
      aria-hidden="true"
      className={cn('shrink-0', className)}
    >
      <g transform={facing === 'left' ? 'translate(32 0) scale(-1 1)' : undefined}>
        <path
          d="M15.8 6.6 C8.0 6.6 2 11.4 2 19.2 C2 24.3 6.2 25.8 16 25.8 C25.8 25.8 30 24.3 30 19.2 C30 11.4 23.8 6.6 15.8 6.6 Z"
          fill={fill}
        />
        <ellipse cx="14.2" cy="18.1" rx="1.9" ry="1.55" fill={blush} opacity={blushOpacity} />
        <ellipse cx="26.1" cy="17.9" rx="1.65" ry="1.4" fill={blush} opacity={blushOpacity} />
        <g stroke="#4e3d42" strokeLinecap="round" strokeWidth="1.15">
          <path d="M18.4 11.4 L19.0 16.0" />
          <path d="M22.5 11.5 L23.0 15.9" />
        </g>
      </g>
    </svg>
  )
}

export function BrandWordmark({
  compact = false,
  className,
}: {
  compact?: boolean
  className?: string
}) {
  return (
    <span className={cn('inline-flex items-center gap-2 max-[380px]:gap-1.5', className)}>
      <DangoMark size={compact ? 21 : 25} />
      <span
        className={cn(
          'font-sans font-light uppercase text-[var(--ink-primary)] select-none',
          compact
            ? 'text-[1.04rem] tracking-[0.2em] max-[380px]:text-[0.94rem] max-[380px]:tracking-[0.13em]'
            : 'text-[1.18rem] tracking-[0.28em]',
        )}
      >
        CLANNAD.MOE
      </span>
    </span>
  )
}
