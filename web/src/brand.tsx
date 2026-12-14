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

export function DangoSvg({ id, size, className }: { id: string; size: number; className?: string }) {
  const pearlId = `dango-pearl-${id}`
  return (
    <svg
      width={size}
      height={size}
      viewBox="0 0 28 28"
      aria-hidden="true"
      className={cn('shrink-0', className)}
    >
      <defs>
        <radialGradient id={pearlId} cx="36%" cy="24%" r="78%">
          <stop offset="0%" stopColor="#fffcfd" />
          <stop offset="52%" stopColor="#ffe8ef" />
          <stop offset="88%" stopColor="#f5bfd1" />
          <stop offset="100%" stopColor="#efb0c5" />
        </radialGradient>
      </defs>
      <ellipse cx="14" cy="22.6" rx="10.5" ry="1.7" fill="#8f4a60" opacity="0.1" />
      <path
        d="M3 17.4C3 11.5 7.7 6.5 14 6.5S25 11.5 25 17.4C25 21.9 20.7 23 14 23S3 21.9 3 17.4Z"
        fill={`url(#${pearlId})`}
        stroke="#9a5068"
        strokeWidth="1.25"
      />
      <ellipse cx="9.6" cy="9.9" rx="2.3" ry="0.95" transform="rotate(-29 9.6 9.9)" fill="#ffffff" opacity="0.78" />
      <g fill="#ee8fab" opacity="0.55">
        <ellipse cx="7.9" cy="17.1" rx="2" ry="1.1" />
        <ellipse cx="20.1" cy="17.1" rx="2" ry="1.1" />
      </g>
      <g fill="#3d2834">
        <rect x="10" y="11.7" width="2" height="5.4" rx="1" />
        <rect x="16" y="11.7" width="2" height="5.4" rx="1" />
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
      <DangoMark size={compact ? 20 : 24} />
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
