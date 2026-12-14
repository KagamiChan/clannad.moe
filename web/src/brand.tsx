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

const washes = {
  sakura: { pearl: '#fffdfe', middle: '#fde2ec', base: '#f8c6d8', rim: '#eaabc1', eyes: '#634a58' },
  cream: { pearl: '#fffef7', middle: '#fff2c8', base: '#fbe4a7', rim: '#f3d284', eyes: '#806043' },
  sky: { pearl: '#f7fcff', middle: '#d8eefc', base: '#bee2fa', rim: '#a7d4f2', eyes: '#49627a' },
}

export function DangoSvg({
  id, size, className, tone = 'sakura',
}: {
  id: string
  size: number
  className?: string
  tone?: keyof typeof washes
}) {
  const wash = washes[tone]
  const pearlId = `dango-pearl-${id}`
  const sunId = `dango-sun-${id}`
  const blushId = `dango-blush-${id}`
  return (
    <svg
      width={size}
      height={size}
      viewBox="0 0 28 28"
      aria-hidden="true"
      className={cn('shrink-0', className)}
    >
      <defs>
        <radialGradient id={pearlId} cx="50%" cy="48%" r="56%" fx="33%" fy="24%">
          <stop offset="0%" stopColor={wash.pearl} />
          <stop offset="50%" stopColor={wash.middle} />
          <stop offset="82%" stopColor={wash.base} />
          <stop offset="100%" stopColor={wash.rim} />
        </radialGradient>
        <radialGradient id={sunId}>
          <stop offset="0%" stopColor="#fff8e2" stopOpacity="0.55" />
          <stop offset="100%" stopColor="#fff8e2" stopOpacity="0" />
        </radialGradient>
        <radialGradient id={blushId}>
          <stop offset="0%" stopColor="#f29ab6" stopOpacity="0.5" />
          <stop offset="100%" stopColor="#f29ab6" stopOpacity="0" />
        </radialGradient>
      </defs>
      <ellipse cx="14" cy="22.6" rx="10.5" ry="1.7" fill="#c78fa4" opacity="0.14" />
      <path
        d="M3 17.4C3 11.5 7.7 6.5 14 6.5S25 11.5 25 17.4C25 21.9 20.7 23 14 23S3 21.9 3 17.4Z"
        fill={`url(#${pearlId})`}
      />
      <ellipse cx="10.6" cy="10.7" rx="4.6" ry="2.7" transform="rotate(-25 10.6 10.7)" fill={`url(#${sunId})`} />
      <g fill={`url(#${blushId})`}>
        <ellipse cx="7.9" cy="17.2" rx="2.9" ry="1.9" />
        <ellipse cx="20.1" cy="17.2" rx="2.9" ry="1.9" />
      </g>
      <g fill={wash.eyes} opacity="0.85">
        <rect x="10.325" y="12" width="1.35" height="5" rx="0.675" />
        <rect x="16.325" y="12" width="1.35" height="5" rx="0.675" />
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
