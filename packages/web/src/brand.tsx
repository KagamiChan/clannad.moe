import { useId } from 'react'
import { cn } from '@/lib/utils'

/**
 * Delicate vector Light Orb (光の玉) emblem inspired by CLANNAD's iconic
 * floating orbs of light.
 */
export function LightOrbMark({ size = 22, className }: { size?: number; className?: string }) {
  const id = useId().replace(/:/g, '')
  return <LightOrbSvg id={id} size={size} className={className} />
}

function LightOrbSvg({ id, size, className }: { id: string; size: number; className?: string }) {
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
  sakura: { fill: '#f6a5c1', shade: '#eb8dae', blush: '#e16591', eye: '#3d2b31' },
  sky: { fill: '#8ec9ef', shade: '#76b6e2', blush: '#e47da3', eye: '#2c3a48' },
  cream: { fill: '#f8d672', shade: '#ebc152', blush: '#e47da3', eye: '#46352a' },
}

export function DangoSvg({
  id,
  size,
  className,
  tone = 'sakura',
  facing = 'right',
}: {
  id: string
  size: number
  className?: string
  tone?: keyof typeof dangoColors
  facing?: 'right' | 'left'
}) {
  const { fill, shade, blush, eye } = dangoColors[tone]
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
          d="M16 6.6 C7.6 6.6 1.8 11.6 1.8 19.2 C1.8 24.6 6.5 26.4 16 26.4 C25.5 26.4 30.2 24.6 30.2 19.2 C30.2 11.6 24.4 6.6 16 6.6 Z"
          fill={fill}
        />
        <path
          d="M2.08 21.26 C5.2 23.6 10.2 24.5 16 24.5 C21.8 24.5 26.8 23.6 29.92 21.26 C28.79 25.07 24.17 26.4 16 26.4 C7.83 26.4 3.21 25.07 2.08 21.26 Z"
          fill={shade}
        />
        <ellipse cx="12.7" cy="19.3" rx="2.1" ry="1.35" fill={blush} />
        <ellipse cx="24.9" cy="19.1" rx="1.85" ry="1.25" fill={blush} />
        <path
          d="M18.36 13.12 L18.54 16.16 A0.97 0.97 0 0 1 16.59 16.28 L16.41 13.24 A0.97 0.97 0 0 1 18.36 13.12 Z"
          fill={eye}
        />
        <path
          d="M22.83 13.21 L22.96 16.16 A0.95 0.95 0 0 1 21.07 16.24 L20.94 13.29 A0.95 0.95 0 0 1 22.83 13.21 Z"
          fill={eye}
        />
      </g>
    </svg>
  )
}

export function BrandWordmark({
  variant = 'default',
  subtitle,
}: {
  variant?: 'default' | 'compact' | 'responsive'
  subtitle?: string
}) {
  const responsive = variant === 'responsive'
  return (
    <span className="inline-flex items-center gap-2 max-[380px]:gap-1.5">
      <DangoMark size={variant === 'default' ? 25 : 21} className={responsive ? 'guide-wide:size-[25px]' : undefined} />
      <span
        className={cn(
          'font-sans font-light uppercase text-[var(--ink-primary)] select-none',
          variant === 'default'
            ? 'text-[1.18rem] tracking-[0.28em]'
            : 'text-[1.04rem] tracking-[0.2em] max-[380px]:text-[0.94rem] max-[380px]:tracking-[0.13em]',
          responsive && 'guide-wide:text-[1.18rem] guide-wide:tracking-[0.28em]',
        )}
      >
        CLANNAD.MOE
      </span>
      {subtitle && (
        <span className="ml-1 hidden border-l border-[var(--border-strong)] pl-3 text-sm whitespace-nowrap text-[var(--ink-secondary)] xl:inline-flex">
          {subtitle}
        </span>
      )}
    </span>
  )
}
