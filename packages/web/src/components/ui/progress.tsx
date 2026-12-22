import type { ComponentProps } from 'react'
import * as ProgressPrimitive from '@radix-ui/react-progress'
import { cn } from '@/lib/utils'

const tones = {
  sky: 'bg-[var(--accent-sky)]',
  gold: 'bg-[var(--progress-gold)]',
  leaf: 'bg-[var(--accent-leaf)]',
}

export function Progress({
  className,
  tone = 'sky',
  value,
  max = 100,
  ...props
}: ComponentProps<typeof ProgressPrimitive.Root> & {
  tone?: keyof typeof tones
}) {
  const ratio = Math.min(1, Math.max(0, max > 0 ? (value ?? 0) / max : 0))
  return (
    <ProgressPrimitive.Root
      className={cn('h-1.5 w-full overflow-hidden rounded-full bg-[#e6eef6]', className)}
      value={value}
      max={max}
      {...props}
    >
      <ProgressPrimitive.Indicator
        className={cn('h-full rounded-full motion-safe:transition-transform motion-safe:duration-300', tones[tone])}
        style={{ transform: `translateX(${(ratio - 1) * 100}%)` }}
      />
    </ProgressPrimitive.Root>
  )
}
