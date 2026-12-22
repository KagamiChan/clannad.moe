import type { ComponentProps } from 'react'
import { cn } from '@/lib/utils'

export interface KbdProps extends ComponentProps<'kbd'> {
  decorative?: boolean
}

export function Kbd({ className, decorative = false, 'aria-hidden': ariaHidden, ...props }: KbdProps) {
  return (
    <kbd
      aria-hidden={ariaHidden ?? (decorative ? true : undefined)}
      className={cn(
        'inline-flex h-5 min-w-5 items-center justify-center rounded-md border border-[var(--border-soft)] bg-[var(--bg-sidebar)] px-1.5 font-mono text-[11px] font-medium text-[var(--ink-muted)] shadow-[0_1px_0_rgba(27,43,58,0.06)]',
        className,
      )}
      {...props}
    />
  )
}
