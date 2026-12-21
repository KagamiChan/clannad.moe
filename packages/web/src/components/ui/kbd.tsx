import type { ComponentProps } from 'react'
import { cn } from '@/lib/utils'

export function Kbd({ className, ...props }: ComponentProps<'kbd'>) {
  return (
    <kbd
      className={cn(
        'inline-flex h-5 min-w-5 items-center justify-center rounded-md border border-[var(--border-soft)] bg-[var(--bg-sidebar)] px-1.5 font-mono text-[11px] font-medium text-[var(--ink-muted)] shadow-[0_1px_0_rgba(27,43,58,0.06)]',
        className,
      )}
      {...props}
    />
  )
}
