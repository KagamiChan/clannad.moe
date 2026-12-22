import type { ComponentProps } from 'react'
import { cn } from '@/lib/utils'

export function Input({ className, ...props }: ComponentProps<'input'>) {
  return (
    <input
      className={cn(
        'h-9 w-full min-w-0 rounded-lg border border-[var(--border-interactive)] bg-white px-3 text-base sm:text-sm text-[var(--ink-primary)] placeholder:text-[var(--ink-placeholder)] shadow-[inset_0_1px_2px_rgba(27,43,58,0.03)] transition-colors focus-visible:border-[var(--accent-sky)] focus-visible:outline-2 focus-visible:outline-offset-2 focus-visible:outline-ring focus-visible:shadow-[0_0_0_2px_var(--focus-halo)] aria-[invalid=true]:border-[var(--destructive)] aria-[invalid=true]:focus-visible:border-[var(--destructive)] aria-[invalid=true]:focus-visible:outline-[var(--destructive)]',
        className,
      )}
      {...props}
    />
  )
}
