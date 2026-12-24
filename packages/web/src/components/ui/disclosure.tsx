import type { ComponentProps, ReactNode } from 'react'
import { ChevronRight } from 'lucide-react'
import { cn } from '@/lib/utils'

export function DisclosureCard({
  summary,
  className,
  children,
  ...props
}: ComponentProps<'details'> & { summary: ReactNode }) {
  return (
    <details
      className={cn('group rounded-xl border border-[var(--border-soft)] bg-[#f8fbfe] p-3', className)}
      {...props}
    >
      <summary className="flex cursor-pointer list-none items-center gap-1 text-xs font-semibold text-[var(--ink-primary)]">
        <ChevronRight size={14} className="shrink-0 transition-transform group-open:rotate-90" aria-hidden="true" />
        <span className="min-w-0 flex-1">{summary}</span>
      </summary>
      {children}
    </details>
  )
}
