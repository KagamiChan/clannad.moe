import type { ComponentProps } from 'react'
import * as TabsPrimitive from '@radix-ui/react-tabs'
import { cn } from '@/lib/utils'

export function Tabs({ className, ...props }: ComponentProps<typeof TabsPrimitive.Root>) {
  return <TabsPrimitive.Root className={cn('flex min-w-0 flex-col', className)} {...props} />
}

export function TabsList({
  className,
  variant = 'segmented',
  ...props
}: ComponentProps<typeof TabsPrimitive.List> & {
  variant?: 'segmented' | 'pills'
}) {
  return (
    <TabsPrimitive.List
      className={cn(
        'flex shrink-0 gap-1 p-1',
        variant === 'segmented'
          ? 'rounded-xl border border-[var(--border-soft)] bg-[var(--bg-sidebar)]'
          : '[&>button]:rounded-full [&>button[data-state=active]]:bg-[var(--accent-sky-soft)]',
        className,
      )}
      {...props}
    />
  )
}

export function TabsTrigger({ className, ...props }: ComponentProps<typeof TabsPrimitive.Trigger>) {
  return (
    <TabsPrimitive.Trigger
      className={cn(
        'inline-flex min-w-0 flex-1 cursor-pointer items-center justify-center gap-1.5 rounded-lg px-2 py-1.5 text-[0.8rem] font-semibold text-[var(--ink-secondary)] motion-safe:transition-colors hover:text-[var(--ink-primary)] data-[state=active]:bg-white data-[state=active]:text-[var(--accent-sky-deep)] data-[state=active]:shadow-xs focus-visible:outline-2 focus-visible:outline-ring disabled:opacity-50',
        className,
      )}
      {...props}
    />
  )
}

export function TabsContent({ className, ...props }: ComponentProps<typeof TabsPrimitive.Content>) {
  return (
    <TabsPrimitive.Content
      className={cn(
        'min-w-0 focus-visible:outline-2 focus-visible:outline-offset-2 focus-visible:outline-ring',
        className,
      )}
      {...props}
    />
  )
}
