import type { ComponentProps } from 'react'
import * as TogglePrimitive from '@radix-ui/react-toggle'
import { cva, type VariantProps } from 'class-variance-authority'
import { cn } from '@/lib/utils'

export const toggleVariants = cva(
  'inline-flex min-h-8 cursor-pointer items-center justify-center gap-1.5 border border-[var(--border-interactive)] bg-white px-1.5 py-1 text-xs font-medium text-[var(--ink-secondary)] transition-colors hover:border-[var(--accent-sky-border)] hover:bg-[var(--accent-sky-soft)]/60 data-[state=on]:border-[var(--accent-sky)] data-[state=on]:bg-[var(--accent-sky-soft)] data-[state=on]:text-[var(--accent-sky-deep)] focus-visible:outline-2 focus-visible:outline-offset-2 focus-visible:outline-ring focus-visible:shadow-[0_0_0_2px_var(--focus-halo)] disabled:pointer-events-none disabled:opacity-50',
  {
    variants: { variant: { chip: 'rounded-full', segmented: 'flex-auto rounded-lg' } },
    defaultVariants: { variant: 'chip' },
  },
)

export function Toggle({
  className,
  variant,
  ...props
}: ComponentProps<typeof TogglePrimitive.Root> & VariantProps<typeof toggleVariants>) {
  return <TogglePrimitive.Root className={cn(toggleVariants({ variant }), className)} {...props} />
}
