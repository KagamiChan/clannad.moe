import { createContext, useContext, type ComponentProps } from 'react'
import * as Group from '@radix-ui/react-toggle-group'
import type { VariantProps } from 'class-variance-authority'
import { toggleVariants } from './toggle'
import { cn } from '@/lib/utils'

type Style = VariantProps<typeof toggleVariants>
const Variant = createContext<Style['variant']>('chip')

export function ToggleGroup({
  className,
  variant = 'chip',
  children,
  ...props
}: ComponentProps<typeof Group.Root> & Style) {
  return (
    <Group.Root
      className={cn(
        'flex flex-wrap gap-1',
        variant === 'segmented' && 'rounded-xl bg-[var(--bg-sidebar)] p-1',
        className,
      )}
      {...props}
    >
      <Variant.Provider value={variant}>{children}</Variant.Provider>
    </Group.Root>
  )
}

export function ToggleGroupItem({ className, ...props }: ComponentProps<typeof Group.Item>) {
  const variant = useContext(Variant)
  return <Group.Item className={cn(toggleVariants({ variant }), 'text-[11px]', className)} {...props} />
}
