import * as React from 'react'
import { cva, type VariantProps } from 'class-variance-authority'
import { cn } from '@/lib/utils'

const badgeVariants = cva(
  'inline-flex items-center gap-1 rounded-full border border-transparent text-[11px] font-medium leading-tight whitespace-nowrap transition-colors [&_svg]:shrink-0',
  {
    variants: {
      size: {
        default: 'px-2 py-0.5',
        compact: 'px-[7px] py-px leading-[1.35]',
      },
      icon: { leading: '', trailing: '' },
      variant: {
        plain: '',
        trap: 'rounded-md border-2 border-dashed border-[#af5163] bg-white py-0 text-[#91394b]',
        default: 'bg-primary text-primary-foreground',
        secondary: 'bg-secondary text-secondary-foreground border-border',
        outline: 'border-border text-foreground bg-card',
        sky: 'bg-[var(--accent-sky-soft)] text-[var(--accent-sky-deep)] border-[var(--accent-sky-border)]',
        gold: 'bg-[var(--accent-gold-soft)] text-[#754911] border-[var(--accent-gold-border)]',
        leaf: 'bg-[var(--accent-leaf-soft)] text-[#1d5a3b] border-[#b8dfc8]',
        sakura: 'bg-[var(--accent-sakura-soft)] text-[#8f2946] border-[#e8b9c7]',
        enter: 'bg-[#e6f5ec] text-[#1f623f] border-[#c4e5d1]',
        exit: 'bg-[#fcebf0] text-[#a53352] border-[#f2c8d5]',
        untrigger: 'bg-[#eef3f7] text-[#4e6173] border-[#d6e0ea]',
        note: 'bg-[#eaf4fc] text-[#1f5c96] border-[#c2ddf4]',
      },
    },
    compoundVariants: [
      { size: 'default', icon: 'leading', class: 'pl-1.5 pr-2.5' },
      { size: 'default', icon: 'trailing', class: 'pl-2.5 pr-1.5' },
      { size: 'compact', icon: 'leading', class: 'pl-[6px] pr-[8px]' },
      { size: 'compact', icon: 'trailing', class: 'pl-[8px] pr-[6px]' },
    ],
    defaultVariants: {
      size: 'default',
      variant: 'secondary',
    },
  },
)

export interface BadgeProps extends React.HTMLAttributes<HTMLSpanElement>, VariantProps<typeof badgeVariants> {}

export function Badge({ className, variant, size, icon, role, ...props }: BadgeProps) {
  const effectiveRole = role ?? (props['aria-label'] || props['aria-labelledby'] ? 'img' : undefined)
  return (
    <span
      role={effectiveRole}
      data-badge-variant={variant ?? 'secondary'}
      className={cn(badgeVariants({ variant, size, icon }), className)}
      {...props}
    />
  )
}

export function EndingSafeTagBadge({
  dark,
  className,
  children,
  ...props
}: React.HTMLAttributes<HTMLSpanElement> & {
  dark?: boolean
}) {
  return (
    <Badge
      variant={dark ? 'plain' : 'gold'}
      size="compact"
      data-surface={dark ? 'dark' : 'light'}
      className={cn(
        'max-w-full wrap-anywhere whitespace-normal',
        dark && 'border-[#f2cc7b]/40 bg-[#f2cc7b]/14 text-[#fff8e8]',
        className,
      )}
      {...props}
    >
      {children}
    </Badge>
  )
}

export { badgeVariants }
