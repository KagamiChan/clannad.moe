import type { ComponentProps } from 'react'
import { cva, type VariantProps } from 'class-variance-authority'
import { cn } from '@/lib/utils'

const cardVariants = cva(
  'min-w-0 rounded-xl border border-[var(--border-soft)] bg-card text-card-foreground shadow-[var(--shadow-card)]',
  {
    variants: {
      variant: {
        default: '',
        muted: 'bg-[var(--bg-sidebar)]',
        warm: 'border-[var(--accent-gold-border)] bg-[var(--accent-gold-soft)]/55',
        interactive: 'transition-shadow hover:border-[var(--accent-sky-border)] hover:shadow-[var(--shadow-card-hover)]',
      },
    },
    defaultVariants: { variant: 'default' },
  },
)

export function Card({ variant, className, ...props }: ComponentProps<'div'> & VariantProps<typeof cardVariants>) {
  return <div className={cn(cardVariants({ variant }), className)} {...props} />
}

export function CardHeader({ className, ...props }: ComponentProps<'div'>) {
  return <div className={cn('grid gap-1 p-3', className)} {...props} />
}

export function CardTitle({ className, ...props }: ComponentProps<'h3'>) {
  return <h3 className={cn('m-0 text-sm font-semibold', className)} {...props} />
}

export function CardDescription({ className, ...props }: ComponentProps<'p'>) {
  return <p className={cn('m-0 text-xs leading-relaxed text-muted-foreground', className)} {...props} />
}

export function CardContent({ className, ...props }: ComponentProps<'div'>) {
  return <div className={cn('px-3 pb-3', className)} {...props} />
}

export function CardFooter({ className, ...props }: ComponentProps<'div'>) {
  return <div className={cn('flex flex-wrap items-center gap-2 px-3 pb-3', className)} {...props} />
}
