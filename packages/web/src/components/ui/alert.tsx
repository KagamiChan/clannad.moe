import type { ComponentProps } from 'react'
import { cva, type VariantProps } from 'class-variance-authority'
import { cn } from '@/lib/utils'

const alertVariants = cva('rounded-lg border px-2.5 py-2 text-xs leading-relaxed [overflow-wrap:anywhere]', {
  variants: {
    variant: {
      default: 'bg-[var(--bg-sidebar)] border-[var(--border-soft)]',
      info: 'bg-[var(--accent-sky-soft)]/70 border-[var(--accent-sky-border)] text-[var(--accent-sky-deep)]',
      warm: 'bg-[var(--accent-gold-soft)]/65 border-[var(--accent-gold-border)] text-[#754911]',
      success: 'bg-[var(--accent-leaf-soft)]/70 border-[#b8dfc8] text-[#1d5a3b]',
      destructive: 'bg-[var(--accent-sakura-soft)]/75 border-[#e8b9c7] text-[#8f2946]',
    },
  },
  defaultVariants: { variant: 'default' },
})

export function Alert({ variant, className, ...props }: ComponentProps<'div'> & VariantProps<typeof alertVariants>) {
  return <div role={variant === 'destructive' ? 'alert' : 'status'} className={cn(alertVariants({ variant }), className)} {...props} />
}

export function AlertTitle({ className, ...props }: ComponentProps<'h3'>) {
  return <h3 className={cn('m-0 font-semibold', className)} {...props} />
}

export function AlertDescription({ className, ...props }: ComponentProps<'div'>) {
  return <div className={cn('text-xs leading-relaxed', className)} {...props} />
}
