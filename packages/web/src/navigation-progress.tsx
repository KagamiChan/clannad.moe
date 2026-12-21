import { useRouterState } from '@tanstack/react-router'
import { useEffect, useState } from 'react'
import { cn } from '@/lib/utils'

export function NavigationProgress() {
  const pending = useRouterState({
    select: (state) => state.status === 'pending' && state.location.href !== state.resolvedLocation?.href,
  })
  const [phase, setPhase] = useState<'idle' | 'loading' | 'completing'>('idle')
  useEffect(() => {
    if (pending && phase === 'idle') {
      const timer = window.setTimeout(() => setPhase('loading'), 120)
      return () => window.clearTimeout(timer)
    }
    if (!pending && phase === 'loading') {
      setPhase('completing')
    } else if (phase === 'completing') {
      const timer = window.setTimeout(() => setPhase('idle'), 160)
      return () => window.clearTimeout(timer)
    }
  }, [pending, phase])

  return (
    <div
      aria-hidden="true"
      className={cn(
        'pointer-events-none fixed inset-x-0 top-0 z-[70] transition-opacity duration-200 motion-reduce:transition-none',
        phase === 'idle' ? 'opacity-0' : 'opacity-100',
      )}
    >
      <div
        className={cn(
          'h-[3px] origin-left bg-[linear-gradient(90deg,#1f6aa0,#3d95d1)] shadow-[0_0_8px_rgba(31,106,160,0.4)] transition-transform ease-out motion-reduce:transition-none',
          phase === 'loading' && 'scale-x-[0.88] duration-[4s]',
          phase === 'completing' && 'scale-x-100 duration-[160ms]',
          phase === 'idle' && 'scale-x-0 delay-200 duration-0',
        )}
      />
    </div>
  )
}
