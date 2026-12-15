import { useRouterState } from '@tanstack/react-router'
import { useEffect, useState } from 'react'
import { cn } from '@/lib/utils'

export function NavigationProgress() {
  const pending = useRouterState({ select: state => state.status === 'pending' || state.isLoading })
  const [visible, setVisible] = useState(false)
  useEffect(() => {
    const timer = window.setTimeout(() => setVisible(pending), pending ? 120 : 0)
    return () => window.clearTimeout(timer)
  }, [pending])

  return (
    <div aria-hidden="true" className={cn(
      'pointer-events-none fixed inset-x-0 top-0 z-[70] h-[2.5px] transition-opacity duration-200 motion-reduce:transition-none',
      visible ? 'opacity-100' : 'opacity-0',
    )}>
      <div className={cn(
        'h-full origin-left bg-[linear-gradient(90deg,#5ba4e0,#f1ca69,#eb98b4)] transition-transform ease-out motion-reduce:transition-none',
        visible ? 'scale-x-95 duration-[4s]' : 'scale-x-0 delay-200 duration-0',
      )} />
    </div>
  )
}
