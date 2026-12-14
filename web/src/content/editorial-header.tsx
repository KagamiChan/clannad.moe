import type { ReactNode } from 'react'

export function EditorialHeader({ title, children }: { title: string; children?: ReactNode }) {
  return (
    <header className="editorial-banner relative isolate mb-6 flex min-h-24 flex-col justify-center gap-3 py-4">
      <h1 className="text-[clamp(1.75rem,3.2vw,2.125rem)] leading-tight font-medium tracking-tight text-[var(--ink-primary)]">
        {title}
      </h1>
      {children}
    </header>
  )
}
