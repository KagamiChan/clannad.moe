export function EditorialHeader({ title }: { title: string }) {
  return (
    <header className="editorial-banner relative isolate mb-6 flex min-h-[76px] items-center justify-center py-4 text-center sm:min-h-[84px]">
      <h1 className="text-[clamp(1.75rem,3.2vw,2.125rem)] leading-tight font-medium tracking-tight text-[var(--ink-primary)]">
        {title}
      </h1>
    </header>
  )
}
