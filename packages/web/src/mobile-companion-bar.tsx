import { ChevronUp, Target, X } from 'lucide-react'
import { m, type Lang } from './i18n'

export function MobileCompanionBar({
  lang,
  title,
  onExpand,
  onClose,
}: {
  lang: Lang
  title: string
  onExpand: () => void
  onClose: () => void
}) {
  const locale = { locale: lang }
  return (
    <div className="mobile-companion-bar fixed inset-x-0 bottom-0 z-(--z-sheet) hidden items-center justify-between gap-2 border-t border-[var(--border-strong)] bg-white/96 px-3.5 py-2.5 shadow-[0_-6px_22px_rgba(27,43,58,0.12)] backdrop-blur-md guide-mobile:flex">
      <button
        type="button"
        className="flex min-w-0 flex-1 items-center gap-2 border-0 bg-transparent p-0 text-left text-xs font-semibold text-[var(--ink-primary)]"
        onClick={onExpand}
      >
        <Target size={14} className="shrink-0 text-emerald-700" aria-hidden="true" />
        <span className="min-w-0 truncate">{title}</span>
        <span className="ml-auto inline-flex shrink-0 items-center gap-1 rounded-full bg-[var(--accent-sky-soft)] px-2.5 py-0.5 text-[11px] font-semibold text-[var(--accent-sky-deep)]">
          <span>{m.ui_companion_expand_checklist({}, locale)}</span>
          <ChevronUp size={13} aria-hidden="true" />
        </span>
      </button>
      <button
        type="button"
        aria-label={m.ui_companion_bar_close({}, locale)}
        className="shrink-0 rounded-md p-1 text-muted-foreground hover:bg-muted"
        onClick={onClose}
      >
        <X size={14} aria-hidden="true" />
      </button>
    </div>
  )
}
