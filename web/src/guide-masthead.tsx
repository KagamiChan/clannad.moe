import { useAtom } from 'jotai'
import { CircleHelp, Shield, ShieldOff, Sparkles } from 'lucide-react'
import { Button } from '@/components/ui/button'
import { cn } from '@/lib/utils'
import { GuideDialog } from './guide-dialog'
import { m, type Lang } from './i18n'
import { SearchSpotlight } from './search-spotlight'
import { spoilerShieldAtom, type Panel } from './state'

export function GuideMasthead({
  lang, panel, switchPanel, searchOpen, onSearchChange, jumpToNode, orbCount, hasOverlay, openCompanion,
}: {
  lang: Lang
  panel: Panel
  switchPanel: (next: Panel) => void
  searchOpen: boolean
  onSearchChange: (open: boolean) => void
  jumpToNode: (section: string, id: string) => void
  orbCount: number
  hasOverlay: boolean
  openCompanion: () => void
}) {
  const locale = { locale: lang }
  const [spoilerShield, setSpoilerShield] = useAtom(spoilerShieldAtom)
  const guideOpen = panel === 'help'
  const companionOpen = panel === 'companion'
  return (
    <div className="mast relative z-(--z-header) col-span-full flex h-11 items-center gap-2.5 border-b border-[var(--border-soft)] bg-[#fbfdff] px-4 text-[var(--ink-primary)] guide-compact:gap-1.5 guide-compact:px-2">
      <SearchSpotlight
        key={lang}
        lang={lang}
        spoilerShield={spoilerShield}
        open={searchOpen}
        onOpenChange={onSearchChange}
        onJump={jumpToNode}
      />

      <Button
        variant="mast"
        size="sm"
        className={cn(
          'spoiler-btn mast-btn mast-icon-btn whitespace-nowrap guide-compact:h-8 guide-compact:w-8 guide-compact:p-0',
          spoilerShield && 'border-[#9ed0b3] bg-[#effaf3] text-[#1b4f34]',
        )}
        title={
          spoilerShield
            ? m.ui_spoiler_shield_on({}, locale)
            : m.ui_spoiler_shield_off({}, locale)
        }
        aria-pressed={spoilerShield}
        aria-label={m.ui_spoiler_shield({}, locale)}
        onClick={() => setSpoilerShield(old => !old)}
      >
        {spoilerShield ? (
          <Shield size={15} strokeWidth={2} aria-hidden="true" />
        ) : (
          <ShieldOff size={15} strokeWidth={2} aria-hidden="true" />
        )}
        <span className="guide-compact:sr-only">{m.ui_spoiler_shield({}, locale)}</span>
      </Button>

      <GuideDialog open={guideOpen} onOpenChange={open => switchPanel(open ? 'help' : null)} lang={lang}>
        <Button
          variant="mast"
          size="sm"
          className="guide-help-btn mast-btn mast-icon-btn whitespace-nowrap guide-compact:h-8 guide-compact:w-8 guide-compact:p-0"
          title={m.ui_guide_overlay_btn({}, locale)}
          aria-expanded={guideOpen}
          aria-haspopup="dialog"
        >
          <CircleHelp size={15} strokeWidth={2} aria-hidden="true" />
          <span className="guide-compact:sr-only">{m.ui_guide_overlay_btn({}, locale)}</span>
        </Button>
      </GuideDialog>

      <Button
        variant="mast"
        size="sm"
        className="companion-btn mast-btn relative whitespace-nowrap guide-compact:h-8 guide-compact:px-2"
        title={m.ui_companion_title({}, locale)}
        aria-expanded={companionOpen}
        aria-haspopup="dialog"
        aria-label={m.ui_companion_btn_aria({ count: orbCount }, locale)}
        onClick={openCompanion}
      >
        <span className="inline-flex items-center gap-0.5 font-semibold tabular-nums text-[#9c6510]">
          <Sparkles size={13} strokeWidth={2.2} aria-hidden="true" />
          <span>{orbCount}</span>
          <span className="companion-orb-cap">/13</span>
        </span>
        <span className="companion-short hidden">{m.ui_plan_short({}, locale)}</span>
        <span className="companion-label guide-compact:sr-only">
          {m.ui_companion_title({}, locale)}
        </span>
        {hasOverlay && (
          <span
            className="companion-active-dot pointer-events-none absolute -top-0.5 -right-0.5 size-2 rounded-full bg-emerald-500 ring-2 ring-white"
            aria-hidden="true"
          />
        )}
      </Button>
    </div>
  )
}
