import { Badge } from '@/components/ui/badge'
import { useAtom } from 'jotai'
import { Target } from 'lucide-react'
import { ChapterReading } from './chapter-reading'
import type { ChapterContent } from './chapter-types'
import type { ActiveSavePoints } from './save-points'
import { m, type Lang } from './i18n'
import { RouteIcon } from './icons'
import { guidePanelAtom, type Panel } from './state'

export function ChapterHeader({
  lang,
  heading,
  eyebrow,
  route,
  sectionId,
  chapter,
  savePoints,
  switchPanel,
  jumpToNode,
  overlayTitle,
  onShowPlan,
}: {
  lang: Lang
  heading: string
  eyebrow?: string
  route?: string
  sectionId: string
  chapter?: ChapterContent | null
  savePoints?: ActiveSavePoints
  switchPanel: (next: Panel) => void
  jumpToNode: (section: string, id: string) => void
  overlayTitle?: string
  onShowPlan: () => void
}) {
  const locale = { locale: lang }
  const [panel, setPanel] = useAtom(guidePanelAtom)

  return (
    <div className="chapter-header relative shrink-0">
      <div className="chapter rapeseed-banner flex min-h-[68px] flex-wrap items-center justify-between gap-3 border-b border-[var(--border-soft)] px-6 py-2 guide-compact:min-h-[56px] guide-compact:gap-2 guide-compact:px-4 guide-compact:py-1.5">
        <div className="chapter-title flex min-w-0 max-w-full shrink-0 flex-col">
          {eyebrow && eyebrow !== heading && (
            <small className="chapter-eyebrow inline-flex items-center gap-1.5 text-[0.75rem] leading-none font-medium tracking-[0.02em] text-[var(--ink-muted)] guide-mobile:text-[11px]">
              {route && <RouteIcon routeId={route} size={15} className="shrink-0" />}
              <span>{eyebrow}</span>
            </small>
          )}
          <h1 className="my-0.5 text-[clamp(1.2rem,2vw,1.55rem)] leading-[1.22] font-semibold tracking-[-0.015em] text-[var(--ink-primary)]">
            {heading}
          </h1>
        </div>
        {chapter !== undefined && (
          <div className="tools flex flex-wrap items-center gap-2">
            <ChapterReading
              key={lang + ':' + sectionId}
              lang={lang}
              sectionId={sectionId}
              chapter={chapter}
              savePoints={savePoints}
              open={panel === 'reading'}
              onJump={jumpToNode}
              onToggle={(open) => {
                if (open) switchPanel('reading')
                else setPanel((old) => (old === 'reading' ? null : old))
              }}
            />

            {overlayTitle !== undefined && (
              <Badge
                variant="leaf"
                className="planner-target-pill h-8 max-w-full gap-0 rounded-lg p-0 text-xs shadow-xs"
              >
                <button
                  type="button"
                  className="inline-flex h-full min-w-0 items-center gap-1.5 rounded-lg px-2.5 hover:bg-[var(--accent-leaf)]/10"
                  aria-label={m.ui_target_path_pill({ target: overlayTitle }, locale)}
                  onClick={onShowPlan}
                >
                  <Target size={13} strokeWidth={2.2} aria-hidden="true" />
                  <span className="max-w-[14rem] truncate">{overlayTitle}</span>
                </button>
              </Badge>
            )}
          </div>
        )}
      </div>
    </div>
  )
}
