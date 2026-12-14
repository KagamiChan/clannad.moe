import { useEffect, useState } from 'react'
import { Link } from '@tanstack/react-router'
import { useAtom, useSetAtom } from 'jotai'
import { ArrowLeft, Shield, Target, X } from 'lucide-react'
import { ChapterReading } from './chapter-reading'
import type { ChapterContent } from './chapter-types'
import { maskNodeTitle } from './ending-meta'
import { coreValue, m, type Lang } from './i18n'
import { RouteIcon } from './icons'
import { sectionExists, sectionLink } from './manifest'
import { guidePanelAtom, plannerOverlayAtom, spoilerShieldAtom, type Panel } from './state'

const LAST_PUBLIC_KEY = 'clannad:lastPublicSection'

export function ChapterHeader({
  lang, heading, eyebrow, route, sectionId, chapter, switchPanel, jumpToNode, badgeLabel, overlayTitle, onShowPlan,
}: {
  lang: Lang
  heading: string
  eyebrow?: string
  route?: string
  sectionId: string
  chapter?: ChapterContent
  switchPanel: (next: Panel) => void
  jumpToNode: (section: string, id: string) => void
  badgeLabel: (key: string, text: string) => string
  overlayTitle?: string
  onShowPlan: () => void
}) {
  const locale = { locale: lang }
  const [panel, setPanel] = useAtom(guidePanelAtom)
  const [spoilerShield, setSpoilerShield] = useAtom(spoilerShieldAtom)
  const setOverlay = useSetAtom(plannerOverlayAtom)
  const [lastPublicSection, setLastPublicSection] = useState('')

  useEffect(() => {
    if (typeof window === 'undefined') return
    try {
      if (route === 'public') {
        window.sessionStorage.setItem(LAST_PUBLIC_KEY, sectionId)
        setLastPublicSection(sectionId)
      } else {
        const stored = window.sessionStorage.getItem(LAST_PUBLIC_KEY)
        setLastPublicSection(stored?.startsWith('public/') && sectionExists(stored) ? stored : '')
      }
    } catch {
      // Ignore storage access errors.
    }
  }, [route, sectionId])

  const returnPublicSection = lastPublicSection || 'public/apr-14'
  const returnPublicLabel =
    route === 'after-story'
      ? m.ui_return_school({}, locale)
      : lastPublicSection
        ? m.ui_return_public_day(
            { day: coreValue(lang, 'section.' + lastPublicSection + '.title', lastPublicSection) },
            locale,
          )
        : m.ui_return_public({}, locale)
  return (
    <div className="chapter-header relative shrink-0">
      <div className="chapter rapeseed-banner flex flex-wrap items-center justify-between gap-3 border-b border-[var(--border-soft)] px-6 py-2.5 guide-mobile:gap-1 guide-mobile:px-2.5 guide-mobile:py-1.5">
        <div className="chapter-title min-w-0 shrink-0 max-w-full">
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
        {chapter && (
          <div className="tools flex flex-wrap items-center gap-2">
            {/* Permanent Return to Common Route / School Life link on personal routes */}
            {route !== 'public' && (
              <Link
                {...sectionLink(returnPublicSection, lang)}
                resetScroll={false}
                onClick={() => switchPanel(null)}
                className="return-public-link inline-flex h-8 items-center gap-1 rounded-lg border border-[var(--border-soft)] bg-white/92 px-2.5 text-xs font-medium text-[var(--ink-secondary)] no-underline shadow-2xs transition-colors hover:border-[var(--accent-sky-border)] hover:bg-[var(--accent-sky-soft)] hover:text-[var(--accent-sky-deep)]"
              >
                <ArrowLeft size={13} strokeWidth={2} aria-hidden="true" />
                <span className="max-[359px]:sr-only">{returnPublicLabel}</span>
                <span className="hidden max-[359px]:inline" aria-hidden="true">
                  {coreValue(lang, 'section.' + returnPublicSection + '.title', returnPublicLabel)}
                </span>
              </Link>
            )}

            <ChapterReading
              key={sectionId}
              chapter={chapter}
              spoilerShield={spoilerShield}
              open={panel === 'reading'}
              badgeLabel={badgeLabel}
              maskTitle={(id, title) =>
                maskNodeTitle(id, title, lang, spoilerShield)
              }
              onJump={jumpToNode}
              onToggle={(open) => {
                if (open) switchPanel('reading')
                else setPanel((old) => (old === 'reading' ? null : old))
              }}
            />

            {/* Independent emerald Target Path status pill */}
            {overlayTitle !== undefined && (
              <div className="planner-target-pill inline-flex h-8 items-center overflow-hidden rounded-lg border border-[#8fc9ab] bg-[#ebf8f1] text-xs font-semibold text-[#1b5a3c] shadow-2xs">
                <button
                  type="button"
                  className="inline-flex h-full items-center gap-1.5 border-0 bg-transparent px-2.5 text-inherit hover:bg-[#ddf2e6]"
                  onClick={onShowPlan}
                >
                  <Target size={13} strokeWidth={2.2} aria-hidden="true" />
                  <span className="max-w-[14rem] truncate">
                    {m.ui_target_path_pill({ target: overlayTitle }, locale)}
                  </span>
                </button>
                <button
                  type="button"
                  className="planner-clear-overlay inline-flex h-full items-center justify-center border-0 border-l border-[#a8d8be] bg-transparent px-1.5 text-inherit hover:bg-[#d2ecde]"
                  aria-label={m.ui_plan_clear_overlay({}, locale)}
                  title={m.ui_plan_clear_overlay({}, locale)}
                  onClick={() => setOverlay(false)}
                >
                  <X size={13} aria-hidden="true" />
                </button>
              </div>
            )}
          </div>
        )}
      </div>
      {sectionId === 'after-story' && spoilerShield && (
        <div
          className="spoiler-banner flex items-start gap-2 border-b border-[#d4e3f0] bg-[#f3f8fd] px-6 py-1.5 text-xs text-[var(--ink-secondary)] guide-mobile:px-3.5"
          role="region"
          aria-label={m.ui_spoiler_shield({}, locale)}
        >
          <span className="flex flex-1 flex-wrap items-center justify-between gap-1.5">
            <span className="inline-flex items-center gap-1.5">
              <Shield size={13} className="shrink-0 text-[var(--accent-sky)]" aria-hidden="true" />
              <span>{m.ui_spoiler_banner_after({}, locale)}</span>
            </span>
            <button
              type="button"
              className="rounded-md border border-[var(--accent-sky-border)] bg-white px-2 py-0.5 text-xs font-medium text-[var(--accent-sky-deep)] hover:bg-[var(--accent-sky-soft)]"
              onClick={() => setSpoilerShield(false)}
            >
              {m.ui_spoiler_turn_off({}, locale)}
            </button>
          </span>
        </div>
      )}
    </div>
  )
}
