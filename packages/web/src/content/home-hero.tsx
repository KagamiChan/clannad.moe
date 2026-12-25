import { Link } from '@tanstack/react-router'
import { useAtomValue, useSetAtom } from 'jotai'
import { ArrowRight, BookOpen, CornerDownRight } from 'lucide-react'
import type { ReactNode } from 'react'
import { catalogFor } from '../catalog'
import { useAsyncResource } from '../use-async-resource'
import { resolveResumeSection } from '../data-codec'
import { LANG_KEY, localeSeparator, m, type Lang } from '../i18n'
import { sectionLink } from '../manifest'
import { companionTabAtom, companionOpenAtom, lastSaveSyncAtom, plannerTargetAtom, progressAtom } from '../state'

const homeAction =
  'inline-flex h-12 min-w-0 items-center justify-center gap-2 rounded-xl border px-4 py-2.5 text-[0.9rem] font-medium no-underline! transition-colors'
const secondaryAction =
  homeAction + ' border-[var(--accent-sky-border)] bg-[var(--accent-sky-soft)]/70 text-[var(--accent-sky-deep)]! hover:border-[var(--accent-sky)]'

const NODE_ID_PATTERN = /^[a-z0-9_]+_\d+$/

const loadAchievements = () => import('../steam-achievements')
const loadResumeIndex = async (lang: Lang) => (await import('../data')).loadResumeIndex(lang)

function useResume(lang: Lang) {
  const progress = useAtomValue(progressAtom)
  const target = useAtomValue(plannerTargetAtom)
  const synced = useAtomValue(lastSaveSyncAtom)
  const { value: achievements } = useAsyncResource(loadAchievements, target || undefined)
  const achievement = achievements?.getSteamAchievement(target)
  const hasNodeProgress = progress.some((id) => NODE_ID_PATTERN.test(id))
  const needsIndex = hasNodeProgress || Boolean(target && achievements && !achievement)
  const { value: index } = useAsyncResource(loadResumeIndex, needsIndex ? lang : undefined)
  if ((target && !achievements) || (needsIndex && !index)) return

  const locale = { locale: lang }
  const planned = index && target ? index.targets[target] : undefined
  const last = index ? [...progress].reverse().find((id) => Boolean(resolveResumeSection(index, id))) : undefined
  const sectionId = (last && index ? resolveResumeSection(index, last) : undefined) || 'public/apr-14'
  if (achievement || planned) {
    const title = achievement ? achievements!.steamAchievementTitle(achievement, lang) : planned!
    return {
      sectionId,
      openPlan: true,
      title: m.ui_plan_resume({ target: title }, locale),
    }
  }
  if (last && index) {
    return {
      sectionId,
      openPlan: false,
      title: m.ui_home_resume({ chapter: index.sections[sectionId] ?? sectionId }, locale),
    }
  }
  if (synced) {
    return { sectionId, openPlan: true, title: m.ui_companion_title({}, locale) + localeSeparator(lang) + synced.fileName }
  }
}

export function HomeHero({ lang, children }: { lang: Lang; children: ReactNode }) {
  const locale = { locale: lang }
  const resume = useResume(lang)
  const setCompanionOpen = useSetAtom(companionOpenAtom)
  const setTab = useSetAtom(companionTabAtom)
  return (
    <div className="home-hero-backdrop flex flex-1 items-center justify-center px-3 py-10 sm:px-8 sm:py-8 lg:py-12">
      <article className="site-prose site-prose-home w-full max-w-[660px] rounded-2xl border border-white/85 bg-white/88 px-5 py-5 max-sm:flex max-sm:flex-col shadow-[0_18px_48px_rgba(27,43,58,0.08)] backdrop-blur-md sm:px-10 sm:py-8">
        <h1>CLANNAD</h1>
        <p className="mb-4 text-sm font-medium tracking-wide text-[var(--ink-secondary)] sm:text-base">
          {catalogFor(lang).editorial.home.cardSubtitle}
        </p>
        {children}
        <div className="home-actions mt-4 flex flex-col gap-2 border-t border-[#e8eff6]/90 pt-4 sm:flex-row sm:gap-3">
          <Link
            to="/$lang/guide/intro" params={{ lang: LANG_KEY[lang] }}
            className={homeAction + ' border-[var(--accent-sky)] bg-[var(--accent-sky)] text-white! shadow-xs hover:bg-[var(--accent-sky-deep)]'}
          >
            <BookOpen size={16} strokeWidth={2} aria-hidden="true" />
            <span>{m.ui_home_guide({}, locale)}</span>
            <ArrowRight size={15} strokeWidth={2} aria-hidden="true" />
          </Link>
          {resume ? (
            <Link
              {...sectionLink(resume.sectionId, lang)}
              onClick={event => {
                if (resume.openPlan && !event.metaKey && !event.ctrlKey && !event.shiftKey && !event.altKey) {
                  setTab('plan')
                  setCompanionOpen(true)
                }
              }}
              className={secondaryAction + ' home-continue-link'}
            >
              <CornerDownRight size={14} strokeWidth={2} className="shrink-0" aria-hidden="true" />
              <span className="truncate">
                {resume.title}
              </span>
            </Link>
          ) : (
            <Link to="/$lang/buy" params={{ lang: LANG_KEY[lang] }} className={secondaryAction}>
              {m.ui_home_buy({}, locale)}
            </Link>
          )}
        </div>
        {!resume && (
          <p className="mt-4 mb-0 text-[0.78rem] leading-relaxed text-[var(--ink-muted)]">
            {m.ui_home_hint({}, locale)}
          </p>
        )}
      </article>
    </div>
  )
}
