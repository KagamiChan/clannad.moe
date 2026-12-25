import { Badge } from '@/components/ui/badge'
import { Sparkles } from 'lucide-react'
import { m, type Lang } from './i18n'
import { LightOrbMark } from './brand'
import { EventIcon } from './icons'
import { routeOfSection } from './manifest'
import { historyLabel } from './presentation'
import type { PlannerTarget } from '@clannad/core/planner-types'
import type { PlannerTabProps } from './companion-model'
import type { PlannerDomain } from './planner-domain'

export const targetRow =
  'flex w-full items-center justify-between gap-2 rounded-xl border border-[var(--border-soft)] bg-white px-2.5 py-2 text-left transition-colors hover:border-[var(--accent-sky-border)] hover:bg-[var(--accent-sky-soft)]/30 hover:shadow-xs'

export const routeOf = (domain: PlannerDomain, id: string) =>
  routeOfSection(domain.pathPlanner.sectionOf(id))?.id ?? 'public'

export function TargetBadge({ target: { kind, eventMark }, lang }: { target: PlannerTarget; lang: Lang }) {
  const locale = { locale: lang }
  if (kind === 'orb') {
    return (
      <Badge variant="gold" className="shrink-0 p-0.5">
        <LightOrbMark size={16} />
        {m.ui_plan_reward({}, locale)}
      </Badge>
    )
  }
  if (kind === 'event') {
    const mark = eventMark
    return (
      <Badge variant="sky" className="shrink-0 p-0.5">
        {mark ? <EventIcon mark={mark} size={16} /> : <Sparkles size={13} aria-hidden="true" />}
        {m.ui_plan_event({}, locale)}
      </Badge>
    )
  }
  return (
    <Badge variant={kind === 'bad' ? 'sakura' : 'sky'} className="shrink-0 px-1.5 text-[10px] font-semibold">
      {m.ui_plan_route_ending({}, locale)}
    </Badge>
  )
}

export function EndingNote({ item, model }: { item: PlannerTarget; model: PlannerTabProps['model'] }) {
  const ending = model.domain!.endingAfter(item)
  return ending ? (
    <span className="block text-xs text-[var(--ink-secondary)]">
      {m.ui_plan_includes({ ending: model.displayTitle(ending.id) }, { locale: model.lang })}
    </span>
  ) : null
}

export function answerLabel(
  { lang, displayTitle, domain }: PlannerTabProps['model'],
  key: string,
  answer: string | null,
  site = key,
) {
  const { plannerData, pathPlanner } = domain!
  const locale = { locale: lang }
  if (!plannerData.questions[key]) return (answer === null ? m.ui_plan_history_no : m.ui_plan_history_yes)({}, locale)
  if (answer === null) return m.ui_plan_history_skip({}, locale)
  return answer === key ? m.ui_plan_menu_exit({}, locale) : displayTitle(pathPlanner.siteChoice(site, answer))
}

export function historyTitle(
  domain: PlannerDomain,
  key: string,
  displayTitle: (id: string) => string,
  chapterTitle: (id: string) => string,
  lang: Lang,
  confirmed?: { colon: string; answer: string },
) {
  const { pathPlanner, plannerData } = domain
  const parent = pathPlanner.observationParent(key)
  const date = plannerData.saveDates[key]
  const heading = date ? displayTitle(date) : chapterTitle(pathPlanner.sectionOf(key))
  return historyLabel(heading, parent && displayTitle(parent), displayTitle(key), confirmed, lang)
}
