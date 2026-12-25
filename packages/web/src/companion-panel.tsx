import { historyLabel } from './presentation'
import { useEffect, useMemo, useRef } from 'react'
import { useAnnounce } from '@/components/ui/live-announcer'
import { Progress } from '@/components/ui/progress'
import {
  STEAM_ACHIEVEMENTS,
  getSteamAchievement,
  achievementKey,
  presentAchievement,
  otherAchievementsProgress,
  unlockedAchievementCount,
  type SteamAchievement,
} from './steam-achievements'
import { alternativeRecoveryForStep } from './save-points'
import { Alert, AlertTitle } from '@/components/ui/alert'
import { Badge, EndingSafeTagBadge } from '@/components/ui/badge'
import { Card } from '@/components/ui/card'
import { Input } from '@/components/ui/input'
import { Toggle } from '@/components/ui/toggle'
import { ToggleGroup, ToggleGroupItem } from '@/components/ui/toggle-group'
import { DisclosureCard } from '@/components/ui/disclosure'
import { Link } from '@tanstack/react-router'
import {
  ArrowLeft,
  ArrowRight,
  Check,
  CheckCircle2,
  ChevronDown,
  Eye,
  EyeOff,
  ListChecks,
  LockKeyhole,
  Search,
  Sparkles,
  Trophy,
} from 'lucide-react'
import { Button } from '@/components/ui/button'
import { NativeSelect } from '@/components/ui/native-select'
import { cn } from '@/lib/utils'
import { coreValue, localeParens, localeSeparator, localeSlash, m, routeLabel, sectionTitle, type Lang } from './i18n'
import { CommentSegments, ReferenceToken, ReferenceLink } from './comment-body'
import { qualifyCommentLinks } from './comment-template'
import { LightOrbMark } from './brand'
import { EventIcon, RouteIcon } from './icons'
import { manifest, routeOfSection, sectionLink } from './manifest'
import { isKeyChoice, type Plan } from '@clannad/core/path-planner'
import type { PersistentGate, PlannerTarget } from '@clannad/core/planner-types'
import { FUKO_ENDINGS, MAX_ORBS, plannerClearKey, spend } from '@clannad/core/save'
import { linkClass, pivotClass, type PlannerTabProps, type PlannerControls, type PickerState } from './companion-model'
import {
  AFTER_STORY_CLEAR_SET,
  requirementKey,
  resolveTargetId,
  routeNotes,
  targetGroups,
  type PlannerDomain,
  type TargetGroup,
} from './planner-domain'

const targetRow =
  'flex w-full items-center justify-between gap-2 rounded-xl border border-[var(--border-soft)] bg-white px-2.5 py-2 text-left transition-colors hover:border-[var(--accent-sky-border)] hover:bg-[var(--accent-sky-soft)]/30 hover:shadow-xs'

const selectClass = 'w-full min-w-0'

const routeOf = (domain: PlannerDomain, id: string) => routeOfSection(domain.pathPlanner.sectionOf(id))?.id ?? 'public'

function TargetBadge({ target: { kind, eventMark }, lang }: { target: PlannerTarget; lang: Lang }) {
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

function EndingNote({ item, model }: { item: PlannerTarget; model: PlannerTabProps['model'] }) {
  const ending = model.domain!.endingAfter(item)
  return ending ? (
    <span className="block text-xs text-[var(--ink-secondary)]">
      {m.ui_plan_includes({ ending: model.displayTitle(ending.id) }, { locale: model.lang })}
    </span>
  ) : null
}

export function PlannerTab({ model, planner, picker, onTabChange }: PlannerTabProps) {
  if (picker?.home) {
    const { lang, orbCount, progress } = model
    const domain = model.domain!
    const locale = { locale: lang }
    return (
      <>
        {orbCount < MAX_ORBS && domain.orbTargets.every((item) => domain.isCompleted(item, progress)) && (
          <Alert variant="warm" data-orb-mismatch>
            {m.ui_plan_mismatch({}, locale)}
          </Alert>
        )}
        <SmartRecommendations model={model} school={planner.history.school} />
        <ChapterGoals model={model} focus={planner.focus} />
        <Button
          data-open-catalog
          className="w-full h-auto py-2 justify-start whitespace-normal text-left"
          onClick={() => model.browse('ending')}
        >
          <Search size={15} aria-hidden="true" />
          <span>
            {m.ui_plan_pick({}, locale)}
            <span className="mt-0.5 block text-xs font-normal text-muted-foreground">
              {[m.ui_detail_ending, m.ui_light_orbs, m.ui_plan_event, m.ui_steam]
                .map((label) => label({}, locale))
                .join(localeSeparator(lang))}
            </span>
          </span>
        </Button>
      </>
    )
  }
  if (picker)
    return <TargetPicker focus={planner.focus} model={model} picker={picker} school={planner.history.school} />
  const domain = model.domain!
  const achievement = getSteamAchievement(planner.target)
  if (achievement && achievement.kind !== 'target') {
    return <AchievementOverviewView model={model} item={achievement} school={planner.history.school} />
  }
  const resolvedTargetId = resolveTargetId(planner.target)
  const chosen = domain.plannerTargets.find((item) => item.id === resolvedTargetId)
  if (!chosen || !planner.plan) return null
  return (
    <ActivePlanView
      model={model}
      planner={planner}
      chosen={chosen}
      activePlan={planner.plan}
      onTabChange={onTabChange}
    />
  )
}

type PickerProps = Pick<PlannerTabProps, 'model'> & {
  picker: PickerState
  focus: string
  school: PlannerControls['history']['school']
}

const filters = ['all', 'good', 'bad', 'incomplete'] as const

function OrbRow({ item, model, school, picker }: Omit<PickerProps, 'focus'> & { item: PlannerTarget }) {
  const expanded = picker.preview === item.id
  const row = useRef<HTMLDivElement>(null)
  useEffect(() => {
    if (!expanded) return
    const frame = requestAnimationFrame(() => {
      row.current?.querySelector<HTMLButtonElement>('[data-preview-target]')?.focus({ preventScroll: true })
      row.current?.scrollIntoView({ block: 'nearest' })
    })
    return () => cancelAnimationFrame(frame)
  }, [expanded])
  const { lang, displayTitle, choose, domain, progress } = model
  const locale = { locale: lang }
  const title = displayTitle(item.id)
  return (
    <div ref={row} className="min-w-0 scroll-my-2 rounded-xl border border-[var(--border-soft)] bg-white">
      <div className="flex items-center gap-1 pr-1.5">
        <button
          type="button"
          className="flex min-w-0 flex-1 items-center gap-1.5 rounded-lg px-2 py-2 text-left hover:bg-[var(--accent-sky-soft)]"
          data-preview-target={item.id}
          aria-expanded={expanded}
          onClick={() => picker.setPreview(expanded ? undefined : item.id)}
        >
          <LightOrbMark size={16} />
          <span className="min-w-0 flex-1">
            <span className="text-[0.82rem] font-medium wrap-anywhere">{title}</span>
            <EndingNote item={item} model={model} />
          </span>
          {domain!.isCompleted(item, progress) && (
            <Badge variant="leaf" className="p-1">
              <Check size={13} aria-hidden="true" />
              <span className="sr-only">{m.ui_plan_collected({}, locale)}</span>
            </Badge>
          )}
          <span className="flex shrink-0 items-center gap-0.5 text-xs text-[var(--accent-sky-deep)]">
            {m.ui_goal_preview({}, locale)}
            <ChevronDown size={13} aria-hidden className={expanded ? 'rotate-180' : ''} />
          </span>
        </button>
        <Button
          size="sm"
          variant="mast"
          data-pick-target={item.id}
          aria-label={m.ui_plan_action({}, locale) + localeSeparator(lang) + title}
          onClick={() => choose(item.id)}
        >
          {m.ui_plan_action({}, locale)}
        </Button>
      </div>
      {expanded && <OrbRoute model={model} item={item} school={school} picker={picker} />}
    </div>
  )
}

function OrbRoute({
  model,
  item,
  school,
  active,
  picker,
}: Pick<PickerProps, 'model' | 'school'> & { item: PlannerTarget; active?: Plan; picker?: PickerState }) {
  const { lang, progress, displayTitle, domain, orbCount } = model
  const { pathPlanner, plannerClears, orbPreview } = domain!
  const locale = { locale: lang }
  const { earlier, inherited, unlock, observations, choice, gates } = useMemo(
    () => orbPreview(item, progress, school, active),
    [orbPreview, item, progress, school, active],
  )
  const route = routeLabel(lang, routeOf(domain!, item.id))
  function reference(id: string, text = displayTitle(id)) {
    return (
      <ReferenceLink
        lang={lang}
        state={{ guidePreview: picker ? { id: item.id, filter: picker.filter, query: picker.query } : true }}
        reference={{ kind: 'node', nodeId: id, sectionId: pathPlanner.sectionOf(id) }}
      >
        {text}
      </ReferenceLink>
    )
  }
  return (
    <div
      data-orb-route={item.id}
      className="mt-1 grid gap-2 border-t border-[var(--border-soft)] p-2 text-xs leading-relaxed wrap-anywhere"
    >
      <div className="flex flex-wrap items-center gap-1">
        <span className="font-semibold text-[var(--ink-secondary)]">{m.ui_goal_earned_in({}, locale)}</span>
        {reference(item.id, route)}
      </div>
      {!active && unlock !== undefined && <div>{m.ui_plan_unlock_title({ done: unlock }, locale)}</div>}
      {earlier.map((flag) => {
        const done = progress.includes(plannerClearKey(flag))
        if (active && !done) return null
        return (
          <div key={flag} data-goal-prior={done ? 'met' : 'needed'}>
            <div className="font-semibold text-[var(--ink-secondary)]">
              {(done ? m.ui_goal_prior_done : m.ui_goal_prior)({}, locale)}
            </div>
            {reference(plannerClears[flag])}
          </div>
        )
      })}
      {!active &&
        gates.map((gate) => {
          if (gate.kind !== 'progress' || gate.requirement.kind !== 'orbs' || !('minimum' in gate.requirement))
            return null
          return (
            <div key={requirementKey(gate)}>
              {m.ui_plan_orbs_min({ count: gate.requirement.minimum, held: orbCount }, locale)}
            </div>
          )
        })}
      {inherited.map((gate) => (
        <div key={gate.key}>
          <div className="font-semibold text-[var(--ink-secondary)]">{m.ui_goal_inherited({}, locale)}</div>
          {gate.accepts.map((answer, i) => (
            <span key={answer ?? 'skip'}>
              {i > 0 && localeSlash(lang)}
              {answer ? reference(answer) : m.ui_plan_history_skip({}, locale)}
            </span>
          ))}
        </div>
      ))}
      {observations.map(({ event, condition }) => (
        <div key={event} data-goal-observation={event}>
          <div className="font-semibold text-[var(--ink-secondary)]">{m.ui_goal_this_run({}, locale)}</div>
          {reference(event, displayTitle(condition))}
        </div>
      ))}
      {choice && (
        <div data-goal-choice={choice.menu}>
          <div className="font-semibold text-[var(--ink-secondary)]">{m.ui_goal_on_route({}, locale)}</div>
          {reference(choice.menu)} → {reference(choice.choice)}
        </div>
      )}
    </div>
  )
}

function TargetPicker({ model, picker, school, focus }: PickerProps) {
  const domain = model.domain!
  const { pathPlanner, orbTargets, eventTargets, endingTargets, isCompleted } = domain
  const { lang, choose, displayTitle, chapterTitle, progress } = model
  const { group, query, setQuery, filter, setFilter } = picker
  const locale = { locale: lang }
  const isTargetCompleted = (item: PlannerTarget) => isCompleted(item, progress)
  const targetsInGroup =
    group === 'achievement' ? [] : group === 'orb' ? orbTargets : group === 'event' ? eventTargets : endingTargets

  const visibleTargets = targetsInGroup.filter((item) => {
    if (filter === 'good' && item.kind !== 'good' && item.kind !== 'true') return false
    if (filter === 'bad' && item.kind !== 'bad') return false
    if (filter === 'incomplete' && isTargetCompleted(item)) return false
    return [
      displayTitle(item.id),
      routeLabel(lang, routeOf(domain, item.id)),
      chapterTitle(pathPlanner.sectionOf(item.id)),
      model.nodeIndex?.get(item.id)?.endingMeta?.safeTag,
    ].some((label) => label?.toLocaleLowerCase(lang).includes(query.trim().toLocaleLowerCase(lang)))
  })
  function pickerDisambiguation(id: string) {
    const tag = model.nodeIndex?.get(id)?.endingMeta?.safeTag
    const duplicates = targetsInGroup.filter(
      (item) =>
        displayTitle(item.id) === displayTitle(id) && model.nodeIndex?.get(item.id)?.endingMeta?.safeTag === tag,
    )
    return duplicates.length < 2
      ? ''
      : chapterTitle(pathPlanner.sectionOf(id)) +
          localeParens(lang, String(duplicates.findIndex((item) => item.id === id) + 1))
  }

  const idle = !query && filter === 'all' && group === 'ending'
  const announce = useAnnounce()
  const filteredCount =
    group === 'achievement' ? filterAchievements(model, query, filter === 'incomplete').length : visibleTargets.length
  const filterMounted = useRef(false)

  useEffect(() => {
    if (!filterMounted.current) {
      filterMounted.current = true
      return
    }
    const loc = { locale: lang }
    const message = filteredCount
      ? m.ui_plan_results_count({ count: filteredCount }, loc)
      : m.ui_plan_no_results({}, loc)
    return announce(message, { politeness: 'polite', debounceMs: 300 })
  }, [announce, filter, filteredCount, group, lang, query])
  const categoryTitles: Record<TargetGroup, string> = {
    ending: m.ui_companion_endings_tab_count({ count: endingTargets.length }, locale),
    orb: m.ui_companion_orbs_tab_count({ count: orbTargets.length }, locale),
    achievement: m.ui_steam_count({ count: STEAM_ACHIEVEMENTS.length }, locale),
    event: m.ui_companion_events_tab_count({ count: eventTargets.length }, locale),
  }

  return (
    <>
      <Button variant="ghost" size="sm" data-show-next onClick={() => model.browse('next')}>
        <ArrowLeft size={14} aria-hidden="true" />
        {m.ui_guide_next({}, locale)}
      </Button>
      <div className="space-y-2">
        {/* Multiple mode keeps button semantics. The controlled value always contains one selection. */}
        <ToggleGroup
          type="multiple"
          variant="segmented"
          className="grid grid-cols-2"
          aria-label={m.ui_plan_pick({}, locale)}
          value={[group]}
          onValueChange={(values) => {
            const next = targetGroups.find((key) => key !== group && values.includes(key))
            if (next) model.browse(next)
          }}
        >
          {targetGroups.map((key) => (
            <ToggleGroupItem key={key} value={key} data-category={key}>
              {categoryTitles[key]}
            </ToggleGroupItem>
          ))}
        </ToggleGroup>
        <div className="relative">
          <Search
            size={15}
            aria-hidden="true"
            className="pointer-events-none absolute top-1/2 left-3 -translate-y-1/2 text-muted-foreground"
          />
          <Input
            type="search"
            data-plan-target
            value={query}
            aria-label={m.ui_plan_search({}, locale)}
            placeholder={m.ui_plan_search({}, locale)}
            className="pl-9"
            onChange={(event) => {
              picker.setPreview(undefined)
              setQuery(event.target.value)
            }}
          />
        </div>
        <ToggleGroup
          type="multiple"
          aria-label={m.ui_plan_filter({}, locale)}
          value={[filter]}
          onValueChange={(values) => {
            const next = filters.find((key) => key !== filter && values.includes(key))
            if (next) setFilter(next)
          }}
        >
          {filters.map(
            (key) =>
              (group === 'ending' || key === 'all' || key === 'incomplete') && (
                <ToggleGroupItem key={key} value={key} data-plan-filter={key}>
                  {key === 'all'
                    ? m.ui_plan_all({}, locale)
                    : key === 'incomplete'
                      ? m.ui_plan_incomplete({}, locale)
                      : key === 'good'
                        ? m.ui_plan_filter_positive({}, locale)
                        : m.ui_plan_filter_bad({}, locale)}
                </ToggleGroupItem>
              ),
          )}
        </ToggleGroup>
      </div>
      {group !== 'achievement' && !visibleTargets.length && <p>{m.ui_plan_no_results({}, locale)}</p>}
      {idle && <ChapterGoals model={model} focus={focus} />}
      <div className="space-y-3" data-target-picker={group}>
        {group === 'achievement' && (
          <AchievementList model={model} query={query} incomplete={filter === 'incomplete'} />
        )}
        {manifest.routes.map((route) => {
          const items = visibleTargets.filter((item) => routeOfSection(pathPlanner.sectionOf(item.id)) === route)
          if (!items.length) return null
          return (
            <section key={route.id} className="space-y-1">
              <h3 className="m-0 flex items-center gap-1.5 px-1 text-[0.74rem] font-semibold text-[var(--ink-muted)]">
                <RouteIcon routeId={route.id} size={14} className="shrink-0" />
                <span>{routeLabel(lang, route.id)}</span>
              </h3>
              <div className="grid gap-1">
                {items.map((item) => {
                  if (item.kind === 'orb')
                    return <OrbRow key={item.id} item={item} school={school} model={model} picker={picker} />
                  const done = isTargetCompleted(item)
                  const meta = model.nodeIndex?.get(item.id)?.endingMeta
                  const disambiguation = pickerDisambiguation(item.id)
                  return (
                    <Button
                      key={item.id}
                      variant="outline"
                      data-pick-target={item.id}
                      onClick={() => choose(item.id)}
                      className={cn(targetRow, 'h-auto whitespace-normal font-normal shadow-none')}
                    >
                      <span className="min-w-0 flex-1">
                        <span className="flex items-center gap-1.5">
                          <TargetBadge target={item} lang={lang} />{' '}
                          <span className="min-w-0 text-[0.82rem] font-medium text-[var(--ink-primary)] wrap-anywhere">
                            {displayTitle(item.id)}
                          </span>
                        </span>
                        <EndingNote item={item} model={model} />
                        {meta?.safeTag && (
                          <span className="mt-1 block">
                            <EndingSafeTagBadge>{meta.safeTag}</EndingSafeTagBadge>
                          </span>
                        )}
                        {disambiguation && (
                          <span className="sr-only">
                            {localeSeparator(lang)}
                            {disambiguation}
                          </span>
                        )}
                      </span>
                      {done && (
                        <Badge variant="leaf" className="p-1">
                          <Check size={13} aria-hidden="true" />
                          <span className="sr-only">
                            {localeSeparator(lang)}
                            {m.ui_plan_collected({}, locale)}
                          </span>
                        </Badge>
                      )}
                    </Button>
                  )
                })}
              </div>
            </section>
          )
        })}
      </div>
    </>
  )
}

function ChapterGoals({ model, focus }: Pick<PickerProps, 'model' | 'focus'>) {
  const { lang, choose, displayTitle } = model
  const domain = model.domain!
  const { pathPlanner, chapterGoals } = domain
  const goals = chapterGoals(focus)
  const locale = { locale: lang }
  if (!goals.length) return null
  return (
    <DisclosureCard
      data-chapter-goals
      className="grid gap-2 p-2.5 text-xs"
      summary={m.ui_plan_current({ route: routeLabel(lang, routeOf(domain, focus)) }, locale)}
    >
      {goals.map((item) => (
        <div key={item.id} className="grid gap-1 rounded-lg bg-white p-2">
          <div className="flex items-center gap-1.5 font-medium">
            <TargetBadge target={item} lang={lang} />
            {displayTitle(item.id)}
          </div>
          <EndingNote item={item} model={model} />
          <div className="flex flex-wrap gap-x-3 gap-y-1">
            <button
              type="button"
              className={linkClass}
              data-entry-target={item.id}
              onClick={() => choose(item.id, 'entry')}
            >
              {(pathPlanner.sectionOf(item.id) === 'after-story' ? m.ui_plan_entry_after : m.ui_plan_entry)({}, locale)}
            </button>
            <button
              type="button"
              className={linkClass}
              data-here-target={item.id}
              onClick={() => choose(item.id, 'focus')}
            >
              {m.ui_plan_here({ card: displayTitle(focus) }, locale)}
            </button>
          </div>
        </div>
      ))}
    </DisclosureCard>
  )
}

function SmartRecommendations({ model, school }: Omit<PickerProps, 'picker' | 'focus'>) {
  const domain = model.domain!
  const { recommendations, orbTargets, isCompleted, plannerClears, endingAfter } = domain
  const { lang, progress, orbCount, choose, displayTitle } = model
  const locale = { locale: lang }
  const smartRecommendations = useMemo(
    () => recommendations(progress, school, orbCount),
    [recommendations, progress, school, orbCount],
  )
  if (!smartRecommendations.items.length) {
    if (smartRecommendations.mode === 'explore') return <p className="text-sm">{m.ui_guide_complete({}, locale)}</p>
    return smartRecommendations.mode === 'orbs' && !orbTargets.every((item) => isCompleted(item, progress)) ? (
      <p role="status">{m.ui_plan_no_orb({}, locale)}</p>
    ) : null
  }
  const [first, ...others] = smartRecommendations.items
  const reason =
    smartRecommendations.mode === 'school'
      ? smartRecommendations.laterOrb
        ? m.ui_guide_later_orb(
            {
              orb: displayTitle(smartRecommendations.laterOrb.id),
              route: routeLabel(lang, routeOf(domain, smartRecommendations.laterOrb.id)),
            },
            locale,
          )
        : m.ui_companion_next_school({ left: smartRecommendations.left }, locale)
      : smartRecommendations.mode === 'orbs'
        ? m.ui_companion_next_orbs({}, locale)
        : smartRecommendations.mode === 'true'
          ? m.ui_companion_next_true({}, locale)
          : m.ui_companion_next_explore({}, locale)
  function recommendation(item: PlannerTarget, primary = false) {
    const ending = endingAfter(item)
    return (
      <div key={item.id}>
        <Button
          data-recommend-target={item.id}
          variant={primary ? 'default' : 'outline'}
          className="h-auto w-full justify-between py-3 text-left whitespace-normal"
          onClick={() => choose(item.id)}
        >
          <span className="min-w-0 wrap-anywhere">
            {smartRecommendations.mode === 'true' ? m.ui_companion_go_true({}, locale) : displayTitle(item.id)}
            {ending && (
              <span className="block text-xs font-normal">
                {m.ui_plan_includes({ ending: displayTitle(ending.id) }, locale)}
              </span>
            )}
          </span>
          <ArrowRight size={16} aria-hidden="true" />
        </Button>
        {ending && (
          <button type="button" className={cn(linkClass, 'px-2 py-1 text-xs')} onClick={() => choose(ending.id)}>
            {m.ui_plan_route_ending({}, locale)}
            {localeSeparator(lang)}
            {displayTitle(ending.id)}
          </button>
        )}
      </div>
    )
  }
  return (
    <section data-smart-next={smartRecommendations.mode} className="grid gap-2 pb-2">
      {recommendation(first, true)}
      <p className="m-0 text-xs text-[var(--ink-secondary)]">
        {first.id === plannerClears[spend.flag] ? m.ui_plan_wish({}, locale) : reason}
      </p>
      {others.length > 0 && (
        <details>
          <summary className="cursor-pointer py-1.5 text-xs font-medium text-[var(--accent-sky-deep)]">
            {m.ui_guide_more_routes({}, locale)}
          </summary>
          <div className="grid gap-2 pt-1">{others.map((item) => recommendation(item))}</div>
        </details>
      )}
    </section>
  )
}

type AchievementProps = { model: PlannerTabProps['model']; item: SteamAchievement }

function achievementProgress(item: SteamAchievement, model: AchievementProps['model']) {
  if (item.kind === 'orbs') return [Math.min(model.orbCount, item.requiredOrbs), item.requiredOrbs]
  if (item.kind === 'all-achievements')
    return [otherAchievementsProgress(model.progress), STEAM_ACHIEVEMENTS.length - 1]
}

function AchievementMeter({ value, max, label }: { value: number; max: number; label: string }) {
  return (
    <div className="flex items-center gap-2 text-xs font-semibold tabular-nums">
      <Trophy size={15} aria-hidden="true" className="shrink-0 text-[#946617]" />
      <Progress tone="gold" value={value} max={max} aria-label={label} />
      <span className="shrink-0 whitespace-nowrap">
        {value}/{max}
      </span>
    </div>
  )
}

function filterAchievements(
  model: Pick<AchievementProps['model'], 'progress' | 'lang' | 'displayTitle' | 'domain'>,
  query: string,
  incomplete: boolean,
  remaining = false,
) {
  const { progress, lang, displayTitle, domain } = model
  const items = STEAM_ACHIEVEMENTS.map((item) => ({ item, ...presentAchievement(item, lang, progress) }))
  const needle = query.trim().toLocaleLowerCase(lang)
  return items.filter(({ item, unlocked, title, description }) => {
    if (remaining && item.kind === 'all-achievements') return false
    if ((remaining || incomplete) && unlocked) return false
    const labels = [title, description]
    labels.push(item.id)
    if (item.kind === 'target')
      labels.push(displayTitle(item.targetId), routeLabel(lang, routeOf(domain!, item.targetId)))
    return labels.some((label) => label.toLocaleLowerCase(lang).includes(needle))
  })
}

function AchievementList({
  model,
  query = '',
  incomplete = false,
  remaining = false,
}: {
  model: AchievementProps['model']
  query?: string
  incomplete?: boolean
  remaining?: boolean
}) {
  const { progress, lang, choose } = model
  const locale = { locale: lang }
  const visible = filterAchievements(model, query, incomplete, remaining)
  return (
    <div className="grid gap-1.5">
      {!remaining && (
        <>
          <AchievementMeter
            value={unlockedAchievementCount(progress)}
            max={STEAM_ACHIEVEMENTS.length}
            label={m.ui_steam({}, locale)}
          />
          {!visible.length && <p>{m.ui_plan_no_results({}, locale)}</p>}
        </>
      )}
      {visible.map(({ item, unlocked, title, description }) => {
        const meter = achievementProgress(item, model)
        return (
          <button
            type="button"
            key={item.id}
            className={targetRow}
            data-pick-target={item.id}
            onClick={() => choose(item.id)}
          >
            <Trophy size={16} aria-hidden="true" className="shrink-0 text-[#946617]" />
            <span className="min-w-0 flex-1 wrap-anywhere">
              <strong className="block text-sm">{title}</strong>
              <span className="block text-xs text-[var(--ink-muted)]">{description}</span>
            </span>
            {unlocked ? (
              <Badge variant="leaf" aria-label={m.ui_plan_collected({}, locale)}>
                <Check size={13} aria-hidden="true" />
              </Badge>
            ) : (
              meter && <Badge className="tabular-nums">{meter.join('/')}</Badge>
            )}
          </button>
        )
      })}
    </div>
  )
}

function AchievementSummary({ model, item }: AchievementProps) {
  const { plannerTargets } = model.domain!
  const { lang, progress, displayTitle, browse, onToggle } = model
  const locale = { locale: lang }
  const { unlocked, title, description } = presentAchievement(item, lang, progress)
  const shared = item.kind === 'target' && FUKO_ENDINGS.has(item.targetId)
  const context =
    item.kind === 'target' &&
    (shared
      ? m.ui_steam_fuko({}, locale)
      : item.independent && plannerTargets.some((target) => target.id === item.targetId && target.routes)
        ? m.ui_steam_jet({}, locale)
        : displayTitle(item.targetId))
  const manual = progress.includes(achievementKey(item.id))
  const canToggle =
    item.kind === 'target'
      ? !(shared && progress.some((key) => FUKO_ENDINGS.has(key)))
      : item.kind === 'prologue' || (item.kind === 'orbs' && (manual || !unlocked))
  return (
    <div className="space-y-1" data-achievement-summary>
      <div className="flex items-center justify-between gap-1">
        <Badge icon="leading" variant="gold">
          <Trophy size={13} aria-hidden="true" />
          {m.ui_steam({}, locale)}
        </Badge>
        <Button
          type="button"
          data-change-target
          variant="ghost"
          size="sm"
          className="h-7 px-2 text-xs"
          onClick={() => browse()}
        >
          {m.ui_companion_change_target({}, locale)}
        </Button>
      </div>
      <strong className="block text-sm">{title}</strong>
      <div className="text-xs">{description}</div>
      {context && <div className="text-xs text-[var(--ink-muted)]">{context}</div>}
      {canToggle && (
        <button
          type="button"
          data-plan-completion
          aria-pressed={unlocked}
          className={cn(linkClass, 'text-xs')}
          onClick={() => onToggle(item.id)}
        >
          {(unlocked ? m.ui_plan_undo_done : m.ui_plan_mark_done)({}, locale)}
        </button>
      )}
    </div>
  )
}

function AchievementOverviewView({ model, item, school }: AchievementProps & Pick<PickerProps, 'school'>) {
  const { nextOrbs, pathPlanner } = model.domain!
  const { lang, progress, displayTitle, choose } = model
  const locale = { locale: lang }
  const { unlocked, title } = presentAchievement(item, lang, progress)
  const meter = achievementProgress(item, model)
  const orbs = useMemo(
    () => (item.kind === 'orbs' && !unlocked ? nextOrbs(progress, school) : []),
    [item.kind, unlocked, nextOrbs, progress, school],
  )
  return (
    <>
      <Card variant="muted" className="p-2.5">
        <AchievementSummary model={model} item={item} />
      </Card>
      <Alert live="polite" variant={unlocked ? 'success' : 'info'} className="space-y-2 text-xs">
        <strong>{(unlocked ? m.ui_plan_collected : m.ui_plan_incomplete)({}, locale)}</strong>
        {meter && <AchievementMeter value={meter[0]} max={meter[1]} label={title} />}
        {item.kind === 'prologue' && <div>{m.ui_steam_prologue({}, locale)}</div>}
        {item.kind === 'all-achievements' && <div>{m.ui_steam_meta({}, locale)}</div>}
      </Alert>
      {item.kind === 'prologue' && (
        <ReferenceLink
          lang={lang}
          reference={{ kind: 'node', sectionId: pathPlanner.sectionOf(item.nodeId), nodeId: item.nodeId }}
        >
          {displayTitle(item.nodeId)}
        </ReferenceLink>
      )}
      {item.kind === 'all-achievements' && <AchievementList model={model} remaining />}
      {orbs.map((orb) => (
        <button
          type="button"
          key={orb.id}
          data-plan-pivot={orb.id}
          className={targetRow}
          onClick={() => choose(orb.id)}
        >
          <span className="text-sm">{displayTitle(orb.id)}</span>
          <span className={pivotClass}>
            {(orb.kind === 'orb' ? m.ui_companion_get_orb : m.ui_plan_action)({}, locale)} →
          </span>
        </button>
      ))}
    </>
  )
}

type ActiveProps = Pick<PlannerTabProps, 'model' | 'planner' | 'onTabChange'> & {
  chosen: PlannerTarget
  activePlan: NonNullable<PlannerControls['plan']>
}

function ActivePlanView({ model, planner, chosen, activePlan, onTabChange }: ActiveProps) {
  const domain = model.domain!
  const {
    pathPlanner,
    plannerData,
    plannerClears,
    clearRequirementLabel,
    plannerTargets,
    isCompleted,
    canContinue,
    completionKeys,
    schoolOrder,
  } = domain
  const { lang, progress, choose, displayTitle, chapterTitle, schoolLabel, schoolClearsCount, markSchool, onToggle } =
    model
  const { focus, target, history, onHistory, overlay, onOverlay, replayTarget, setReplayTarget } = planner
  const locale = { locale: lang }
  const colon = lang === 'en' ? ': ' : '：'
  const { canReplay } = activePlan
  const { questions, conflict, nextOrb } = activePlan.recovery()
  const conflictSite = conflict && pathPlanner.activeSite(conflict.key, history.start ?? chosen.id)
  const announce = useAnnounce()
  const recorded = conflict && history[conflict.school ? 'school' : 'current']?.[conflict.key]
  const rewindSummary =
    conflict && conflictSite
      ? [
          m.ui_plan_rewind({}, locale),
          ...(conflict.before
            ? [conflict.before.map(displayTitle).join(localeSlash(lang)), m.ui_plan_rewind_then({}, locale)]
            : []),
          conflict.accepts.map((id) => answerLabel(model, conflict.key, id, conflictSite)).join(localeSlash(lang)),
        ].join(localeSeparator(lang))
      : null
  useEffect(() => {
    if (rewindSummary) return announce(rewindSummary, { politeness: 'polite' })
  }, [announce, conflictSite, rewindSummary])
  const achievement = getSteamAchievement(target)
  const showReplay = canReplay && replayTarget === target
  const jump = (id: string, dated = false) => {
    const section = pathPlanner.sectionOf(id)
    if (!section) return null
    return (
      <ReferenceToken
        reference={{ nodeId: id }}
        render={(props) => (
          <Link
            {...props}
            {...sectionLink(section, lang)}
            search={{ node: id }}
            state={{ guideStep: id }}
            resetScroll={false}
            data-plan-node={id}
          />
        )}
      >
        {dated && plannerData.saveDates[id] && displayTitle(plannerData.saveDates[id]) + ' '}
        {displayTitle(id)}
      </ReferenceToken>
    )
  }

  const pivot = (id: string, isOrb = false) => (
    <button type="button" className={pivotClass} onClick={() => choose(id)} data-plan-pivot={id}>
      {(isOrb ? m.ui_companion_get_orb : m.ui_plan_action)({}, locale)}
      <span className="sr-only">{m.ui_companion_get_orb_target({ target: displayTitle(id) }, locale)}</span>
      <span aria-hidden="true" className="ml-1">
        →
      </span>
    </button>
  )

  function missingRequirement(gate: PersistentGate) {
    if (gate.kind === 'clear') {
      const pivotId = plannerClears[gate.flag]
      const label = clearRequirementLabel(gate.flag, lang, displayTitle, chosen)
      const targetItem = plannerTargets.find((item) => item.id === pivotId)
      return (
        <>
          <span className="min-w-0 wrap-anywhere">
            {chosen.kind === 'orb' && gate.matches && m.ui_goal_prior({}, locale) + localeSeparator(lang)}
            {gate.matches ? label : m.ui_plan_clear_absent({ target: label }, locale)}
          </span>
          {gate.matches && pivotId !== chosen.id && targetItem && pivot(pivotId, targetItem.kind === 'orb')}
        </>
      )
    }
    const req = gate.requirement
    if (req.kind === 'event') {
      return (
        <div className="flex w-full items-center justify-between gap-2">
          <span>
            {m.ui_plan_event_need({ event: coreValue(lang, 'event.' + req.key + '.label', req.key) }, locale)}
          </span>
          <button type="button" className={pivotClass} onClick={() => onTabChange('progress')}>
            {m.ui_companion_tab_progress({}, locale)} →
          </button>
        </div>
      )
    }
    const count = 'minimum' in req ? req.minimum : 'maximum' in req ? req.maximum : req.exact
    const held = model.orbCount
    const suggestion = count <= held ? undefined : nextOrb
    return (
      <>
        <span>
          {('maximum' in req
            ? m.ui_plan_need_orbs_max
            : 'minimum' in req && count < MAX_ORBS
              ? m.ui_plan_orbs_min
              : m.ui_plan_orbs_exact)({ count, held }, locale)}
        </span>
        {suggestion?.kind === 'event' && <span>{m.ui_plan_wish({}, locale)}</span>}
        {suggestion && pivot(suggestion.id, suggestion.kind === 'orb')}
      </>
    )
  }

  const decisions = activePlan.choices.filter(isKeyChoice)
  const isAfterTarget = pathPlanner.sectionOf(chosen.id) === 'after-story'
  const achieved = activePlan.status === 'collected' || isCompleted(chosen, progress)
  const effectiveAchieved = achieved && !showReplay
  const ready = activePlan.status === 'reachable'
  const conditional = activePlan.status === 'conditional'
  const confirming =
    activePlan.status === 'blocked' &&
    activePlan.missing.length > 0 &&
    activePlan.missing.every((gate) => gate.kind === 'history' && !gate.school)
  const StatusIcon = effectiveAchieved ? CheckCircle2 : ready || conditional || confirming ? ListChecks : LockKeyhole
  const count = decisions.length
  const statusText = effectiveAchieved
    ? m.ui_plan_collected({}, locale)
    : conditional
      ? count === 0
        ? m.ui_plan_conditional_none({}, locale)
        : m.ui_plan_conditional({ count }, locale)
      : !ready
        ? activePlan.status === 'unavailable'
          ? (conflict?.school ? m.ui_plan_school_conflict : m.ui_plan_restart)({}, locale)
          : (confirming ? m.ui_plan_confirm : m.ui_plan_blocked)({}, locale)
        : count === 0
          ? m.ui_plan_none({}, locale)
          : m.ui_plan_ready({ count }, locale)

  const persistent = activePlan.missing.filter((g) => g.kind !== 'history')
  const otherRequirements = isAfterTarget
    ? persistent.filter((g) => g.kind !== 'clear' || !g.matches || !AFTER_STORY_CLEAR_SET.has(g.flag))
    : persistent
  const unlock = otherRequirements.length < persistent.length
  const notes = activePlan.conditions
  const { prior, automatic } = routeNotes(activePlan)
  const continueHere = canContinue(focus, chosen.id, history, activePlan)
  const scopes: ('current' | 'school')[] = isAfterTarget ? ['current', 'school'] : ['current']
  const answers = scopes.flatMap((scope) =>
    Object.entries(history[scope] ?? {}).map(([key, answer]) => ({
      scope,
      key,
      answer,
      site: pathPlanner.activeSite(key, history.start ?? chosen.id),
    })),
  )
  const targetMeta = achievement ? undefined : model.nodeIndex?.get(chosen.id)?.endingMeta
  const note = targetMeta?.guideNote
  const noteSegments = targetMeta?.guideNoteSegments
  const { readingNode } = planner
  const section = readingNode && pathPlanner.sectionOf(readingNode)
  const first = activePlan.path[0]
  const outsideRoute = first && !activePlan.path.some((id) => pathPlanner.sectionOf(id) === planner.sectionId)
  const position = readingNode ? activePlan.path.indexOf(readingNode) : -1
  const nearby =
    position < 0
      ? []
      : activePlan.choices
          .filter(
            (step) =>
              (step.visit >= position || step.choice === readingNode) && pathPlanner.sectionOf(step.menu) === section,
          )
          .slice(0, 3)
  function nearbyAnswer(step: Plan['choices'][number]) {
    if (step.choice === step.menu) return m.ui_plan_menu_exit({}, locale)
    if (step.kind !== 'free') return displayTitle(step.choice)
    const choices = [step.choice, ...step.free]
    const order = plannerData.questions[step.menu]
    if (order) choices.sort((a, b) => order.indexOf(a) - order.indexOf(b))
    return m.ui_plan_free_choice({}, locale) + localeSeparator(lang) + choices.map(displayTitle).join(localeSlash(lang))
  }
  const startLabel = history.start
    ? displayTitle(history.start)
    : isAfterTarget
      ? m.ui_companion_start_after({}, locale)
      : m.ui_companion_start_school({}, locale)

  return (
    <>
      {/* Target summary strip */}
      <Card variant="muted" className="p-2.5 guide-mobile:py-1">
        {achievement ? (
          <AchievementSummary item={achievement} model={model} />
        ) : (
          <>
            <div className="flex items-start justify-between gap-2">
              <div className="min-w-0 flex-1">
                <div className="flex flex-wrap items-center gap-1.5">
                  <TargetBadge target={chosen} lang={lang} />
                  <strong className="text-[0.88rem] text-[var(--ink-primary)] wrap-anywhere">
                    {displayTitle(chosen.id)}
                  </strong>
                </div>
                <EndingNote item={chosen} model={model} />
                {targetMeta?.safeTag && (
                  <p className="mt-1 mb-0">
                    <EndingSafeTagBadge>{targetMeta.safeTag}</EndingSafeTagBadge>
                  </p>
                )}
              </div>
              <Button
                data-change-target
                type="button"
                variant="ghost"
                size="sm"
                className="h-7 shrink-0 px-2 text-xs text-[var(--ink-secondary)]"
                onClick={() => model.browse()}
              >
                {m.ui_companion_change_target({}, locale)}
              </Button>
            </div>
            {completionKeys(chosen).includes(chosen.id) && (
              <button
                type="button"
                data-plan-completion
                aria-pressed={achieved}
                className={cn(linkClass, 'mt-2 text-xs')}
                onClick={() => onToggle(chosen.id)}
              >
                {(achieved ? m.ui_plan_undo_done : m.ui_plan_mark_done)({}, locale)}
              </button>
            )}
          </>
        )}
        {!effectiveAchieved && activePlan.overlay && (
          <div className="mt-2 flex flex-wrap gap-2">
            <Button
              data-view-chart
              size="sm"
              variant="default"
              className="flex-1 guide-desktop:hidden"
              onClick={planner.onViewChart}
            >
              {m.ui_companion_view_chart({}, locale)}
              <ArrowRight size={14} aria-hidden="true" />
            </Button>
            <Toggle
              data-planner-overlay-toggle
              pressed={overlay}
              className="rounded-lg text-xs whitespace-nowrap"
              onPressedChange={onOverlay}
            >
              {overlay ? <Eye size={15} aria-hidden="true" /> : <EyeOff size={15} aria-hidden="true" />}
              {(overlay ? m.ui_plan_clear_overlay : m.ui_plan_overlay)({}, locale)}
            </Toggle>
          </div>
        )}
        {chosen.kind === 'orb' && !effectiveAchieved && (
          <OrbRoute item={chosen} model={model} school={history.school} active={activePlan} />
        )}
        {outsideRoute && activePlan.overlay && (
          <button
            type="button"
            data-route-start
            className={cn(linkClass, 'mt-2 text-xs')}
            onClick={() => planner.onJumpStep(pathPlanner.sectionOf(first), first)}
          >
            {m.ui_plan_route_start({ chapter: model.chapterTitle(pathPlanner.sectionOf(first)) }, locale)}
          </button>
        )}
        {section && nearby.length > 0 && (
          <section className="mt-2" data-plan-nearby>
            <h3 className="mb-1 text-xs font-semibold text-[var(--ink-secondary)]">
              {m.ui_plan_nearby({ chapter: model.chapterTitle(section) }, locale)}
            </h3>
            <ol className="divide-y divide-[var(--border-soft)] rounded-lg border border-[var(--border-soft)] bg-white">
              {nearby.map((step) => (
                <li key={step.visit}>
                  <button
                    type="button"
                    className="grid w-full gap-0.5 rounded-lg px-2 py-1 text-left text-xs wrap-anywhere hover:bg-[var(--accent-sky-soft)]"
                    data-read-menu={step.menu}
                    onClick={() => planner.onJumpStep(section, step.menu)}
                  >
                    <span className="text-[var(--ink-secondary)]">{displayTitle(step.menu)}</span>
                    <span className="font-semibold text-[var(--accent-leaf)]">
                      {step.conditional === true && (
                        <span>
                          {m.ui_plan_pick_if_shown({}, locale)}
                          {localeSeparator(lang)}
                        </span>
                      )}
                      {nearbyAnswer(step)}
                    </span>
                  </button>
                </li>
              ))}
            </ol>
          </section>
        )}
        {note && (
          <p className="mt-1.5 mb-0 rounded-lg border border-[var(--border-soft)] bg-white px-2.5 py-1.5 text-[0.76rem] leading-relaxed text-[var(--ink-secondary)]">
            {noteSegments ? (
              <CommentSegments
                segments={qualifyCommentLinks(noteSegments, (id) => sectionTitle(lang, id), lang)}
                lang={lang}
              />
            ) : (
              note
            )}
          </p>
        )}
      </Card>

      <Alert
        variant={effectiveAchieved ? 'success' : ready || conditional || confirming ? 'info' : 'warm'}
        live="polite"
        className="flex items-center gap-2 text-[0.82rem] font-semibold guide-mobile:py-1 guide-mobile:text-xs"
      >
        <StatusIcon size={16} className="shrink-0" aria-hidden="true" />
        <span className="min-w-0 flex-1">{statusText}</span>
        {canReplay && (
          <button
            type="button"
            className="shrink-0 rounded-md border border-current/25 bg-white px-2 py-0.5 text-[0.72rem] font-medium text-inherit hover:underline"
            onClick={() => setReplayTarget(showReplay ? '' : target)}
          >
            {(showReplay ? m.ui_companion_hide_replay : m.ui_companion_view_replay)({}, locale)}
          </button>
        )}
      </Alert>

      {!effectiveAchieved &&
        (activePlan.status !== 'blocked' || continueHere || history.start || answers.length > 0) && (
          <div className="flex flex-wrap items-center gap-x-2.5 gap-y-1 rounded-lg border border-[var(--border-soft)] bg-white px-2.5 py-1.5 text-xs text-[var(--ink-secondary)] guide-mobile:py-1">
            <span className="font-medium">
              {m.ui_companion_start_label({}, locale)}
              {colon}
              {startLabel}
            </span>
            {continueHere && (
              <button
                type="button"
                data-plan-from-card
                className={linkClass}
                onClick={() => onHistory({ school: history.school, start: focus })}
              >
                {m.ui_plan_from_card({}, locale)}
              </button>
            )}
            {history.start && (
              <button
                type="button"
                data-plan-from-title
                className={linkClass}
                onClick={() => onHistory({ school: history.school })}
              >
                {(isAfterTarget ? m.ui_plan_from_after : m.ui_plan_from_title)({}, locale)}
              </button>
            )}
            {answers.length > 0 && (
              <button
                type="button"
                className={linkClass}
                onClick={() => onHistory({ start: history.start, school: isAfterTarget ? undefined : history.school })}
              >
                {m.ui_plan_history_reset({}, locale)}
              </button>
            )}
          </div>
        )}

      {conflict && conflictSite && (
        <Alert variant="warm" data-plan-rewind className="space-y-1 text-sm">
          {recorded && (
            <div data-recovery-record>
              {m.ui_goal_recorded({}, locale)}
              {localeSeparator(lang)}
              {jump(pathPlanner.siteChoice(conflictSite, recorded), true)}
            </div>
          )}
          <strong>{m.ui_plan_rewind({}, locale)}</strong>
          {conflict.before && (
            <>
              <div>
                {conflict.before.map((choice, i) => (
                  <span key={choice}>
                    {i > 0 && localeSlash(lang)}
                    {jump(choice, true)}
                  </span>
                ))}
              </div>
              <strong>{m.ui_plan_rewind_then({}, locale)}</strong>
            </>
          )}
          {conflictSite !== conflict.key && <div>{jump(conflictSite, true)}</div>}
          <div>
            {conflict.accepts.map((id, index) => (
              <span key={id ?? 'skip'}>
                {index > 0 && localeSlash(lang)}
                {id && id !== conflict.key ? (
                  jump(pathPlanner.siteChoice(conflictSite, id), true)
                ) : (
                  <>
                    {jump(conflictSite, true)}
                    {localeSeparator(lang)}
                    {answerLabel(model, conflict.key, id)}
                  </>
                )}
              </span>
            ))}
          </div>
        </Alert>
      )}

      {/* Missing prerequisites */}
      {unlock && (
        <Alert variant="warm" role="group" data-plan-unlock className="space-y-2">
          <AlertTitle>{m.ui_plan_unlock_title({ done: schoolClearsCount }, locale)}</AlertTitle>
          <Button
            type="button"
            size="sm"
            className="h-auto w-full whitespace-normal py-2 text-xs"
            onClick={() => markSchool(true)}
          >
            {m.ui_plan_unlock_after_story({}, locale)}
          </Button>
          <details>
            <summary className="cursor-pointer py-1 font-medium">{m.ui_plan_remaining({}, locale)}</summary>
            <ul className="divide-y divide-[var(--accent-gold-border)]/70">
              {schoolOrder
                .filter((flag) => !progress.includes(plannerClearKey(flag)))
                .map((flag) => {
                  const id = plannerClears[flag]
                  return (
                    <li key={flag} className="flex items-center justify-between gap-2 py-2">
                      <span>{schoolLabel(id)}</span>
                      {pivot(id)}
                    </li>
                  )
                })}
            </ul>
          </details>
        </Alert>
      )}
      {!effectiveAchieved && otherRequirements.length > 0 && (
        <ul
          className="divide-y divide-[var(--accent-gold-border)]/70 rounded-xl border border-[var(--accent-gold-border)] bg-[var(--accent-gold-soft)]/40 px-3 py-1 text-xs"
          aria-label={m.ui_plan_blocked({}, locale)}
        >
          {otherRequirements.map((gate) => (
            <li className="flex items-center justify-between gap-2 py-2" key={requirementKey(gate)}>
              {missingRequirement(gate)}
            </li>
          ))}
        </ul>
      )}

      {!effectiveAchieved &&
        activePlan.inferred?.map(([key, answer]) => {
          const site = pathPlanner.activeSite(key, history.start)
          return (
            <p className="text-xs" key={key} data-plan-inferred={key}>
              <strong>{m.ui_plan_critical({}, locale)}</strong>
              {localeSeparator(lang)}
              {historyTitle(domain, site, displayTitle, chapterTitle, lang)}
              {colon}
              {answerLabel(model, key, answer, site)}
            </p>
          )
        })}
      {!effectiveAchieved && answers.length > 0 && (
        <div className="flex flex-wrap gap-1">
          <h4 className="w-full text-xs font-semibold">{m.ui_plan_confirmed({}, locale)}</h4>
          {answers.map(({ scope, key, answer, site }) => (
            <button
              key={scope + key}
              type="button"
              data-answer={key}
              className="rounded-lg bg-[var(--accent-sky-soft)] px-2 py-1 text-left text-xs text-[var(--accent-sky-deep)]"
              onClick={() => {
                const remaining = { ...history[scope] }
                delete remaining[key]
                onHistory({ ...history, [scope]: remaining })
              }}
            >
              {historyTitle(domain, site, displayTitle, chapterTitle, lang, {
                colon,
                answer: answerLabel(model, key, answer, site),
              })}
            </button>
          ))}
        </div>
      )}

      {effectiveAchieved && chosen.kind === 'good' && <p className="text-sm">{m.ui_save_finished({}, locale)}</p>}
      {!effectiveAchieved && questions.length > 0 && (
        <HistoryQuestions model={model} planner={planner} inputs={questions} />
      )}
      {/* Keep unresolved choices visible alongside known traps. */}
      {!effectiveAchieved && (ready || conditional) && count > 0 && (
        <DisclosureCard key={'choices-' + target} data-plan-checklist summary={m.ui_plan_choices({}, locale)}>
          <section className="mt-2 grid gap-2">
            <PlanChecklist model={model} planner={planner} decisions={decisions} showReplay={showReplay} jump={jump} />
            {ready && activePlan.choices.every((step) => step.kind === 'free' || decisions.includes(step)) && (
              <p className="m-0 text-xs text-muted-foreground">{m.ui_plan_unlisted({}, locale)}</p>
            )}
          </section>
        </DisclosureCard>
      )}

      {!effectiveAchieved && notes.length > 0 && (
        <DisclosureCard key={target} data-plan-notes summary={m.ui_plan_notes({ count: notes.length }, locale)}>
          {[prior, automatic].map(
            (group) =>
              group.length > 0 && (
                <section key={group === prior ? 'prior' : 'automatic'} className="mt-3 text-xs">
                  <h4 className="font-semibold">
                    {(group === prior ? m.ui_plan_prior : m.ui_plan_automatic)({}, locale)}
                  </h4>
                  <ul className="mt-2 grid gap-1.5">
                    {group.map(({ node, branch, date, skipped }) => (
                      <li key={node}>
                        <span className="text-[var(--ink-secondary)]">
                          {date ? displayTitle(date) : chapterTitle(pathPlanner.sectionOf(node))}
                          {localeSeparator(lang)}
                        </span>
                        {jump(node)}
                        {branch !== node && <> → {jump(branch)}</>}
                        {skipped?.map((key) => (
                          <span key={key} className="block">
                            {displayTitle(pathPlanner.activeSite(key, history.start ?? chosen.id))}
                            {localeSeparator(lang)}
                            {m.ui_plan_history_skip({}, locale)}
                          </span>
                        ))}
                      </li>
                    ))}
                  </ul>
                </section>
              ),
          )}
        </DisclosureCard>
      )}
    </>
  )
}

type PlanDetails = Pick<PlannerTabProps, 'model' | 'planner'> & { showReplay: boolean }

function answerLabel(
  { lang, displayTitle, domain }: PlanDetails['model'],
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

function historyTitle(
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

function HistoryQuestions({
  model,
  planner,
  inputs,
}: Pick<PlanDetails, 'model' | 'planner'> & {
  inputs: ReturnType<ActiveProps['activePlan']['recovery']>['questions']
}) {
  const domain = model.domain!
  const { pathPlanner } = domain
  const { lang, chapterTitle, displayTitle } = model
  const { history, onHistory } = planner
  const locale = { locale: lang }
  function historyInput({ key, scope, options, skip, required, accepts }: (typeof inputs)[number]) {
    const site = pathPlanner.activeSite(key, history.start ?? planner.target)
    const label = (id: string | null) => answerLabel(model, key, id, site)
    const needed = accepts.map(label)
    return (
      <label className="block space-y-1" key={scope + ':' + key}>
        <span className="block font-semibold wrap-anywhere">
          {historyTitle(domain, site, displayTitle, chapterTitle, lang)}
        </span>
        {required && needed.length > 0 && (
          <small className="block text-[var(--accent-leaf)]">
            {m.ui_plan_critical({}, locale)}
            {localeSeparator(lang)}
            {needed.join(localeSlash(lang))}
          </small>
        )}
        <NativeSelect
          className={selectClass}
          wrapperClassName={selectClass}
          value=""
          data-plan-history={key}
          onChange={(event) => {
            const current = { ...history[scope] }
            const selected = event.target.value
            if (selected) current[key] = selected === 'skip' ? null : selected
            else delete current[key]
            onHistory({ ...history, [scope]: current })
          }}
        >
          <option value="">{m.ui_plan_history_unknown({}, locale)}</option>
          {options.map((option) => (
            <option key={option} value={option}>
              {label(option)}
            </option>
          ))}
          {skip && <option value="skip">{label(null)}</option>}
        </NativeSelect>
      </label>
    )
  }

  return [false, true].map((school) => {
    const missing = inputs.filter((input) => (input.scope === 'school') === school)
    return (
      missing.length > 0 && (
        <section
          className="grid gap-2 rounded-xl border border-[var(--border-soft)] bg-[var(--bg-sidebar)] p-3"
          key={String(school)}
        >
          <h3 className="m-0 text-xs font-semibold text-[var(--ink-primary)]">
            {(school ? m.ui_plan_history_school : m.ui_plan_history_run)({}, locale)}
          </h3>
          {missing.map(historyInput)}
        </section>
      )
    )
  })
}

function PlanChecklist({
  model,
  planner,
  decisions,
  showReplay,
  jump,
}: PlanDetails & {
  decisions: Plan['choices']
  jump: (id: string) => React.ReactNode
}) {
  const domain = model.domain!
  const { pathPlanner } = domain
  const { lang, chapterTitle, displayTitle } = model
  const { target, checked, setChecked } = planner
  const locale = { locale: lang }
  const tick = (id: string) => (showReplay ? 'replay:' : '') + target + ':' + id
  const groups = new Map<string, Plan['choices']>()
  for (const step of decisions) {
    const section = pathPlanner.sectionOf(step.menu) ?? ''
    const key = (step.date ?? '') + '|' + section
    const groupSteps = groups.get(key) ?? []
    groupSteps.push(step)
    groups.set(key, groupSteps)
  }
  const entries = planner.savePoints?.returns ?? []
  const check = (menu: string) => (
    <ReferenceLink lang={lang} reference={{ kind: 'node', sectionId: pathPlanner.sectionOf(menu), nodeId: menu }}>
      {m.ui_save_check({}, locale)}
    </ReferenceLink>
  )
  function entry(point: (typeof entries)[number]) {
    if (point.kind !== 'return') return null
    const { step } = point
    const destination = point.arms[0].destinations[0]
    return (
      <div key={step.visit} data-save-return={step.menu} className="grid min-w-0 gap-1 py-2">
        <strong>{historyTitle(domain, step.menu, displayTitle, chapterTitle, lang)}</strong>
        {step.conditional === true && <p>{m.ui_plan_if_shown({}, locale)}</p>}
        {step.variable && destination.prior.map((reason, i) => <p key={i}>{reason.label}</p>)}
        <p>{m.ui_save_if({ choice: answerLabel(model, step.menu, step.choice) }, locale)}</p>
        {destination.followUp && <p>{m.ui_save_follow_up({}, locale)}</p>}
        <div className="flex flex-wrap gap-2">
          <button
            type="button"
            className={linkClass}
            onClick={() => {
              const row = document.getElementById('plan-visit-' + step.visit)
              row?.focus()
              row?.scrollIntoView({ block: 'center' })
            }}
          >
            {m.ui_save_show({}, locale)}
          </button>
          {check(step.menu)}
        </div>
      </div>
    )
  }
  return (
    <>
      {entries.length > 0 && (
        <details className="min-w-0 rounded-lg border p-2 text-xs wrap-anywhere" data-save-returns>
          <summary className="cursor-pointer font-semibold">{m.ui_save_return({}, locale)}</summary>
          {entry(entries[0])}
          {entries.length > 1 && (
            <details>
              <summary className="cursor-pointer">{m.ui_save_more_entries({}, locale)}</summary>
              {entries.slice(1).map(entry)}
            </details>
          )}
        </details>
      )}
      {[...groups].map(([key, steps]) => {
        const [date, section] = key.split('|')
        const title = chapterTitle(section)
        return (
          <section className="min-w-0" key={key}>
            <h3 className="mb-1.5 border-b border-[var(--border-soft)] pb-1 text-xs font-semibold text-muted-foreground">
              {date && displayTitle(date) !== title ? title + localeSeparator(lang) + displayTitle(date) : title}
            </h3>
            <ul className="divide-y divide-border">
              {steps.map((step) => {
                const alternatives = alternativeRecoveryForStep(planner.savePoints, step)
                return (
                  <li
                    className="flex min-w-0 items-start gap-2 py-2"
                    key={step.visit}
                    id={'plan-visit-' + step.visit}
                    tabIndex={-1}
                    data-plan-step={step.kind}
                  >
                    <input
                      type="checkbox"
                      aria-label={m.ui_plan_complete({}, locale) + localeSeparator(lang) + displayTitle(step.menu)}
                      checked={checked.includes(tick(step.choice))}
                      className="mt-0.5 size-4 shrink-0 accent-[var(--accent-sky)]"
                      onChange={(event) =>
                        setChecked(
                          event.target.checked
                            ? [...checked, tick(step.choice)]
                            : checked.filter((id) => id !== tick(step.choice)),
                        )
                      }
                    />
                    <div className="min-w-0 flex-1 space-y-1">
                      <p className="m-0 text-xs font-medium text-muted-foreground">
                        {step.menu === step.choice ? jump(step.menu) : displayTitle(step.menu)}
                      </p>
                      {step.conditional === true && (
                        <p data-plan-conditional className="m-0 text-xs text-[var(--accent-sky-deep)]">
                          {m.ui_plan_if_shown({}, locale)}
                        </p>
                      )}
                      {alternatives.length > 0 && !checked.includes(tick(step.choice)) && (
                        <p data-save-here={step.menu} className="text-xs text-amber-900">
                          {m.ui_save_here({}, locale)}
                        </p>
                      )}
                      {step.menu === step.choice ? answerLabel(model, step.menu, step.choice) : jump(step.choice)}
                      {alternatives.length > 0 && (
                        <details className="text-xs text-amber-900" data-save-other>
                          <summary className="cursor-pointer">{m.ui_save_other({}, locale)}</summary>
                          {alternatives.map((arm) => (
                            <div key={arm.choice} className="space-y-1 py-1">
                              {arm.destinations.map((dest) => (
                                <div key={dest.id}>
                                  <p>{m.ui_save_reload({ choice: arm.label, goals: dest.label }, locale)}</p>
                                  {dest.prior.map((reason, i) => (
                                    <p key={i}>{reason.label}</p>
                                  ))}
                                </div>
                              ))}
                              {arm.destinations.some((d) => d.followUp) && <p>{m.ui_save_follow_up({}, locale)}</p>}
                            </div>
                          ))}
                          {step.variable && <p>{m.ui_save_absent({}, locale)}</p>}
                          {check(step.menu)}
                        </details>
                      )}
                    </div>
                  </li>
                )
              })}
            </ul>
          </section>
        )
      })}
    </>
  )
}
