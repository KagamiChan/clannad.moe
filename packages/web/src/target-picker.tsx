import { useEffect, useMemo, useRef } from 'react'
import { useAnnounce } from '@/components/ui/live-announcer'
import { Badge, EndingSafeTagBadge } from '@/components/ui/badge'
import { Button } from '@/components/ui/button'
import { DisclosureCard } from '@/components/ui/disclosure'
import { Input } from '@/components/ui/input'
import { ToggleGroup, ToggleGroupItem } from '@/components/ui/toggle-group'
import { ArrowLeft, ArrowRight, Check, ChevronDown, Search } from 'lucide-react'
import { cn } from '@/lib/utils'
import { localeParens, localeSeparator, localeSlash, m, routeLabel } from './i18n'
import { ReferenceLink } from './comment-body'
import { LightOrbMark } from './brand'
import { RouteIcon } from './icons'
import { manifest, routeOfSection } from './manifest'
import type { Plan } from '@clannad/core/path-planner'
import type { PlannerTarget } from '@clannad/core/planner-types'
import { plannerClearKey, spend } from '@clannad/core/save'
import { linkClass, type PickerState, type PlannerControls, type PlannerTabProps } from './companion-model'
import { requirementKey, targetGroups, type TargetGroup } from './planner-domain'
import { STEAM_ACHIEVEMENTS } from './steam-achievements'
import { AchievementList, filterAchievements } from './achievement-panel'
import { EndingNote, TargetBadge, routeOf, targetRow } from './planner-shared'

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
          className="flex min-w-0 flex-1 items-center gap-1.5 rounded-lg px-2 py-2 text-left transition-colors hover:bg-[var(--accent-sky-soft)]"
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
            <ChevronDown size={13} aria-hidden className={cn('transition-transform', expanded && 'rotate-180')} />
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

export function OrbRoute({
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
        <div key={gate.key} data-goal-inherited={gate.key}>
          <div className="font-semibold text-[var(--ink-secondary)]">{m.ui_goal_inherited({}, locale)}</div>
          {reference(gate.key)} →{' '}
          {gate.accepts.map((answer, i) => (
            <span key={answer ?? 'skip'}>
              {i > 0 && localeSlash(lang)}
              {answer === null
                ? m.ui_plan_history_skip({}, locale)
                : answer === gate.key
                  ? m.ui_plan_menu_exit({}, locale)
                  : reference(answer)}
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

export function TargetPicker({ model, picker, school, focus }: PickerProps) {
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

export function ChapterGoals({ model, focus }: Pick<PickerProps, 'model' | 'focus'>) {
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

export function SmartRecommendations({ model, school }: Omit<PickerProps, 'picker' | 'focus'>) {
  const domain = model.domain!
  const { recommendations, plannerClears, endingAfter } = domain
  const { lang, progress, orbCount, choose, displayTitle } = model
  const locale = { locale: lang }
  const smartRecommendations = useMemo(
    () => recommendations(progress, school, orbCount),
    [recommendations, progress, school, orbCount],
  )
  if (!smartRecommendations.items.length) {
    if (smartRecommendations.mode === 'explore') return <p className="text-sm">{m.ui_guide_complete({}, locale)}</p>
    if (smartRecommendations.mode === 'orbs' && smartRecommendations.reconcile) {
      return (
        <Button type="button" variant="outline" data-reconcile-orbs onClick={model.reviewProgress}>
          {m.ui_plan_reconcile({}, locale)}
        </Button>
      )
    }
    return <p role="status">{m.ui_plan_no_orb({}, locale)}</p>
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
