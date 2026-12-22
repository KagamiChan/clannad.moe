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
import { Badge } from '@/components/ui/badge'
import { Card, CardContent, CardHeader, CardTitle } from '@/components/ui/card'
import { Input } from '@/components/ui/input'
import { Toggle } from '@/components/ui/toggle'
import { ToggleGroup, ToggleGroupItem } from '@/components/ui/toggle-group'
import { DisclosureCard } from '@/components/ui/disclosure'
import { Link } from '@tanstack/react-router'
import {
  ArrowRight,
  ArrowUpRight,
  Check,
  CheckCircle2,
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
import { coreValue, m, routeLabel, type Lang } from './i18n'
import { LightOrbMark } from './brand'
import { EventIcon, RouteIcon } from './icons'
import { manifest, routeOfSection, sectionLink } from './manifest'
import { isKeyChoice, type Plan } from '@clannad/core/path-planner'
import type { PersistentGate, PlannerTarget } from '@clannad/core/planner-types'
import { FUKO_ENDINGS, MAX_ORBS, plannerClearKey, spend } from '@clannad/core/save'
import { linkClass, pivotClass, type PlannerTabProps, type PlannerControls } from './companion-model'
import {
  AFTER_STORY_CLEAR_SET,
  canContinue,
  chapterGoals,
  endingAfter,
  routeNotes,
  completionKeys,
  endingTargets,
  eventTargets,
  isCompleted,
  nextOrbs,
  resolveTargetId,
  orbTargets,
  pathPlanner,
  plannerClears,
  clearLabelTarget,
  plannerTargets,
  recommendations,
  requirementKey,
  schoolOrder,
  targetGroups,
  type TargetGroup,
  plannerData,
} from './planner-domain'

export * as domain from './planner-domain'

const targetRow =
  'flex w-full items-center justify-between gap-2 rounded-xl border border-[var(--border-soft)] bg-white px-2.5 py-2 text-left transition-colors hover:border-[var(--accent-sky-border)] hover:bg-[var(--accent-sky-soft)]/30 hover:shadow-xs'

const selectClass = 'w-full min-w-0'

const routeOf = (id: string) => routeOfSection(pathPlanner.sectionOf(id))?.id ?? 'public'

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
  const ending = endingAfter(item)
  return ending ? (
    <span className="block text-xs text-[var(--ink-secondary)]">
      {m.ui_plan_includes({ ending: model.displayTitle(ending.id) }, { locale: model.lang })}
    </span>
  ) : null
}

export function PlannerTab({ model, planner, picker, onTabChange }: PlannerTabProps) {
  const achievement = getSteamAchievement(planner.target)
  if (achievement && achievement.kind !== 'target') {
    return <AchievementOverviewView model={model} item={achievement} school={planner.history.school} />
  }
  const resolvedTargetId = resolveTargetId(planner.target)
  const chosen = plannerTargets.find((item) => item.id === resolvedTargetId)
  if (!chosen)
    return <TargetPicker focus={planner.focus} model={model} picker={picker} school={planner.history.school} />
  if (!planner.plan) return null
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

type PickerProps = Pick<PlannerTabProps, 'model' | 'picker'> & {
  focus: string
  school: PlannerControls['history']['school']
}

const filters = ['all', 'good', 'bad', 'incomplete'] as const

function targetsForGroup(group: TargetGroup): PlannerTarget[] {
  if (group === 'achievement') return []
  if (group === 'orb') return orbTargets
  if (group === 'event') return eventTargets
  return endingTargets
}

function filterTargets(
  targetsInGroup: PlannerTarget[],
  model: PlannerTabProps['model'],
  query: string,
  filter: PickerProps['picker']['filter'],
) {
  const { lang, displayTitle, chapterTitle, progress } = model
  const needle = query.trim().toLocaleLowerCase(lang)
  return targetsInGroup.filter((item) => {
    if (filter === 'good' && item.kind !== 'good' && item.kind !== 'true') return false
    if (filter === 'bad' && item.kind !== 'bad') return false
    if (filter === 'incomplete' && isCompleted(item, progress)) return false
    return [
      displayTitle(item.id),
      routeLabel(lang, routeOf(item.id)),
      chapterTitle(pathPlanner.sectionOf(item.id)),
      model.nodeIndex?.get(item.id)?.endingMeta?.safeTag,
    ].some((label) => label?.toLocaleLowerCase(lang).includes(needle))
  })
}

function pickerDisambiguation(id: string, targetsInGroup: PlannerTarget[], model: PlannerTabProps['model']) {
  const { displayTitle, chapterTitle } = model
  const tag = model.nodeIndex?.get(id)?.endingMeta?.safeTag
  const duplicates = targetsInGroup.filter(
    (item) => displayTitle(item.id) === displayTitle(id) && model.nodeIndex?.get(item.id)?.endingMeta?.safeTag === tag,
  )
  return duplicates.length < 2
    ? ''
    : chapterTitle(pathPlanner.sectionOf(id)) + ' (' + (duplicates.findIndex((item) => item.id === id) + 1) + ')'
}

function ChapterGoalsCard({
  goals,
  focus,
  model,
}: {
  goals: PlannerTarget[]
  focus: string
  model: PlannerTabProps['model']
}) {
  if (!goals.length) return null
  const { lang, choose, displayTitle } = model
  const locale = { locale: lang }
  return (
    <Card variant="muted" className="grid gap-2 p-2.5 text-xs" data-chapter-goals>
      <strong>{m.ui_plan_current({ route: routeLabel(lang, routeOf(focus)) }, locale)}</strong>
      {goals.map((item) => (
        <div key={item.id} className="grid gap-1 rounded-lg bg-white p-2">
          <div className="flex items-center gap-1.5 font-medium">
            <TargetBadge target={item} lang={lang} />
            {displayTitle(item.id)}
          </div>
          <EndingNote item={item} model={model} />
          <div className="flex flex-wrap gap-x-3 gap-y-1">
            <button type="button" className={linkClass} data-entry-target={item.id} onClick={() => choose(item.id)}>
              {m.ui_plan_entry({}, locale)}
            </button>
            <button
              type="button"
              className={linkClass}
              data-here-target={item.id}
              onClick={() => choose(item.id, undefined, focus)}
            >
              {m.ui_plan_here({ card: displayTitle(focus) }, locale)}
            </button>
          </div>
        </div>
      ))}
    </Card>
  )
}

function PickerControls({ model, picker }: Pick<PlannerTabProps, 'model' | 'picker'>) {
  const { lang, choose } = model
  const { group, query, setQuery, filter, setFilter } = picker
  const locale = { locale: lang }
  const categoryTitles: Record<TargetGroup, string> = {
    ending: m.ui_companion_endings_tab_count({ count: endingTargets.length }, locale),
    orb: m.ui_companion_orbs_tab_count({ count: orbTargets.length }, locale),
    achievement: m.ui_steam_count({ count: STEAM_ACHIEVEMENTS.length }, locale),
    event: m.ui_companion_events_tab_count({ count: eventTargets.length }, locale),
  }

  return (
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
          if (next) choose('', next)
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
          onChange={(event) => setQuery(event.target.value)}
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
  )
}

function TargetRouteList({
  model,
  group,
  query,
  filter,
  targetsInGroup,
  visibleTargets,
}: {
  model: PlannerTabProps['model']
  group: TargetGroup
  query: string
  filter: PickerProps['picker']['filter']
  targetsInGroup: PlannerTarget[]
  visibleTargets: PlannerTarget[]
}) {
  const { lang, choose, displayTitle, progress } = model
  const locale = { locale: lang }
  return (
    <div className="space-y-3" data-target-picker={group}>
      {group === 'achievement' && <AchievementList model={model} query={query} incomplete={filter === 'incomplete'} />}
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
                const done = isCompleted(item, progress)
                const meta = model.nodeIndex?.get(item.id)?.endingMeta
                const disambiguation = pickerDisambiguation(item.id, targetsInGroup, model)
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
                        <span className="mt-0.5 block text-[0.72rem] leading-snug text-[var(--ink-muted)]">
                          {meta.safeTag}
                        </span>
                      )}
                      {disambiguation && <span className="sr-only"> · {disambiguation}</span>}
                    </span>
                    {done && (
                      <Badge variant="leaf" className="p-1">
                        <Check size={13} aria-hidden="true" />
                        <span className="sr-only"> · {m.ui_plan_collected({}, locale)}</span>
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
  )
}

function TargetPicker({ model, picker, school, focus }: PickerProps) {
  const { lang, progress } = model
  const { group, query, filter } = picker
  const locale = { locale: lang }
  const targetsInGroup = targetsForGroup(group)
  const visibleTargets = filterTargets(targetsInGroup, model, query, filter)
  const idle = !query && filter === 'all' && group === 'ending'
  const goals = idle ? chapterGoals(focus) : []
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

  return (
    <>
      <ChapterGoalsCard goals={goals} focus={focus} model={model} />
      <PickerControls model={model} picker={picker} />
      {group !== 'achievement' && !visibleTargets.length && <p>{m.ui_plan_no_results({}, locale)}</p>}
      {idle && model.orbCount < 13 && orbTargets.every((item) => isCompleted(item, progress)) && (
        <Alert variant="warm">{m.ui_plan_mismatch({}, locale)}</Alert>
      )}
      {idle && <SmartRecommendations model={model} school={school} />}
      <TargetRouteList
        model={model}
        group={group}
        query={query}
        filter={filter}
        targetsInGroup={targetsInGroup}
        visibleTargets={visibleTargets}
      />
    </>
  )
}

function SmartRecommendations({ model, school }: Omit<PickerProps, 'picker' | 'focus'>) {
  const { lang, progress, orbCount, choose, displayTitle } = model
  const locale = { locale: lang }
  const smartRecommendations = useMemo(() => recommendations(progress, school, orbCount), [progress, school, orbCount])
  if (!smartRecommendations.items.length) {
    return smartRecommendations.mode === 'orbs' && !orbTargets.every((item) => isCompleted(item, progress)) ? (
      <p role="status">{m.ui_plan_no_orb({}, locale)}</p>
    ) : null
  }
  return (
    <Card variant="muted" data-smart-next={smartRecommendations.mode}>
      <CardHeader className="pb-2">
        <CardTitle className="flex items-start gap-1.5 text-balance text-xs text-[var(--accent-sky-deep)]">
          <Sparkles size={14} className="mt-0.5 shrink-0" aria-hidden="true" />
          <span>
            {smartRecommendations.mode === 'school'
              ? m.ui_companion_next_school({ left: smartRecommendations.left }, locale)
              : smartRecommendations.mode === 'orbs'
                ? m.ui_companion_next_orbs({}, locale)
                : smartRecommendations.mode === 'true'
                  ? m.ui_companion_next_true({}, locale)
                  : m.ui_companion_next_explore({}, locale)}
          </span>
        </CardTitle>
      </CardHeader>
      <CardContent className="grid gap-1.5">
        {smartRecommendations.items[0]?.id === plannerClears[spend.flag] && (
          <p className="m-0 text-xs">{m.ui_plan_wish({}, locale)}</p>
        )}
        {smartRecommendations.items.map((item) => {
          const ending = endingAfter(item)
          const isTrue = smartRecommendations.mode === 'true'
          return (
            <div key={item.id}>
              <button
                type="button"
                data-recommend-target={item.id}
                onClick={() => choose(item.id)}
                className={targetRow}
              >
                <span className="min-w-0 text-[0.82rem] font-medium">
                  <span className="flex items-center gap-1.5">
                    <TargetBadge target={item} lang={lang} />
                    {isTrue ? m.ui_companion_go_true({}, locale) : displayTitle(item.id)}
                  </span>
                  <EndingNote item={item} model={model} />
                </span>
                <ArrowRight size={14} className="shrink-0 text-[var(--accent-sky)]" aria-hidden="true" />
              </button>
              {ending && (
                <button type="button" className={cn(linkClass, 'px-2 py-1 text-xs')} onClick={() => choose(ending.id)}>
                  {m.ui_plan_route_ending({}, locale)} · {displayTitle(ending.id)}
                </button>
              )}
            </div>
          )
        })}
      </CardContent>
    </Card>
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
  model: Pick<AchievementProps['model'], 'progress' | 'lang' | 'displayTitle'>,
  query: string,
  incomplete: boolean,
  remaining = false,
) {
  const { progress, lang, displayTitle } = model
  const items = STEAM_ACHIEVEMENTS.map((item) => ({ item, ...presentAchievement(item, lang, progress) }))
  const needle = query.trim().toLocaleLowerCase(lang)
  return items.filter(({ item, unlocked, title, description }) => {
    if (remaining && item.kind === 'all-achievements') return false
    if ((remaining || incomplete) && unlocked) return false
    const labels = [title, description]
    labels.push(item.id)
    if (item.kind === 'target') labels.push(displayTitle(item.targetId), routeLabel(lang, routeOf(item.targetId)))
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
            onClick={() => choose(item.id, 'achievement')}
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
  const { lang, progress, displayTitle, choose, onToggle } = model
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
          onClick={() => choose('')}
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
  const { lang, progress, displayTitle, choose } = model
  const locale = { locale: lang }
  const { unlocked, title } = presentAchievement(item, lang, progress)
  const meter = achievementProgress(item, model)
  const orbs = useMemo(
    () => (item.kind === 'orbs' && !unlocked ? nextOrbs(progress, school) : []),
    [item.kind, unlocked, progress, school],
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
        <Link
          {...sectionLink(pathPlanner.sectionOf(item.nodeId), lang)}
          search={{ node: item.nodeId }}
          className={linkClass}
        >
          {displayTitle(item.nodeId)} ↗
        </Link>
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

export type PlanStatusTextInput = {
  status: Plan['status']
  effectiveAchieved: boolean
  confirming: boolean
  decisionCount: number
  schoolConflict: boolean
  lang: Lang
}

export function resolvePlanStatusText({
  status,
  effectiveAchieved,
  confirming,
  decisionCount,
  schoolConflict,
  lang,
}: PlanStatusTextInput): string {
  const locale = { locale: lang }
  if (effectiveAchieved) return m.ui_plan_collected({}, locale)
  if (status === 'conditional') {
    return decisionCount === 0
      ? m.ui_plan_conditional_none({}, locale)
      : m.ui_plan_conditional({ count: decisionCount }, locale)
  }
  if (status === 'unavailable') {
    return (schoolConflict ? m.ui_plan_school_conflict : m.ui_plan_restart)({}, locale)
  }
  if (status !== 'reachable') {
    return (confirming ? m.ui_plan_confirm : m.ui_plan_blocked)({}, locale)
  }
  return decisionCount === 0 ? m.ui_plan_none({}, locale) : m.ui_plan_ready({ count: decisionCount }, locale)
}

function ActiveTargetSummary({
  model,
  chosen,
  achievement,
  achieved,
  effectiveAchieved,
  hasOverlay,
  overlay,
  onOverlay,
}: {
  model: PlannerTabProps['model']
  chosen: PlannerTarget
  achievement: SteamAchievement | undefined
  achieved: boolean
  effectiveAchieved: boolean
  hasOverlay: boolean
  overlay: boolean
  onOverlay: (show: boolean) => void
}) {
  const { lang, choose, displayTitle, onToggle } = model
  const locale = { locale: lang }
  const targetMeta = achievement ? undefined : model.nodeIndex?.get(chosen.id)?.endingMeta
  const note = targetMeta?.guideNote

  return (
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
                <p className="mt-1 mb-0 text-[0.74rem] text-[var(--ink-muted)]">{targetMeta.safeTag}</p>
              )}
            </div>
            <Button
              data-change-target
              type="button"
              variant="ghost"
              size="sm"
              className="h-7 shrink-0 px-2 text-xs text-[var(--ink-secondary)]"
              onClick={() => choose('')}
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
      {!effectiveAchieved && hasOverlay && (
        <Toggle
          data-planner-overlay-toggle
          pressed={overlay}
          className="mt-2 w-full rounded-lg font-semibold"
          onPressedChange={onOverlay}
        >
          {overlay ? <Eye size={15} aria-hidden="true" /> : <EyeOff size={15} aria-hidden="true" />}
          {(overlay ? m.ui_plan_overlay_shown : m.ui_plan_overlay)({}, locale)}
        </Toggle>
      )}
      {note && (
        <p className="mt-1.5 mb-0 rounded-lg border border-[var(--border-soft)] bg-white px-2.5 py-1.5 text-[0.76rem] leading-relaxed text-[var(--ink-secondary)]">
          {note}
        </p>
      )}
    </Card>
  )
}

function PlanRecoveryAlerts({
  model,
  chosen,
  conflict,
  conflictSite,
  nextOrb,
  unlock,
  otherRequirements,
  effectiveAchieved,
  onTabChange,
  jump,
}: {
  model: PlannerTabProps['model']
  chosen: PlannerTarget
  conflict: ReturnType<ActiveProps['activePlan']['recovery']>['conflict']
  conflictSite: string | undefined
  nextOrb: ReturnType<ActiveProps['activePlan']['recovery']>['nextOrb']
  unlock: boolean
  otherRequirements: PersistentGate[]
  effectiveAchieved: boolean
  onTabChange: PlannerTabProps['onTabChange']
  jump: (id: string, dated?: boolean) => React.ReactNode
}) {
  const { lang, progress, choose, displayTitle, schoolLabel, schoolClearsCount, markSchool } = model
  const locale = { locale: lang }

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
      const id = clearLabelTarget(gate.flag, chosen)
      const targetItem = plannerTargets.find((item) => item.id === pivotId)
      return (
        <>
          <span className="min-w-0 wrap-anywhere">
            {gate.matches ? displayTitle(id) : m.ui_plan_clear_absent({ target: displayTitle(id) }, locale)}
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

  return (
    <>
      {conflict && conflictSite && (
        <Alert variant="warm" data-plan-rewind className="space-y-1 text-sm">
          <strong>{m.ui_plan_rewind({}, locale)}</strong>
          {conflict.before && (
            <>
              <div>
                {conflict.before.map((choice, i) => (
                  <span key={choice}>
                    {i > 0 && ' / '}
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
                {index > 0 && ' / '}
                {id && id !== conflict.key ? (
                  jump(pathPlanner.siteChoice(conflictSite, id), true)
                ) : (
                  <>
                    {jump(conflictSite, true)} · {answerLabel(model, conflict.key, id)}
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
    </>
  )
}

function PlanHistorySummary({
  model,
  planner,
  chosen,
  activePlan,
  isAfterTarget,
  effectiveAchieved,
  colon,
  children,
}: {
  model: PlannerTabProps['model']
  planner: PlannerTabProps['planner']
  chosen: PlannerTarget
  activePlan: ActiveProps['activePlan']
  isAfterTarget: boolean
  effectiveAchieved: boolean
  colon: string
  children?: React.ReactNode
}) {
  const { lang, displayTitle, chapterTitle } = model
  const { focus, history, onHistory } = planner
  const locale = { locale: lang }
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
  const startLabel = history.start
    ? displayTitle(history.start)
    : isAfterTarget
      ? m.ui_companion_start_after({}, locale)
      : m.ui_companion_start_school({}, locale)

  return (
    <>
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

      {children}

      {!effectiveAchieved &&
        activePlan.inferred?.map(([key, answer]) => {
          const site = pathPlanner.activeSite(key, history.start)
          return (
            <p className="text-xs" key={key} data-plan-inferred={key}>
              <strong>{m.ui_plan_critical({}, locale)}</strong> · {historyTitle(site, displayTitle, chapterTitle)}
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
              {historyTitle(site, displayTitle, chapterTitle, { colon, answer: answerLabel(model, key, answer, site) })}
            </button>
          ))}
        </div>
      )}
    </>
  )
}

function PlanNotesDisclosure({
  model,
  target,
  chosenId,
  historyStart,
  notes,
  prior,
  automatic,
  jump,
}: {
  model: PlannerTabProps['model']
  target: string
  chosenId: string
  historyStart: string | undefined
  notes: ActiveProps['activePlan']['conditions']
  prior: ReturnType<typeof routeNotes>['prior']
  automatic: ReturnType<typeof routeNotes>['automatic']
  jump: (id: string, dated?: boolean) => React.ReactNode
}) {
  const { lang, displayTitle, chapterTitle } = model
  const locale = { locale: lang }
  const noteGroups = [
    { key: 'prior', title: m.ui_plan_prior({}, locale), items: prior },
    { key: 'automatic', title: m.ui_plan_automatic({}, locale), items: automatic },
  ].filter((group) => group.items.length > 0)

  return (
    <DisclosureCard key={target} data-plan-notes summary={m.ui_plan_notes({ count: notes.length }, locale)}>
      {noteGroups.map(({ key, title, items }) => (
        <section key={key} className="mt-3 text-xs">
          <h4 className="font-semibold">{title}</h4>
          <ul className="mt-2 grid gap-1.5">
            {items.map(({ node, branch, date, skipped }) => (
              <li key={node}>
                <span className="text-[var(--ink-secondary)]">
                  {date ? displayTitle(date) : chapterTitle(pathPlanner.sectionOf(node))} ·{' '}
                </span>
                {jump(node)}
                {branch !== node && <> → {jump(branch)}</>}
                {skipped?.map((skipKey) => (
                  <span key={skipKey} className="block">
                    {displayTitle(pathPlanner.activeSite(skipKey, historyStart ?? chosenId))} ·{' '}
                    {m.ui_plan_history_skip({}, locale)}
                  </span>
                ))}
              </li>
            ))}
          </ul>
        </section>
      ))}
    </DisclosureCard>
  )
}

function ActivePlanView({ model, planner, chosen, activePlan, onTabChange }: ActiveProps) {
  const { lang, progress, displayTitle } = model
  const { target, history, overlay, onOverlay, replayTarget, setReplayTarget } = planner
  const locale = { locale: lang }
  const colon = lang === 'en' ? ': ' : '：'
  const { canReplay } = activePlan
  const { questions, conflict, nextOrb } = activePlan.recovery()
  const conflictSite = conflict && pathPlanner.activeSite(conflict.key, history.start ?? chosen.id)
  const announce = useAnnounce()
  const rewindSummary =
    conflict && conflictSite
      ? [
          m.ui_plan_rewind({}, locale),
          ...(conflict.before
            ? [conflict.before.map(displayTitle).join(' / '), m.ui_plan_rewind_then({}, locale)]
            : []),
          conflict.accepts.map((id) => answerLabel(model, conflict.key, id, conflictSite)).join(' / '),
        ].join(' ')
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
      <Link
        {...sectionLink(section, lang)}
        search={{ node: id }}
        state={{ guideStep: id }}
        resetScroll={false}
        className={linkClass}
        data-plan-node={id}
      >
        {dated && plannerData.saveDates[id] && displayTitle(plannerData.saveDates[id]) + ' '}
        {displayTitle(id)} <ArrowUpRight size={12} className="inline" aria-hidden="true" />
      </Link>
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
  const statusText = resolvePlanStatusText({
    status: activePlan.status,
    effectiveAchieved,
    confirming,
    decisionCount: count,
    schoolConflict: Boolean(conflict?.school),
    lang,
  })

  const persistent = activePlan.missing.filter((g) => g.kind !== 'history')
  const otherRequirements = isAfterTarget
    ? persistent.filter((g) => g.kind !== 'clear' || !g.matches || !AFTER_STORY_CLEAR_SET.has(g.flag))
    : persistent
  const unlock = otherRequirements.length < persistent.length
  const notes = activePlan.conditions
  const { prior, automatic } = routeNotes(activePlan)

  return (
    <>
      {/* Target summary strip */}
      <ActiveTargetSummary
        model={model}
        chosen={chosen}
        achievement={achievement}
        achieved={achieved}
        effectiveAchieved={effectiveAchieved}
        hasOverlay={Boolean(activePlan.overlay)}
        overlay={overlay}
        onOverlay={onOverlay}
      />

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

      <PlanHistorySummary
        model={model}
        planner={planner}
        chosen={chosen}
        activePlan={activePlan}
        isAfterTarget={isAfterTarget}
        effectiveAchieved={effectiveAchieved}
        colon={colon}
      >
        <PlanRecoveryAlerts
          model={model}
          chosen={chosen}
          conflict={conflict}
          conflictSite={conflictSite}
          nextOrb={nextOrb}
          unlock={unlock}
          otherRequirements={otherRequirements}
          effectiveAchieved={effectiveAchieved}
          onTabChange={onTabChange}
          jump={jump}
        />
      </PlanHistorySummary>

      {effectiveAchieved && chosen.kind === 'good' && <p className="text-sm">{m.ui_save_finished({}, locale)}</p>}
      {!effectiveAchieved && questions.length > 0 && (
        <HistoryQuestions model={model} planner={planner} inputs={questions} />
      )}
      {/* Keep unresolved choices visible alongside known traps. */}
      {!effectiveAchieved && (ready || conditional) && count > 0 && (
        <section className="grid gap-2" aria-label={m.ui_plan_choices({}, locale)}>
          <PlanChecklist model={model} planner={planner} decisions={decisions} showReplay={showReplay} jump={jump} />
          {ready && activePlan.choices.every((step) => step.kind === 'free' || decisions.includes(step)) && (
            <p className="m-0 text-xs text-muted-foreground">{m.ui_plan_unlisted({}, locale)}</p>
          )}
        </section>
      )}

      {!effectiveAchieved && notes.length > 0 && (
        <PlanNotesDisclosure
          model={model}
          target={target}
          chosenId={chosen.id}
          historyStart={history.start}
          notes={notes}
          prior={prior}
          automatic={automatic}
          jump={jump}
        />
      )}
    </>
  )
}

type PlanDetails = Pick<PlannerTabProps, 'model' | 'planner'> & { showReplay: boolean }

function answerLabel({ lang, displayTitle }: PlanDetails['model'], key: string, answer: string | null, site = key) {
  const locale = { locale: lang }
  if (!plannerData.questions[key]) return (answer === null ? m.ui_plan_history_no : m.ui_plan_history_yes)({}, locale)
  if (answer === null) return m.ui_plan_history_skip({}, locale)
  return answer === key ? m.ui_plan_menu_exit({}, locale) : displayTitle(pathPlanner.siteChoice(site, answer))
}

function historyTitle(
  key: string,
  displayTitle: (id: string) => string,
  chapterTitle: (id: string) => string,
  confirmed?: { colon: string; answer: string },
) {
  const parent = pathPlanner.observationParent(key)
  const date = plannerData.saveDates[key]
  const heading = date ? displayTitle(date) : chapterTitle(pathPlanner.sectionOf(key))
  return historyLabel(heading, parent && displayTitle(parent), displayTitle(key), confirmed)
}

function HistoryQuestions({
  model,
  planner,
  inputs,
}: Pick<PlanDetails, 'model' | 'planner'> & {
  inputs: ReturnType<ActiveProps['activePlan']['recovery']>['questions']
}) {
  const { lang, chapterTitle, displayTitle } = model
  const { history, onHistory } = planner
  const locale = { locale: lang }
  function historyInput({ key, scope, options, skip, required, accepts }: (typeof inputs)[number]) {
    const site = pathPlanner.activeSite(key, history.start ?? planner.target)
    const label = (id: string | null) => answerLabel(model, key, id, site)
    const needed = accepts.map(label)
    return (
      <label className="block space-y-1" key={scope + ':' + key}>
        <span className="block font-semibold wrap-anywhere">{historyTitle(site, displayTitle, chapterTitle)}</span>
        {required && (
          <small className="block text-[var(--accent-leaf)]">
            {m.ui_plan_critical({}, locale)} · {needed.join(' / ')}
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
    <Link
      {...sectionLink(pathPlanner.sectionOf(menu), lang)}
      search={{ node: menu }}
      resetScroll={false}
      className={linkClass}
    >
      {m.ui_save_check({}, locale)}
    </Link>
  )
  function entry(point: (typeof entries)[number]) {
    if (point.kind !== 'return') return null
    const { step } = point
    const destination = point.arms[0].destinations[0]
    return (
      <div key={step.visit} data-save-return={step.menu} className="grid min-w-0 gap-1 py-2">
        <strong>{historyTitle(step.menu, displayTitle, chapterTitle)}</strong>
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
              {date && displayTitle(date) !== title ? title + ' · ' + displayTitle(date) : title}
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
                      aria-label={m.ui_plan_complete({}, locale) + ' ' + displayTitle(step.menu)}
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
