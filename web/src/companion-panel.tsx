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
  Sparkles,
} from 'lucide-react'
import { Button } from '@/components/ui/button'
import { NativeSelect } from '@/components/ui/native-select'
import { cn } from '@/lib/utils'
import { getEndingMeta } from './ending-meta'
import { coreValue, m, routeLabel, type Lang } from './i18n'
import { LightOrbMark } from './brand'
import { EventIcon, RouteIcon } from './icons'
import { manifest, sectionLink } from './manifest'
import { isKeyChoice, type Plan } from './path-planner'
import type { PersistentGate, HistoryGate, PlannerTarget } from './planner-types'
import { plannerClearKey } from './save'
import { linkClass, pivotClass, type PlannerTabProps, type PlannerControls } from './companion-model'
import {
  AFTER_STORY_CLEAR_SET, canContinue, completionKeys, endingTargets, eventTargets, feasibleOrb, isCompleted,
  orbTargets, pathPlanner, plannerClears, plannerTargets, recommendations, requirementKey,
  schoolOrder, targetGroups, type TargetGroup,
} from './planner-domain'
import plannerData from 'virtual:guide-planner-data.js'

export * as domain from './planner-domain'

const sectionsByRoute = new Map(
  manifest.routes.map((route) => [route.id, new Set(route.sections.map((s) => s.sectionId))]),
)
const selectClass = 'w-full min-w-0'

const routeOf = (id: string) => manifest.routes.find(r =>
  sectionsByRoute.get(r.id)?.has(pathPlanner.sectionOf(id)))?.id ?? 'public'

const eventMarks: Record<string, string> = {
  tomoyo_0520: '64HIT',
  apr23_0660: 'Spell',
  yukine_0050: 'Spell',
  sunohara_0130: 'FakeGF',
  sunohara_0170: 'FakeGF',
  sunohara_0270: 'FakeGF',
  sunohara_0370: 'FakeGF',
  sunohara_0470: 'FakeGF',
  fuuko_0850: 'Master',
  nagisa_1330: 'Master',
  nagisa_1360: 'Master',
  nagisa_1630: 'Basketball',
  after_story_1250: 'Graduation',
}

function TargetBadge({ target: { kind, id }, lang }: { target: PlannerTarget; lang: Lang }) {
  const locale = { locale: lang }
  if (kind === 'orb') {
    return <LightOrbMark size={18} className="shrink-0" />
  }
  if (kind === 'event') {
    const mark = eventMarks[id]
    return (
      <span role="img" aria-label={m.ui_plan_event({}, locale)} className="inline-flex shrink-0 items-center justify-center rounded-md border border-[#bdd9f0] bg-[#eaf4fc] p-0.5 text-[#1b5386]">
        {mark ? <EventIcon mark={mark} size={16} /> : <Sparkles size={13} aria-hidden="true" />}
      </span>
    )
  }
  const [label, colors] = ({
    true: [m.ui_companion_badge_true, 'border-[#e7cb85] bg-[#fdf3d7] text-[#8a580e]'],
    good: [m.ui_companion_badge_good, 'border-[#aad7be] bg-[#e9f8ef] text-[#1c643e]'],
    bad: [m.ui_companion_badge_bad, 'border-[#efc4cf] bg-[#fff1f4] text-[#9c2a46]'],
    ending: [m.ui_companion_badge_ending, 'border-[var(--border-soft)] bg-[#f3f6fa] text-[var(--ink-secondary)]'],
  } as const)[kind]
  return (
    <span className={cn(
      'inline-flex shrink-0 items-center rounded-md border px-1.5 py-px text-[10px] font-bold tracking-wide',
      colors,
    )}>
      {label({}, locale)}
    </span>
  )
}

export function PlannerTab({ model, planner, picker, onTabChange }: PlannerTabProps) {
  const chosen = plannerTargets.find(item => item.id === planner.target)
  if (!chosen) return <TargetPicker model={model} picker={picker} school={planner.history.school} />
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
  school: PlannerControls['history']['school']
}

function TargetPicker({ model, picker, school }: PickerProps) {
  const { lang, choose, displayTitle, chapterTitle, progress } = model
  const { group, query, setQuery, filter, setFilter } = picker
  const locale = { locale: lang }
  const isTargetCompleted = (item: PlannerTarget) => isCompleted(item, progress)
  const targetsInGroup =
    group === 'orb' ? orbTargets : group === 'event' ? eventTargets : endingTargets

  const visibleTargets = targetsInGroup.filter((item) => {
    if (filter === 'good' && item.kind !== 'good' && item.kind !== 'true') return false
    if (filter === 'bad' && item.kind !== 'bad') return false
    if (filter === 'incomplete' && isTargetCompleted(item)) return false
    return [
      displayTitle(item.id),
      routeLabel(lang, routeOf(item.id)),
      chapterTitle(pathPlanner.sectionOf(item.id)),
      getEndingMeta(item.id, lang)?.safeTag,
    ].some((label) => label?.toLocaleLowerCase(lang).includes(query.trim().toLocaleLowerCase(lang)))
  })
  function pickerLabel(id: string) {
    const tag = getEndingMeta(id, lang)?.safeTag
    const label = displayTitle(id) + (tag ? ' · ' + tag : '')
    const duplicates = targetsInGroup.filter(
      (item) =>
        displayTitle(item.id) === displayTitle(id) && getEndingMeta(item.id, lang)?.safeTag === tag,
    )
    return duplicates.length < 2
      ? label
      : label +
          ' · ' +
          chapterTitle(pathPlanner.sectionOf(id)) +
          ' (' +
          (duplicates.findIndex((item) => item.id === id) + 1) +
          ')'
  }

  const idle = !query && filter === 'all' && group === 'ending'
  const categoryTitles: Record<TargetGroup, string> = {
    ending: m.ui_companion_endings_tab_count({ count: endingTargets.length }, locale),
    orb: m.ui_companion_orbs_tab_count({ count: orbTargets.length }, locale),
    event: m.ui_companion_events_tab_count({ count: eventTargets.length }, locale),
  }

  return (
    <>
      <div className="space-y-2">
        <div className="flex flex-wrap gap-1">
          {targetGroups.map((key) => (
            <Button
              key={key}
              variant={group === key ? 'default' : 'outline'}
              size="sm"
              type="button"
              className="h-7 px-2 text-xs"
              aria-pressed={group === key}
              onClick={() => {
                if (group !== key) {
                  choose('', key)
                }
              }}
            >
              {categoryTitles[key]}
            </Button>
          ))}
        </div>
        <input
          type="search"
          data-plan-target
          value={query}
          aria-label={m.ui_plan_search({}, locale)}
          placeholder={m.ui_plan_search({}, locale)}
          className="w-full rounded-lg border border-[var(--border-strong)] bg-white px-3 py-1.5 text-base"
          onChange={(event) => setQuery(event.target.value)}
        />
        <div className="flex flex-wrap gap-1">
          {(['all', 'good', 'bad', 'incomplete'] as const).map(
            (key) =>
              (group === 'ending' || key === 'all' || key === 'incomplete') && (
                <button
                  type="button"
                  key={key}
                  data-plan-filter={key}
                  aria-pressed={filter === key}
                  onClick={() => setFilter(key)}
                  className="rounded-full border px-2 py-1 text-xs aria-pressed:border-sky-300 aria-pressed:bg-sky-50 aria-pressed:text-sky-900"
                >
                  {key === 'all'
                    ? m.ui_plan_all({}, locale)
                    : key === 'incomplete'
                      ? m.ui_plan_incomplete({}, locale)
                      : key === 'good'
                        ? m.ui_plan_filter_positive({}, locale)
                        : m.ui_plan_filter_bad({}, locale)}
                </button>
              ),
          )}
        </div>
      </div>
      {!visibleTargets.length && (
        <p role="status">{m.ui_plan_no_results({}, locale)}</p>
      )}
      {idle && model.orbCount < 13 && orbTargets.every(isTargetCompleted) && (
        <p role="status" className="rounded-lg bg-amber-50 p-2 text-amber-900">
          {m.ui_plan_mismatch({}, locale)}
        </p>
      )}
      {idle && <SmartRecommendations model={model} school={school} />}
      <div className="space-y-3" data-target-picker={group}>
        {manifest.routes.map((route) => {
          const items = visibleTargets.filter((item) =>
            sectionsByRoute.get(route.id)?.has(pathPlanner.sectionOf(item.id)),
          )
          if (!items.length) return null
          return (
            <section key={route.id} className="space-y-1">
              <h3 className="m-0 flex items-center gap-1.5 px-1 text-[0.74rem] font-semibold text-[var(--ink-muted)]">
                <RouteIcon routeId={route.id} size={14} className="shrink-0" />
                <span>{routeLabel(lang, route.id)}</span>
              </h3>
              <div className="grid gap-1">
                {items.map((item) => {
                  const done = isTargetCompleted(item)
                  const meta = getEndingMeta(item.id, lang)
                  return (
                    <button
                      key={item.id}
                      type="button"
                      aria-label={
                        pickerLabel(item.id) +
                        (done ? ' · ' + m.ui_plan_collected({}, locale) : '')
                      }
                      data-pick-target={item.id}
                      onClick={() => choose(item.id)}
                      className="flex w-full items-center justify-between gap-2 rounded-lg border border-[var(--border-soft)] bg-white px-2.5 py-1.5 text-left transition-colors hover:border-[var(--accent-sky-border)] hover:bg-[#f6fafe]"
                    >
                      <span className="min-w-0 flex-1">
                        <span className="flex items-center gap-1.5">
                          <TargetBadge target={item} lang={lang} />
                          <span className="min-w-0 text-[0.82rem] font-medium text-[var(--ink-primary)] [overflow-wrap:anywhere]">
                            {displayTitle(item.id)}
                          </span>
                        </span>
                        {meta?.safeTag && (
                          <span className="mt-0.5 block text-[0.72rem] leading-snug text-[var(--ink-muted)]">
                            {meta.safeTag}
                          </span>
                        )}
                      </span>
                      {done && (
                        <Check
                          size={14}
                          strokeWidth={2.5}
                          role="img"
                          className="mt-0.5 shrink-0 text-[#2b7a52]"
                          aria-label={m.ui_plan_collected({}, locale)}
                        />
                      )}
                    </button>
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

function SmartRecommendations({ model, school }: Omit<PickerProps, 'picker'>) {
  const { lang, progress, orbCount, choose, displayTitle, schoolLabel } = model
  const locale = { locale: lang }
  const smartRecommendations = recommendations(progress, school, orbCount)
  if (!smartRecommendations.items.length) {
    return smartRecommendations.mode === 'orbs' && !orbTargets.every(item => isCompleted(item, progress))
      ? <p role="status">{m.ui_plan_no_orb({}, locale)}</p>
      : null
  }
  return (
    <section
      className={cn(
        'space-y-2 rounded-xl border p-3',
        smartRecommendations.mode === 'true'
          ? 'border-[#e7cb85] bg-[linear-gradient(135deg,#fffcf0_0%,#fdf3d7_100%)]'
          : 'border-[var(--accent-sky-border)]/75 bg-[#f5fafe]',
      )}
      data-smart-next={smartRecommendations.mode}
    >
      <h3 className="m-0 flex items-start gap-1.5 text-xs font-semibold text-[var(--ink-primary)] [&>svg]:mt-0.5 [&>svg]:shrink-0">
        <Sparkles
          size={13}
          className={
            smartRecommendations.mode === 'true'
              ? 'text-[#b57312]'
              : 'text-[var(--accent-sky)]'
          }
          aria-hidden="true"
        />
        <span>
          {smartRecommendations.mode === 'school'
            ? m.ui_companion_next_school(
                { left: smartRecommendations.left },
                locale,
              )
            : smartRecommendations.mode === 'orbs'
              ? m.ui_companion_next_orbs({}, locale)
              : smartRecommendations.mode === 'true'
                ? m.ui_companion_next_true({}, locale)
                : m.ui_companion_next_explore({}, locale)}
        </span>
      </h3>
      <div className="grid gap-1.5">
        {smartRecommendations.items[0]?.id === plannerClears[32] && (
          <p className="m-0 text-xs">{m.ui_plan_wish({}, locale)}</p>
        )}
        {smartRecommendations.items.map((item) => {
          const routeId = routeOf(item.id)
          const isTrue = smartRecommendations.mode === 'true'
          return (
            <button
              key={item.id}
              type="button"
              data-recommend-target={item.id}
              onClick={() => choose(item.id)}
              className={cn(
                'flex w-full items-center justify-between gap-2 rounded-lg border px-2.5 py-2 text-left transition-colors',
                isTrue
                  ? 'border-[#dfb355] bg-white/90 font-semibold text-[#7a4b09] hover:bg-white'
                  : 'border-[var(--border-soft)] bg-white text-[var(--ink-primary)] hover:border-[var(--accent-sky)] hover:bg-[var(--accent-sky-soft)]/50',
              )}
            >
              <span className="flex min-w-0 items-center gap-2">
                <RouteIcon routeId={routeId} size={16} className="shrink-0" />
                <span className="min-w-0 truncate text-[0.82rem] font-medium">
                  {isTrue
                    ? '✦ ' + m.ui_companion_go_true({}, locale)
                    : smartRecommendations.mode === 'school'
                      ? schoolLabel(item.id)
                      : displayTitle(item.id)}
                </span>
              </span>
              <ArrowRight
                size={14}
                className="shrink-0 text-[var(--accent-sky)]"
                aria-hidden="true"
              />
            </button>
          )
        })}
      </div>
    </section>
  )
}

type ActiveProps = Pick<PlannerTabProps, 'model' | 'planner' | 'onTabChange'> & {
  chosen: PlannerTarget
  activePlan: NonNullable<PlannerControls['plan']>
}

function ActivePlanView({ model, planner, chosen, activePlan, onTabChange }: ActiveProps) {
  const { lang, progress, choose, displayTitle, chapterTitle, schoolLabel, schoolClearsCount,
    markSchool, onToggle } = model
  const { focus, target, history, onHistory, overlay, onOverlay, spoilerShield,
    replayTarget, setReplayTarget } = planner
  const locale = { locale: lang }
  const colon = lang === 'en' ? ': ' : '：'
  const { canReplay } = activePlan
  const showReplay = canReplay && replayTarget === target
  const jump = (id: string) => {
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
        {displayTitle(id)} <ArrowUpRight size={12} className="inline" aria-hidden="true" />
      </Link>
    )
  }

  const pivot = (id: string, isOrb = false) => (
    <button
      type="button"
      aria-label={m.ui_plan_pivot({ target: displayTitle(id) }, locale)}
      className={pivotClass}
      onClick={() => choose(id)}
      data-plan-pivot={id}
    >
      {(isOrb ? m.ui_companion_get_orb : m.ui_plan_action)({}, locale)} →
    </button>
  )

  function missingRequirement(gate: PersistentGate) {
    if (gate.kind === 'clear') {
      const id = plannerData.clears[gate.flag]
      const targetItem = plannerTargets.find((item) => item.id === id)
      return (
        <>
          <span className="min-w-0 [overflow-wrap:anywhere]">
            {gate.matches
              ? displayTitle(id)
              : m.ui_plan_clear_absent({ target: displayTitle(id) }, locale)}
          </span>
          {gate.matches && id !== target && targetItem && pivot(id, targetItem.kind === 'orb')}
        </>
      )
    }
    const req = gate.requirement
    if (req.kind === 'event') {
      return (
        <div className="flex w-full items-center justify-between gap-2">
          <span>
            {m.ui_plan_event_need(
              { event: coreValue(lang, 'event.' + req.key + '.label', req.key) },
              locale,
            )}
          </span>
          <button
            type="button"
            className={pivotClass}
            onClick={() => onTabChange('progress')}
          >
            {m.ui_companion_tab_progress({}, locale)} →
          </button>
        </div>
      )
    }
    const count = 'minimum' in req ? req.minimum : 'maximum' in req ? req.maximum : req.exact
    const held = model.orbCount
    const suggestion =
      count <= held
        ? undefined
        : plannerTargets
            .filter(
              (item) =>
                item.kind === 'orb' &&
                item.id !== target &&
                item.flag !== undefined &&
                !progress.includes(plannerClearKey(item.flag)),
            )
            .find(item => feasibleOrb(item, progress, history.school)) ?? pathPlanner.wishForFuko(progress)
    return (
      <>
        <span>
          {('minimum' in req ? m.ui_plan_orbs_min : 'maximum' in req ? m.ui_plan_need_orbs_max : m.ui_plan_orbs_exact)({ count, held }, locale)}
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
  const StatusIcon = effectiveAchieved
    ? CheckCircle2
    : ready || conditional
      ? ListChecks
      : LockKeyhole
  const count = decisions.length
  const statusText = effectiveAchieved
    ? m.ui_plan_collected({}, locale)
    : conditional
      ? count === 0
        ? m.ui_plan_conditional_none({}, locale)
        : m.ui_plan_conditional({ count }, locale)
      : !ready
        ? activePlan.status === 'unavailable'
          ? (isAfterTarget && (!history.start || history.start === plannerData.roots.after) && Object.keys(history.school ?? {}).length
              ? m.ui_plan_school_conflict : m.ui_plan_restart)({}, locale)
          : m.ui_plan_blocked({}, locale)
        : count === 0
          ? m.ui_plan_none({}, locale)
          : m.ui_plan_ready({ count }, locale)

  const persistent = activePlan.missing.filter((g) => g.kind !== 'history')
  const otherRequirements = isAfterTarget
    ? persistent.filter(g => g.kind !== 'clear' || !g.matches || !AFTER_STORY_CLEAR_SET.has(g.flag))
    : persistent
  const unlock = otherRequirements.length < persistent.length
  const questions = persistent.length
    ? []
    : activePlan.missing.filter(g => g.kind === 'history')
  const notes = activePlan.conditions.filter((check) => !check.modeled)
  const continueHere = canContinue(focus, target, history, activePlan)
  const scopes: ('current' | 'school')[] = isAfterTarget ? ['current', 'school'] : ['current']
  const answers = scopes.flatMap((scope) =>
    Object.entries(history[scope] ?? {}).map(([key, answer]) => ({ scope, key, answer })),
  )
  const targetMeta = getEndingMeta(chosen.id, lang)
  const startLabel = history.start
    ? displayTitle(history.start)
    : isAfterTarget
      ? m.ui_companion_start_after({}, locale)
      : m.ui_companion_start_school({}, locale)

  return (
    <>
      {/* Target summary strip */}
      <div className="rounded-xl border border-[var(--border-soft)] bg-[#f8fbfe] p-2.5 guide-mobile:py-1">
        <div className="flex items-start justify-between gap-2">
          <div className="min-w-0 flex-1">
            <div className="flex flex-wrap items-center gap-1.5">
              <TargetBadge target={chosen} lang={lang} />
              <strong className="text-[0.88rem] text-[var(--ink-primary)] [overflow-wrap:anywhere]">
                {displayTitle(chosen.id)}
              </strong>
            </div>
            {targetMeta?.safeTag && (
              <p className="mt-1 mb-0 text-[0.74rem] text-[var(--ink-muted)]">
                {targetMeta.safeTag}
              </p>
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
          <button type="button" data-plan-completion aria-pressed={achieved}
            className={cn(linkClass, 'mt-2 text-xs')} onClick={() => onToggle(chosen.id)}>
            {(achieved ? m.ui_plan_undo_done : m.ui_plan_mark_done)({}, locale)}
          </button>
        )}
        {!effectiveAchieved && activePlan.overlay && (
          <button
            type="button"
            data-planner-overlay-toggle
            aria-pressed={overlay}
            className={cn(
              'mt-2 flex w-full cursor-pointer items-center justify-center gap-2 rounded-lg border px-2.5 py-2 text-xs font-semibold transition-colors',
              overlay
                ? 'border-[#8fc9ab] bg-[#ebf8f1] text-[#1b5a3c] hover:bg-[#ddf2e6]'
                : 'border-[var(--border-strong)] bg-white text-[var(--ink-secondary)] hover:border-[#8fc9ab]',
            )}
            onClick={() => onOverlay(!overlay)}
          >
            {overlay ? <Eye size={15} aria-hidden="true" /> : <EyeOff size={15} aria-hidden="true" />}
            {(overlay ? m.ui_plan_overlay_shown : m.ui_plan_overlay)({}, locale)}
          </button>
        )}
        {targetMeta?.spoilerNote && !spoilerShield && (
          <p className="mt-1.5 mb-0 rounded-lg border border-[var(--border-soft)] bg-white px-2.5 py-1.5 text-[0.76rem] leading-relaxed text-[var(--ink-secondary)]">
            {targetMeta.spoilerNote}
          </p>
        )}
      </div>

      {/* Status banner */}
      <div
        role="status"
        className={cn(
          'flex items-center gap-2 rounded-xl px-3 py-2 text-[0.82rem] font-semibold guide-mobile:px-2 guide-mobile:py-1 guide-mobile:text-xs',
          effectiveAchieved
            ? 'bg-emerald-50 text-emerald-900'
            : ready
              ? 'bg-sky-50 text-sky-900'
              : conditional
                ? 'bg-sky-50 text-sky-900'
                : 'bg-amber-50 text-amber-900',
        )}
      >
        <StatusIcon size={16} className="shrink-0" aria-hidden="true" />
        <span className="min-w-0 flex-1">{statusText}</span>
        {canReplay && (
          <button
            type="button"
            className="shrink-0 rounded-md border border-current/25 bg-white px-2 py-0.5 text-[0.72rem] font-medium text-inherit hover:underline"
            onClick={() => setReplayTarget(showReplay ? '' : target)}
          >
            {(showReplay ? m.ui_companion_hide_replay : m.ui_companion_view_replay)(
              {},
              locale,
            )}
          </button>
        )}
      </div>

      {!effectiveAchieved &&
        (activePlan.status !== 'blocked' ||
          continueHere ||
          history.start ||
          answers.length > 0) && (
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
                {(isAfterTarget ? m.ui_plan_from_after : m.ui_plan_from_title)(
                  {},
                  locale,
                )}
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

      {/* Missing prerequisites */}
      {unlock && (
        <section data-plan-unlock className="space-y-2 rounded-xl border border-[#e7cb85] bg-[#fffcf2] p-3 text-xs">
          <h3 className="m-0 font-semibold">{m.ui_plan_unlock_title({ done: schoolClearsCount }, locale)}</h3>
          <Button type="button" size="sm" className="h-auto w-full whitespace-normal py-2 text-xs" onClick={() => markSchool(true)}>
            {m.ui_plan_unlock_after_story({}, locale)}
          </Button>
          <details>
            <summary className="cursor-pointer py-1 font-medium">{m.ui_plan_remaining({}, locale)}</summary>
            <ul className="divide-y divide-amber-200/70">
              {schoolOrder.filter(flag => !progress.includes(plannerClearKey(flag))).map(flag => {
                const id = plannerClears[flag]
                return <li key={flag} className="flex items-center justify-between gap-2 py-2">
                  <span>{schoolLabel(id)}</span>
                  {pivot(id)}
                </li>
              })}
            </ul>
          </details>
        </section>
      )}
      {!effectiveAchieved && otherRequirements.length > 0 && (
        <ul
          className="divide-y divide-amber-200/70 rounded-xl border border-[#e7cb85] bg-[#fffcf2] px-3 py-1 text-xs"
          aria-label={m.ui_plan_blocked({}, locale)}
        >
          {otherRequirements.map((gate) => (
            <li
              className="flex items-center justify-between gap-2 py-2"
              key={requirementKey(gate)}
            >
              {missingRequirement(gate)}
            </li>
          ))}
        </ul>
      )}

      {!effectiveAchieved && answers.length > 0 && (
        <div className="flex flex-wrap gap-1">
          {answers.map(({ scope, key, answer }) => (
            <button
              key={scope + key}
              type="button"
              data-answer={key}
              className="rounded-lg bg-sky-50 px-2 py-1 text-left text-xs text-sky-900"
              onClick={() => {
                const remaining = { ...history[scope] }
                delete remaining[key]
                onHistory({ ...history, [scope]: remaining })
              }}
            >
              {chapterTitle(pathPlanner.sectionOf(key))} · {displayTitle(key)}
              {colon}
              {answer === null
                ? (plannerData.questions[key]
                    ? m.ui_plan_history_skip
                    : m.ui_plan_history_no)({}, locale)
                : answer === key
                  ? m.ui_plan_history_yes({}, locale)
                  : displayTitle(answer)}{' '}
              ×
            </button>
          ))}
        </div>
      )}

      {!effectiveAchieved && questions.length > 0 && (
        <HistoryQuestions model={model} planner={planner} questions={questions} showReplay={showReplay} />
      )}
      {/* Keep unresolved choices visible alongside known traps. */}
      {!effectiveAchieved && (ready || conditional) && count > 0 && (
        <section className="grid gap-2" aria-label={m.ui_plan_choices({}, locale)}>
          <PlanChecklist model={model} planner={planner} decisions={decisions} showReplay={showReplay} jump={jump} />
          {ready &&
            activePlan.choices.every(
              (step) => step.kind === 'free' || decisions.includes(step),
            ) && (
              <p className="m-0 text-xs text-muted-foreground">
                {m.ui_plan_unlisted({}, locale)}
              </p>
            )}
        </section>
      )}

      {/* Collapsible route notes for real unmodeled conditions */}
      {!effectiveAchieved && notes.length > 0 && (
        <DisclosureCard key={target} data-plan-notes summary={m.ui_plan_notes({ count: notes.length }, locale)}>
          <ul className="mt-2 grid gap-1.5 text-xs">
            {notes.map(({ node, branch }) => (
              <li key={node}>
                {jump(node)}
                {branch !== node && <> → {jump(branch)}</>}
              </li>
            ))}
          </ul>
        </DisclosureCard>
      )}
    </>
  )
}

type PlanDetails = Pick<PlannerTabProps, 'model' | 'planner'> & { showReplay: boolean }

function HistoryQuestions({ model, planner, questions, showReplay }: PlanDetails & { questions: HistoryGate[] }) {
  const { lang, displayTitle, progress } = model
  const { target, history, onHistory } = planner
  const locale = { locale: lang }
  function historyInput(gate: HistoryGate) {
    const { key, school, accepts } = gate
    const scope = school ? 'school' : 'current'
    const options = plannerData.questions[key]
    const possible = (answer: string | null) => {
      const trial = pathPlanner.plan(target, progress, {
        ...history, [scope]: { ...history[scope], [key]: answer },
      }, showReplay)
      return trial.status !== 'unavailable' && trial.missing.every(g => g.kind === 'history')
    }
    const skip = pathPlanner.allowsSkip(gate) && possible(null)
    const required = !(options ?? [key]).some(id => !accepts.includes(id) && possible(id)) &&
      (!skip || accepts.includes(null))
    const needed = accepts.map((id) =>
      id === null
        ? (options ? m.ui_plan_history_skip : m.ui_plan_history_no)({}, locale)
        : options
          ? displayTitle(id)
          : m.ui_plan_history_yes({}, locale),
    )
    return (
      <label className="block space-y-1" key={scope + ':' + key}>
        <span className="block font-semibold [overflow-wrap:anywhere]">{displayTitle(key)}</span>
        {required && <small className="block text-emerald-800">
          {m.ui_plan_critical({}, locale)} · {needed.join(' / ')}
        </small>}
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
          {options ? (
            options.map((option) => (
              <option key={option} value={option}>
                {displayTitle(option)}
              </option>
            ))
          ) : (
            <option value={key}>{m.ui_plan_history_yes({}, locale)}</option>
          )}
          {skip && <option value="skip">
            {(options ? m.ui_plan_history_skip : m.ui_plan_history_no)({}, locale)}
          </option>}
        </NativeSelect>
      </label>
    )
  }

  return [false, true].map((school) => {
    const missing = questions.filter((gate) => Boolean(gate.school) === school)
    return (
      missing.length > 0 && (
        <section
          className="grid gap-2 rounded-xl border border-[var(--border-soft)] bg-[#f8fbfe] p-3"
          key={String(school)}
        >
          <h3 className="m-0 text-xs font-semibold text-[var(--ink-primary)]">
            {(school ? m.ui_plan_history_school : m.ui_plan_history_run)(
              {},
              locale,
            )}
          </h3>
          {missing.map(historyInput)}
        </section>
      )
    )
  })
}

function PlanChecklist({ model, planner, decisions, showReplay, jump }: PlanDetails & {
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
  return [...groups].map(([key, steps]) => {
    const [date, section] = key.split('|')
    const title = chapterTitle(section)
    return (
      <section className="min-w-0" key={key}>
        <h3 className="mb-1.5 border-b border-[var(--border-soft)] pb-1 text-xs font-semibold text-muted-foreground">
          {date && displayTitle(date) !== title ? title + ' · ' + displayTitle(date) : title}
        </h3>
        <ul className="divide-y divide-border">
          {steps.map((step) => (
            <li
              className="flex min-w-0 items-start gap-2 py-2"
              key={step.choice}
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
                  {displayTitle(step.menu)}
                </p>
                {jump(step.choice)}
              </div>
            </li>
          ))}
        </ul>
      </section>
    )
  })
}
