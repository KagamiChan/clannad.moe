import type { NodeIndexEntry } from '@clannad/core/types'
import { cachedLoad, loadPlannerData } from './data'
import { createRecommendations } from './planner-recommendations'
import {
  achievementKey,
  achievementTargetKey,
  getSteamAchievement,
  isAchievementUnlocked,
  orbKeys,
  type SteamAchievement,
} from './steam-achievements'
export { orbKeys } from './steam-achievements'
import { activeSavePoints } from './save-points'
import { coreValue, m, routeLabel, type Lang } from './i18n'
import { createPathPlanner, type Plan, type RunHistory } from '@clannad/core/path-planner'
import type { Gate, PersistentGate, PlannerData, PlannerTarget } from '@clannad/core/planner-types'
import {
  AFTER_STORY_CLEAR_FLAGS,
  countOrbs,
  spend,
  tapeCounter,
  MAX_ORBS,
  PLANNER_CLEAR_FLAGS,
  toggleProgressMark,
  plannerClearKey,
} from '@clannad/core/save'

const disjunctionFormatters = new Map<Lang, Intl.ListFormat>()

function formatDisjunction(lang: Lang, items: string[]) {
  if (items.length <= 1) return items[0] ?? ''
  let formatter = disjunctionFormatters.get(lang)
  if (!formatter) {
    formatter = new Intl.ListFormat(lang, { style: 'long', type: 'disjunction' })
    disjunctionFormatters.set(lang, formatter)
  }
  return formatter.format(items)
}

export const targetGroups = ['ending', 'orb', 'event', 'achievement'] as const
export type TargetGroup = (typeof targetGroups)[number]

export const AFTER_STORY_CLEAR_SET = new Set(AFTER_STORY_CLEAR_FLAGS)
export function resolveTargetId(id: string) {
  const a = getSteamAchievement(id)
  return a?.kind === 'target' ? a.targetId : id
}

export const milestones = PLANNER_CLEAR_FLAGS.filter(
  (flag) =>
    flag !== tapeCounter.flag &&
    flag !== spend.flag &&
    !AFTER_STORY_CLEAR_SET.has(flag) &&
    !orbKeys.has(plannerClearKey(flag)),
)

export function toggleProgress(old: string[], key: string) {
  return toggleProgressMark(old, key, orbKeys)
}

export function toggleAchievement(old: string[], a: SteamAchievement) {
  const manual = achievementKey(a.id)
  if (a.kind !== 'target') return toggleProgress(old, manual)
  const key = achievementTargetKey(a)
  const next = old.filter((k) => k !== manual)
  if (old.includes(manual) && !next.includes(key)) return next
  return toggleProgress(next, key)
}

export function groupOf(target: PlannerTarget): TargetGroup {
  return target.kind === 'orb' || target.kind === 'event' || target.kind === 'achievement' ? target.kind : 'ending'
}

export function requirementKey(gate: PersistentGate) {
  if (gate.kind === 'clear') return 'clear:' + gate.flag + ':' + gate.matches
  const req = gate.requirement
  const key =
    req.kind === 'event'
      ? 'event:' + req.key
      : 'minimum' in req
        ? 'min:' + req.minimum
        : 'maximum' in req
          ? 'max:' + req.maximum
          : 'exact:' + req.exact
  return key + ':' + gate.matches
}

export function routeNotes(plan: Plan) {
  const prior: Plan['conditions'] = []
  const automatic: Plan['conditions'] = []
  for (const check of plan.conditions) {
    const group = check.prior ? prior : automatic
    group.push(check)
  }
  return { prior, automatic }
}

export function createPlannerDomain(plannerData: PlannerData) {
  const pathPlanner = createPathPlanner(plannerData)
  const plannerTargets = plannerData.targets
  const plannerClears = plannerData.clears
  const schoolOrder = plannerData.preferences.schoolOrder
  const { completionKeys, isCompleted, feasibleOrb, nextOrbs, recommendations, orbTargets } = createRecommendations(
    plannerData,
    pathPlanner,
  )
  const endingTargets = plannerTargets.filter((item) => groupOf(item) === 'ending')
  const eventTargets = plannerTargets.filter((item) => item.kind === 'event')

  // Composite goals may name a route clear separately from its award.
  // Use the corresponding condition for the label, keeping the award as the link.
  function clearLabelTarget(flag: number, target: PlannerTarget) {
    const required = (gate: Gate) => gate.kind === 'clear' && gate.flag === flag && gate.matches
    if (target.routes?.every((route) => route.some(required))) {
      const section = pathPlanner.sectionOf(target.id)
      const condition = plannerData.nodes.find(
        (node) => pathPlanner.sectionOf(node.id) === section && node.edges.some((edge) => edge.gates?.some(required)),
      )
      if (condition) return condition.id
    }
    return plannerClears[flag]
  }

  function clearRequirementLabel(flag: number, lang: Lang, title: (id: string) => string, target?: PlannerTarget) {
    const fallback = plannerClears[flag]
    const resolved = target ? clearLabelTarget(flag, target) : fallback
    const ids =
      resolved === fallback && plannerData.clearTargets?.[flag]?.length ? plannerData.clearTargets[flag] : [resolved]
    return formatDisjunction(
      lang,
      ids.map((id) => title(id)),
    )
  }

  function sameEra(id: string, target: string) {
    const from = pathPlanner.sectionOf(id)
    const to = pathPlanner.sectionOf(target)
    return Boolean(from && to && (from === 'after-story') === (to === 'after-story'))
  }

  function canContinue(focus: string, target: string, history: RunHistory, plan?: Plan) {
    const achievement = getSteamAchievement(target)
    if (achievement && achievement.kind !== 'target') return false
    target = resolveTargetId(target)
    const root = pathPlanner.sectionOf(target) === 'after-story' ? plannerData.roots.after : plannerData.roots.school
    return plan?.status !== 'collected' && focus !== root && focus !== history.start && sameEra(focus, target)
  }

  function recoveryDetails(plan: Plan, id: string, progress: string[], history: RunHistory, replay: boolean) {
    const conflict = plan.status === 'unavailable' ? pathPlanner.rewind(id, progress, history, replay) : undefined
    const questions = pathPlanner.recoveryQuestions(plan, id, progress, history, replay)
    const held = countOrbs(progress)
    const needsOrbs = plan.missing.some(
      (g) =>
        g.kind === 'progress' &&
        g.requirement.kind === 'orbs' &&
        ('minimum' in g.requirement
          ? g.requirement.minimum
          : 'maximum' in g.requirement
            ? g.requirement.maximum
            : g.requirement.exact) > held,
    )
    const nextOrb = needsOrbs
      ? (orbTargets.find(
          (item) =>
            item.id !== id &&
            item.flag !== undefined &&
            !progress.includes(plannerClearKey(item.flag)) &&
            feasibleOrb(item, progress, history.school),
        ) ?? pathPlanner.wishForFuko(progress))
      : undefined
    return { conflict, questions, nextOrb }
  }

  function buildActivePlan(id: string, progress: string[], history: RunHistory, replay: boolean) {
    const achievement = getSteamAchievement(id)
    if (achievement && achievement.kind !== 'target') return
    id = resolveTargetId(id)
    const target = plannerTargets.find((item) => item.id === id)
    const achieved = achievement
      ? isAchievementUnlocked(achievement, progress)
      : target && isCompleted(target, progress)
    const normal: Plan = achieved
      ? { status: 'collected', missing: [], path: [], choices: [], conditions: [] }
      : pathPlanner.plan(id, progress, history)
    const canReplay = Boolean(achieved || normal.missing.some((g) => g.kind === 'clear' && !g.matches))
    const plan = replay && canReplay ? pathPlanner.plan(id, progress, history, true) : normal
    // The drawer can remount on a locale change. Keep its lazy recovery
    // analysis with this plan, independent of presentation and hint state.
    let details: ReturnType<typeof recoveryDetails> | undefined
    return {
      ...plan,
      canReplay,
      recovery: () => (details ??= recoveryDetails(plan, id, progress, history, replay && canReplay)),
    }
  }

  function orbPreview(target: PlannerTarget, progress: string[], school: RunHistory['school'], active?: Plan) {
    const { required, locked } = pathPlanner.requirements(progress)
    const gates = required?.[target.id] ?? []
    const earlier = gates.flatMap((gate) => (gate.kind === 'clear' && gate.matches ? [gate.flag] : []))
    const inherited = gates.flatMap((gate) => (gate.kind === 'history' && gate.school ? [gate] : []))
    const after = pathPlanner.sectionOf(target.id) === pathPlanner.sectionOf(plannerData.roots.after)
    const unlock = after ? locked : undefined

    // A conditional example can show what to do after the prerequisite
    // clear. Keep that assumption out of the player's progress and overlay.
    const pending = earlier.map(plannerClearKey).filter((key) => !progress.includes(key))
    const example =
      active && !pending.length
        ? active
        : pathPlanner.plan(target.id, [...progress, ...pending], { school }, isCompleted(target, progress))
    return { earlier, inherited, unlock, gates, ...pathPlanner.routeLandmarks(example) }
  }

  // Only pair awards whose sole continuation is an ending. Misae’s Light
  // Orb, for example, has a separate prerequisite and a further award check.
  function endingAfter(target: PlannerTarget) {
    if (target.kind !== 'orb') return
    const edges = plannerData.nodes.find((node) => node.id === target.id)?.edges
    if (edges?.length !== 1) return
    return endingTargets.find((item) => item.id === edges[0].to && (item.kind === 'good' || item.kind === 'true'))
  }

  function chapterGoals(focus: string) {
    const section = pathPlanner.sectionOf(focus)
    if (!section || section.startsWith('public/')) return []
    return [...endingTargets, ...orbTargets].filter(
      (item) => pathPlanner.sectionOf(item.id) === section && ['good', 'true', 'orb'].includes(item.kind),
    )
  }

  function savePointsForGuide(
    progress: ReadonlySet<string>,
    index: ReadonlyMap<string, NodeIndexEntry>,
    lang: Lang,
    context?:
      | { plan: Plan; full: boolean; replay: boolean; current?: RunHistory['current'] }
      | { school?: RunHistory['school'] },
  ) {
    const targets = new Map(plannerTargets.map((target) => [target.id, target]))
    const locale = { locale: lang }
    function title(id: string, route?: string) {
      return route ? routeLabel(lang, route) : index.get(id)!.text
    }
    function requirementLabel(gate: PersistentGate) {
      if (gate.kind === 'clear') {
        const target = clearRequirementLabel(gate.flag, lang, title)
        return gate.matches ? target : m.ui_plan_clear_absent({ target }, locale)
      }
      const req = gate.requirement
      if (req.kind === 'event') {
        return m.ui_plan_event_need({ event: coreValue(lang, 'event.' + req.key + '.label', req.key) }, locale)
      }
      const comparison =
        'minimum' in req
          ? (req.minimum === MAX_ORBS ? '= ' : '≥ ') + req.minimum
          : 'maximum' in req
            ? '≤ ' + req.maximum
            : '= ' + req.exact
      return m.ui_light_orbs({}, locale) + ' ' + comparison
    }
    const selected = context && 'full' in context
    return activeSavePoints(
      plannerData,
      (id) => completionKeys(targets.get(id)!).some((key) => progress.has(key)),
      title,
      requirementLabel,
      (done) => m.ui_plan_unlock_title({ done }, locale),
      selected
        ? { choices: context.plan.choices, replay: context.replay, current: context.current }
        : pathPlanner.requirements([...progress], context?.school),
      selected && context.full,
      m.ui_route_era_school({}, locale),
      lang,
    )
  }

  return {
    plannerData,
    pathPlanner,
    plannerTargets,
    plannerClears,
    clearLabelTarget,
    clearRequirementLabel,
    targetGroups,
    AFTER_STORY_CLEAR_SET,
    resolveTargetId,
    schoolOrder,
    completionKeys,
    isCompleted,
    feasibleOrb,
    nextOrbs,
    recommendations,
    orbTargets,
    milestones,
    orbKeys,
    toggleProgress,
    toggleAchievement,
    canContinue,
    buildActivePlan,
    groupOf,
    endingTargets,
    eventTargets,
    requirementKey,
    endingAfter,
    orbPreview,
    chapterGoals,
    routeNotes,
    savePointsForGuide,
  }
}

export type PlannerDomain = ReturnType<typeof createPlannerDomain>

const domainCache = new Map<string, Promise<PlannerDomain>>()

export function loadPlannerDomain(): Promise<PlannerDomain> {
  return cachedLoad(domainCache, 'planner', async () => createPlannerDomain(await loadPlannerData()))
}
