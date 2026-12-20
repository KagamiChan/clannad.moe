import {
  achievementKey, achievementTargetKey, getSteamAchievement, isAchievementUnlocked,
  orbKeys, STEAM_ACHIEVEMENTS, type SteamAchievement,
} from './steam-achievements'
export { isAchievementUnlocked, unlockedAchievementCount, otherAchievementsProgress, orbKeys } from './steam-achievements'
import { activeSavePoints } from './save-points'
import { maskedBadgeLabel, maskNodeTitle } from './ending-meta'
import { m, routeLabel, type Lang } from './i18n'
import { createPathPlanner, type Plan, type RunHistory } from './path-planner'
import type { PersistentGate, PlannerData, PlannerTarget } from './planner-types'
import {
  AFTER_STORY_CLEAR_FLAGS,
  countOrbs, endingFlags, FUKO_ENDINGS, replayClear, spend, tapeCounter,
  MAX_ORBS,
  PLANNER_CLEAR_FLAGS,
  toggleProgressMark,
  plannerClearKey,
} from './save'

export const plannerData = import.meta.glob<PlannerData>('./generated/planner-data.json', {
  eager: true, import: 'default',
})['./generated/planner-data.json']

export const pathPlanner = createPathPlanner(plannerData)
export const plannerTargets = plannerData.targets
export const plannerClears = plannerData.clears

export const targetGroups = ['ending', 'orb', 'event', 'achievement'] as const
export type TargetGroup = (typeof targetGroups)[number]

export const AFTER_STORY_CLEAR_SET = new Set(AFTER_STORY_CLEAR_FLAGS)
export function resolveTargetId(id: string) {
  const a = getSteamAchievement(id)
  return a?.kind === 'target' ? a.targetId : id
}

export function completionKeys(target: PlannerTarget) {
  if (target.kind === 'achievement') {
    const achievement = STEAM_ACHIEVEMENTS.find(a => a.kind === 'target' && a.targetId === target.id)!
    return [achievementKey(achievement.id)]
  }
  // A shared route or spend flag cannot establish which outcome was played.
  if (FUKO_ENDINGS.has(target.id) || (target.kind === 'event' && !target.eventKey)) return [target.id]
  const keys = target.eventKey ? [target.eventKey] : []
  for (const flag of [target.flag, endingFlags.get(target.id)]) {
    if (flag !== undefined) keys.push(plannerClearKey(flag))
  }
  for (const [flag, id] of Object.entries(plannerClears)) {
    if (id === target.id) keys.push(plannerClearKey(Number(flag)))
  }
  return keys.length ? [...new Set(keys)] : [target.id]
}

export function isCompleted(target: PlannerTarget, progress: string[]) {
  return completionKeys(target).some(key => progress.includes(key))
}

export const schoolOrder = [13, 31, 3, 5, 4, 6, 30, 12, 9, 2, 15, 1]
export const milestones = PLANNER_CLEAR_FLAGS.filter(flag =>
  flag !== tapeCounter.flag && flag !== spend.flag && !AFTER_STORY_CLEAR_SET.has(flag) && !orbKeys.has(plannerClearKey(flag)),
)

export function toggleProgress(old: string[], key: string) {
  return toggleProgressMark(old, key, orbKeys)
}

export function toggleAchievement(old: string[], a: SteamAchievement) {
  const manual = achievementKey(a.id)
  if (a.kind !== 'target') return toggleProgress(old, manual)
  const key = achievementTargetKey(a)
  const next = old.filter(k => k !== manual)
  if (old.includes(manual) && !next.includes(key)) return next
  return toggleProgress(next, key)
}

export function canContinue(focus: string, target: string, history: RunHistory, plan?: Plan) {
  const achievement = getSteamAchievement(target)
  if (achievement && achievement.kind !== 'target') return false
  target = resolveTargetId(target)
  const root = pathPlanner.sectionOf(target) === 'after-story' ? plannerData.roots.after : plannerData.roots.school
  return plan?.status !== 'collected' && focus !== root && focus !== history.start && sameEra(focus, target)
}

function sameEra(id: string, target: string) {
  const from = pathPlanner.sectionOf(id)
  const to = pathPlanner.sectionOf(target)
  return Boolean(from && to && (from === 'after-story') === (to === 'after-story'))
}

export function buildActivePlan(
  id: string,
  progress: string[],
  history: RunHistory,
  replay: boolean,
) {
  const achievement = getSteamAchievement(id)
  if (achievement && achievement.kind !== 'target') return
  id = resolveTargetId(id)
  const target = plannerTargets.find((item) => item.id === id)
  const achieved = achievement ? isAchievementUnlocked(achievement, progress) : target && isCompleted(target, progress)
  const normal: Plan = achieved
    ? { status: 'collected', missing: [], path: [], choices: [], conditions: [] }
    : pathPlanner.plan(id, progress, history)
  const canReplay = Boolean(achieved || normal.missing.some(g => g.kind === 'clear' && !g.matches))
  const plan = replay && canReplay ? pathPlanner.plan(id, progress, history, true) : normal
  // The drawer can remount on a locale change. Keep its lazy recovery
  // analysis with this plan, independent of presentation and hint state.
  let details: ReturnType<typeof recoveryDetails> | undefined
  return { ...plan, canReplay, recovery: () => details ??= recoveryDetails(plan, id, progress, history, replay && canReplay) }
}

function recoveryDetails(plan: Plan, id: string, progress: string[], history: RunHistory, replay: boolean) {
  const conflict = plan.status === 'unavailable' ? pathPlanner.rewind(id, progress, history, replay) : undefined
  const historyOnly = plan.missing.filter(g => g.kind === 'history')
  const questions = historyOnly.length !== plan.missing.length ? [] : historyOnly.map(gate => {
    const { key, school, accepts } = gate
    const scope: 'school' | 'current' = school ? 'school' : 'current'
    const options = (plannerData.questions[key] ?? [key]).filter(answer =>
      pathPlanner.canRecordHistory(gate, answer, history.start, progress, history))
    const possible = (answer: string | null) => {
      const trial = pathPlanner.plan(id, progress, {
        ...history, [scope]: { ...history[scope], [key]: answer },
      }, replay)
      return trial.status !== 'unavailable' && trial.missing.every(g => g.kind === 'history')
    }
    const skip = pathPlanner.canSkipHistory(gate, history.start, progress, history)
    const required = !options.some(id => !accepts.includes(id) && possible(id)) &&
      (!skip || accepts.includes(null) || !possible(null))
    return { key, scope, options, skip, required,
      accepts: accepts.filter(answer => answer === null ? skip : options.includes(answer)) }
  })
  const held = countOrbs(progress)
  const needsOrbs = plan.missing.some(g => g.kind === 'progress' && g.requirement.kind === 'orbs' &&
    ('minimum' in g.requirement ? g.requirement.minimum : 'maximum' in g.requirement
      ? g.requirement.maximum : g.requirement.exact) > held)
  const nextOrb = needsOrbs ? orbTargets.find(item => item.id !== id && item.flag !== undefined &&
    !progress.includes(plannerClearKey(item.flag)) && feasibleOrb(item, progress, history.school)) ??
    pathPlanner.wishForFuko(progress) : undefined
  return { conflict, questions, nextOrb }
}

export function groupOf(target: PlannerTarget): TargetGroup {
  return target.kind === 'orb' || target.kind === 'event' || target.kind === 'achievement' ? target.kind : 'ending'
}

export const endingTargets = plannerTargets.filter(item => groupOf(item) === 'ending')
export const orbTargets = plannerTargets.filter(item => item.kind === 'orb')
export const eventTargets = plannerTargets.filter(item => item.kind === 'event')

export function slotEntry(section: string) {
  return plannerData.nodes.find(node => node.date && pathPlanner.sectionOf(node.id) === section)
}

export function requirementKey(gate: PersistentGate) {
  if (gate.kind === 'clear') return 'clear:' + gate.flag + ':' + gate.matches
  const req = gate.requirement
  const key = req.kind === 'event' ? 'event:' + req.key
    : 'minimum' in req ? 'min:' + req.minimum
    : 'maximum' in req ? 'max:' + req.maximum
    : 'exact:' + req.exact
  return key + ':' + gate.matches
}

export function feasibleOrb(item: PlannerTarget, progress: string[], school: RunHistory['school']) {
  const plan = pathPlanner.plan(item.id, progress, { school })
  return plan.status !== 'unavailable' && plan.missing.every(gate => gate.kind === 'history')
}

export function nextOrbs(progress: string[], school: RunHistory['school']) {
  const remainingOrbs = orbTargets.filter(
    (item) => item.flag !== undefined && !progress.includes(plannerClearKey(item.flag)),
  )
  const items = remainingOrbs.filter(item => feasibleOrb(item, progress, school)).slice(0, 3)
  const wish = pathPlanner.wishForFuko(progress)
  if (!items.length && wish) items.push(wish)
  return items
}

export function recommendations(progress: string[], school: RunHistory['school'], orbCount: number) {
  const missingFlags = schoolOrder.filter(flag => !progress.includes(plannerClearKey(flag)))
  if (missingFlags.length) {
    const items = missingFlags
      .map((flag) => plannerTargets.find((t) => t.id === plannerData.clears[flag]))
      .filter((item): item is PlannerTarget => Boolean(item))
    return {
      mode: 'school' as const,
      left: missingFlags.length,
      items: items.slice(0, 3),
    }
  }
  if (orbCount < 13) {
    const items = nextOrbs(progress, school)
    return {
      mode: 'orbs' as const,
      left: 13 - orbCount,
      items,
    }
  }
  if (!progress.includes(plannerClearKey(replayClear))) {
    const trueEnd = plannerTargets.find((item) => item.id === plannerClears[replayClear])
    return {
      mode: 'true' as const,
      left: 0,
      items: trueEnd ? [trueEnd] : [],
    }
  }
  const explore = ['after_story_1860', 'fuuko_0850', 'tomoyo_0520', 'sunohara_0570']
    .map((id) => plannerTargets.find((item) => item.id === id))
    .filter((item): item is PlannerTarget => Boolean(item && !isCompleted(item, progress)))
    .slice(0, 3)
  return { mode: 'explore' as const, left: 0, items: explore }
}

// Only pair awards whose sole continuation is an ending. Misae’s Light
// Orb, for example, has a separate prerequisite and a further award check.
export function endingAfter(target: PlannerTarget) {
  if (target.kind !== 'orb') return
  const edges = plannerData.nodes.find(node => node.id === target.id)?.edges
  if (edges?.length !== 1) return
  return endingTargets.find(item => item.id === edges[0].to && (item.kind === 'good' || item.kind === 'true'))
}

export function chapterGoals(focus: string) {
  const section = pathPlanner.sectionOf(focus)
  if (!section || section.startsWith('public/') || section === 'after-story') return []
  return [...endingTargets, ...orbTargets].filter(item =>
    pathPlanner.sectionOf(item.id) === section && ['good', 'true', 'orb'].includes(item.kind))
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

export function savePointsForGuide(
  progress: ReadonlySet<string>,
  index: ReadonlyMap<string, { text: string }>,
  lang: Lang,
  shield: boolean,
  context?: { plan?: Plan; full: boolean } | { school?: RunHistory['school'] },
) {
  const targets = new Map(plannerTargets.map(target => [target.id, target]))
  const locale = { locale: lang }
  function title(id: string, route?: string) {
    const label = route
      ? maskedBadgeLabel(route, shield, m.ui_spoiler_hidden_character({}, locale), pathPlanner.sectionOf(id)) ?? routeLabel(lang, route)
      : index.get(id)!.text
    return maskNodeTitle(id, label, lang, shield)
  }
  function requirementLabel(gate: PersistentGate) {
    if (gate.kind === 'clear') {
      const target = title(plannerClears[gate.flag])
      return gate.matches ? target : m.ui_plan_clear_absent({ target }, locale)
    }
    const req = gate.requirement
    if (req.kind === 'event') return m.ui_plan_event_need({ event: req.key }, locale)
    const comparison = 'minimum' in req ? (req.minimum === MAX_ORBS ? '= ' : '≥ ') + req.minimum
      : 'maximum' in req ? '≤ ' + req.maximum : '= ' + req.exact
    return m.ui_light_orbs({}, locale) + ' ' + comparison
  }
  const { savePoints, saveDates, saveChoices } = plannerData
  const selected = context && 'full' in context
  return activeSavePoints({ savePoints, saveDates, saveChoices },
    id => completionKeys(targets.get(id)!).some(key => progress.has(key)), title, requirementLabel,
    done => m.ui_plan_unlock_title({ done }, locale),
    selected ? context.plan ?? { choices: [] } : pathPlanner.requirements([...progress], context?.school),
    selected && context.full, m.ui_route_era_school({}, locale))
}
