import type { ChoiceStep, createPathPlanner } from './path-planner.ts'
import type { PersistentGate, PlannerData, SavePoint } from './planner-types.ts'
import { AFTER_STORY_CLEAR_FLAGS, plannerClearKey } from './save.ts'
import { requirementMet } from './progress.ts'

export type RecoveryArm = {
  choice: string
  label: string
  destinations: { id: string; section: string; label: string; missing: string[] }[]
}
export type ActiveSavePoint = Omit<SavePoint, 'arms'> & { arms: RecoveryArm[]; missing: string[] }
export type ActiveSavePoints = ReadonlyMap<string, ActiveSavePoint>

export function activeSavePoints(
  data: PlannerData,
  planner: ReturnType<typeof createPathPlanner>,
  progress: ReadonlySet<string>,
  completionKeys: (id: string) => string[],
  title: (id: string, route?: string) => string,
  requirementLabel: (gate: PersistentGate) => string,
  unlockLabel: (done: number) => string,
): ActiveSavePoints {
  const active = new Map<string, ActiveSavePoint>()
  const current = [...progress]
  const unlock = AFTER_STORY_CLEAR_FLAGS.map(plannerClearKey).filter(key => !progress.has(key))
  // Evaluate the chapter unlock separately so it cannot hide later gates.
  const unlocked = [...current, ...unlock]
  function missingFor(id: string) {
    return (data.saveRequirements[id] ?? []).filter(gate => {
      const met = gate.kind === 'clear' ? progress.has(plannerClearKey(gate.flag)) : requirementMet(gate.requirement, current)
      return met !== gate.matches
    }).map(requirementLabel)
  }
  for (const point of data.savePoints) {
    const after = point.section === 'after-story'
    const missing = missingFor(point.menu)
    if (after && unlock.length) missing.unshift(unlockLabel(AFTER_STORY_CLEAR_FLAGS.length - unlock.length))
    const arms: RecoveryArm[] = []
    for (const { choice, targets } of point.arms) {
      const grouped = new Map<string, RecoveryArm['destinations'][number]>()
      for (const id of targets) {
        if (completionKeys(id).some(key => progress.has(key))) continue
        const section = planner.sectionOf(id)
        const route = point.scope === 'cross-route' ? section : undefined
        const key = route ?? id
        const plan = after ? planner.plan(id, unlocked, { start: choice }) : undefined
        if (plan?.status === 'unavailable') continue
        const needs = plan ? plan.missing.filter(g => g.kind !== 'history').map(requirementLabel) : missingFor(id)
        // Prefer a reachable representative before collapsing a route.
        const existing = grouped.get(key)
        if (existing && existing.missing.length <= needs.length) continue
        grouped.set(key, { id, section, label: title(id, route), missing: needs })
      }
      const destinations = [...grouped.values()]
      if (destinations.length) arms.push({ choice, label: title(choice), destinations })
    }
    if (arms.length >= 2) active.set(point.menu, { ...point, arms, missing })
  }
  return active
}

export function activeSavePointsBySection(points?: ActiveSavePoints) {
  const counts = new Map<string, number>()
  points?.forEach(({ section }) => counts.set(section, (counts.get(section) ?? 0) + 1))
  return counts
}

export function activeSavePointForMenu(points: ActiveSavePoints | undefined, menu: string) {
  return points?.get(menu)
}

export function alternativeRecoveryForStep(points: ActiveSavePoints | undefined, step: ChoiceStep) {
  if (step.kind !== 'critical') return []
  const point = activeSavePointForMenu(points, step.menu)
  if (!point || point.missing.length) return []
  return point.arms.flatMap(arm => {
    // A critical step's traps are exactly the other options on its live menu.
    if (!step.traps.includes(arm.choice)) return []
    const destinations = arm.destinations.filter(dest => !dest.missing.length)
    return destinations.length ? [{ ...arm, destinations }] : []
  })
}
