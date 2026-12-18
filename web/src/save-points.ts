import type { ChoiceStep, Plan, RunHistory, createPathPlanner } from './path-planner.ts'
import type { PersistentGate, PlannerGraph, PlannerData, SavePoint } from './planner-types.ts'
import { AFTER_STORY_CLEAR_FLAGS, MAX_ORBS, plannerClearKey, setOrbCount } from './save.ts'
import { requirementMet } from './progress.ts'

export type RecoveryArm = {
  choice: string
  label: string
  destinations: { id: string; section: string; label: string; missing: string[]; prior: string[]; outcome: string[]; followUp: boolean }[]
}
export type ActiveSavePoint = Omit<SavePoint, 'arms'> & { arms: RecoveryArm[]; missing: string[] }
export type ActiveSavePoints = ReadonlyMap<string, ActiveSavePoint>

export function replayProgress(data: PlannerGraph, gates: PersistentGate[], progress: string[]) {
  return setOrbCount([...progress,
    ...gates.flatMap(g => g.kind === 'clear' && g.matches ? [plannerClearKey(g.flag)] : []),
    ...data.targets.flatMap(t => t.kind === 'orb' && t.flag !== undefined ? [plannerClearKey(t.flag)] : []),
  ], MAX_ORBS)
}

export function activeSavePoints(
  data: PlannerData,
  planner: ReturnType<typeof createPathPlanner>,
  progress: ReadonlySet<string>,
  completionKeys: (id: string) => string[],
  title: (id: string, route?: string) => string,
  requirementLabel: (gate: PersistentGate) => string,
  unlockLabel: (done: number) => string,
  history: RunHistory = {},
  plan?: Plan,
): ActiveSavePoints {
  const nodes = new Map(data.nodes.map(n => [n.id, n]))
  const events = new Set(data.targets.filter(t => t.kind === 'event').map(t => t.id))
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
    const state = point.replay ? replayProgress(data, data.saveRequirements[point.menu], unlocked) : unlocked
    const recorded = Object.fromEntries(Object.entries(history.current ?? {})
      .filter(([key]) => planner.canHaveHistory(key, point.menu)))
    const at = plan?.path.indexOf(point.menu) ?? -1
    if (plan && at >= 0) {
      for (const id of plan.path.slice(0, at)) {
        const node = nodes.get(id)!
        if (node.pick) recorded[node.pick[0]] = node.pick[1]
        if (node.seen) recorded[id] = id
      }
      // Only infer skips on the portion actually simulated by the plan.
      for (const key of Object.keys(data.questions)) {
        if (recorded[key] === undefined && planner.canHaveHistory(key, point.menu) &&
            !planner.canHaveHistory(key, plan.path[0])) recorded[key] = null
      }
    }
    const hasHistory = Object.keys(recorded).length > 0
    const school = history.school
    const answer = (option: string) => recorded[nodes.get(option)!.pick![0]]
    const arms: RecoveryArm[] = []
    for (const { choice, targets, paths } of point.arms) {
      const edges = nodes.get(point.menu)!.edges.filter(edge => edge.to === choice && edge.gates?.every(g => {
        if (g.kind !== 'history') return true
        const answer = (g.school ? school : recorded)?.[g.key]
        return answer === undefined || g.accepts.includes(answer)
      }) !== false)
      if (!edges.length) continue
      const visibility = edges.map(edge => (edge.gates ?? []).flatMap(g =>
        g.kind === 'history' && !g.accepts.includes(null) && recorded[g.key] === undefined && g.accepts[0] ? [g.accepts[0]] : []))
      const grouped = new Map<string, RecoveryArm['destinations'][number]>()
      for (const id of targets) {
        if (!point.replay && completionKeys(id).some(key => progress.has(key))) continue
        const section = planner.sectionOf(id)
        const route = point.scope === 'cross-route' && !events.has(id) ? section : undefined
        const key = route ?? id
        const path = paths[id]
        const existing = grouped.get(key)
        if (existing && !existing.missing.length) continue
        if (path.critical.some(option => answer(option) !== undefined && answer(option) !== option)) continue
        const alternatives = path.alternatives.filter(group => !group.some(c => answer(c) === c))
          .map(group => group.filter(c => answer(c) === undefined))
        if (alternatives.some(group => !group.length)) continue
        // The generated path already witnesses an unrecorded school run.
        // Supply its fixed clear gates when testing a partial history.
        const required = data.saveRequirements[id] ?? []
        const resume = after || hasHistory
          ? planner.plan(id, after ? state : [...current, ...required.flatMap(g =>
            g.kind === 'clear' && g.matches ? [plannerClearKey(g.flag)] : [])], { start: choice, current: recorded, school })
          : undefined
        if (resume?.status === 'unavailable' || resume?.status === 'collected') continue
        const needs = after ? resume!.missing.filter(g => g.kind !== 'history').map(requirementLabel) : missingFor(id)
        const prior = new Set<string>()
        const visible = visibility.find(options => !options.length) ??
          visibility.find(options => options.every(option => path.prior.includes(option))) ?? visibility[0]
        for (const option of visible) prior.add(option)
        for (const option of path.prior) {
          if (answer(option) !== undefined || visibility.some(options => options.includes(option))) continue
          // A different recorded answer may already satisfy a parallel guard.
          if (resume && !path.critical.includes(option) &&
              !resume.missing.some(g => g.kind === 'history' && g.accepts.includes(option))) continue
          prior.add(option)
        }
        for (const gate of resume?.missing ?? []) {
          if (gate.kind !== 'history' || gate.accepts.includes(null)) continue
          const option = gate.accepts[0]
          if (option && nodes.get(option)?.pick && (gate.school || path.prior.some(c => answer(c) !== undefined && answer(c) !== c))) {
            prior.add(option)
          }
        }
        if (existing && existing.missing.length <= needs.length) continue
        const dated = (option: string) => [data.saveDates[option], option].filter(Boolean).map(id => title(id)).join(' ')
        for (const group of path.alternatives) for (const c of group) prior.delete(c)
        const groups = alternatives.map(group => group.map(dated).join(' / '))
        const ordered = [...new Set([...path.prior.filter(id => prior.has(id)), ...prior])]
        grouped.set(key, {
          id, section, label: title(id, route), missing: needs, followUp: path.followUp,
          prior: [...new Set([...ordered.map(dated), ...groups])],
          outcome: [...ordered.filter(id => path.outcome.includes(id)).map(dated),
            ...point.section.startsWith('public/') ? groups : []],
        })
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
