import type { ChoiceStep, Plan, RunHistory, createPathPlanner } from './path-planner.ts'
import type { PersistentGate, PlannerGraph, PlannerData, SavePoint } from './planner-types.ts'
import { AFTER_STORY_CLEAR_FLAGS, countOrbs, MAX_ORBS, plannerClearKey, setOrbCount } from './save.ts'
import { guard, updates } from './planner-transition.ts'

export type SaveReason = { alternatives: [question: string, choice: string][][]; label: string; outcome: boolean }

export type RecoveryArm = {
  choice: string
  label: string
  destinations: { id: string; section: string; label: string; missing: string[]; prior: SaveReason[]; followUp: boolean }[]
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
      const { key, accepts } = guard(gate)
      return !accepts.includes(key === 'orbs' ? String(countOrbs(current)) : progress.has(key) ? 'yes' : null)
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
        for (const op of updates(node)) if (op.kind !== 'award') recorded[op.key] = op.value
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
      const grouped = new Map<string, RecoveryArm['destinations'][number]>()
      for (const id of [...targets].sort()) {
        if (!point.replay && completionKeys(id).some(key => progress.has(key))) continue
        const section = planner.sectionOf(id)
        const route = point.scope === 'cross-route' && !events.has(id) ? section : undefined
        const key = route ?? id
        const path = paths[id]
        const existing = grouped.get(key)
        if (existing && !existing.missing.length) continue
        const compatible = (c: string) => answer(c) === undefined || answer(c) === c
        if (!path.implied.every(compatible) || !path.prior.every(compatible)) continue
        const alternatives = path.alternatives.filter(group => group.every(compatible))
          .map(group => group.filter(c => answer(c) === undefined))
        if (path.alternatives.length && !alternatives.length) continue
        // The generated path already witnesses an unrecorded school run.
        // Supply its fixed clear gates when testing a partial history.
        const required = data.saveRequirements[id] ?? []
        const resume = after || hasHistory || at >= 0
          ? planner.saveArm(id, after ? state : [...current, ...required.flatMap(g =>
            g.kind === 'clear' && g.matches ? [plannerClearKey(g.flag)] : [])], choice, recorded, at >= 0 ? history : { school }, path.prefix)
          : undefined
        if (resume?.status === 'unavailable' || resume?.status === 'collected') continue
        const needs = after ? resume!.missing.filter(g => g.kind !== 'history').map(requirementLabel) : missingFor(id)
        if (existing && existing.missing.length <= needs.length) continue
        const dated = (option: string) => [data.saveDates[option], option].filter(Boolean).map(id => title(id)).join(' ')
        const ordered = path.prior.filter(c => answer(c) === undefined)
        for (const gate of resume?.missing ?? []) {
          if (gate.kind !== 'history' || !gate.school || gate.accepts.includes(null)) continue
          const option = gate.accepts[0]
          if (option && nodes.get(option)?.pick) ordered.push(option)
        }
        // Keep conjunctions together. For large covers show one compatible
        // example, as expanding every combination would obscure the decision.
        const reasons = [...new Set(ordered)].map(id => [[id]])
        if (alternatives.length && !alternatives.some(group => !group.length)) {
          const canonical = (group: string[]) => [...new Set(group)].sort().join(',')
          const unique = new Map(alternatives.map(group => [canonical(group), [...new Set(group)]]))
          const groups = [...unique.values()].sort((a, b) => a.length - b.length || canonical(a).localeCompare(canonical(b)))
          const example = point.scope === 'cross-route' && !groups.flat().every(c => path.outcome.includes(c))
          reasons.push(example ? [groups[0]] : groups)
        }
        // Present the selected conjunction at its first choice in play order.
        if (point.scope === 'cross-route') reasons.sort((a, b) =>
          data.nodes.indexOf(nodes.get(a[0][0])!) - data.nodes.indexOf(nodes.get(b[0][0])!))
        const prior = reasons.map(groups => ({
          alternatives: groups.map(group => group.map(c => nodes.get(c)!.pick!)),
          outcome: groups.every(group => group.every(c => path.outcome.includes(c))),
          label: groups.map(group => group.map(dated).join(' + ')).join(' / '),
        }))
        grouped.set(key, {
          id, section, label: title(id, route), missing: needs, followUp: path.followUp,
          prior,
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
