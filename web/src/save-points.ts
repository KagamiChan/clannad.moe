import type { ChoiceStep, Plan, createPathPlanner } from './path-planner.ts'
import type { PersistentGate, PlannerData, SavePoint } from './planner-types.ts'

export type SaveReason = { alternatives: [question: string, choice: string][][]; label: string; outcome: boolean }

export type RecoveryArm = {
  choice: string
  label: string
  destinations: { id: string; section: string; label: string; missing: string[]; prior: SaveReason[]; followUp: boolean }[]
}
export type ActiveSavePoint = Omit<SavePoint, 'arms'> & { arms: RecoveryArm[]; missing: string[] } & (
  | { kind: 'reference' }
  | { kind: 'reminder'; step: ChoiceStep }
  | { kind: 'return'; step: ChoiceStep }
)
export type ActiveSavePoints = ReadonlyMap<string, ActiveSavePoint> & { returns: ActiveSavePoint[] }
type Requirements = ReturnType<ReturnType<typeof createPathPlanner>['requirements']>

export function activeSavePoints(
  { savePoints, saveChoices, saveDates }: Pick<PlannerData, 'savePoints' | 'saveChoices' | 'saveDates'>,
  completed: (id: string) => boolean,
  title: (id: string, route?: string) => string,
  requirementLabel: (gate: PersistentGate) => string,
  unlockLabel: (done: number) => string,
  source: Requirements | Pick<Plan, 'choices'>,
  full = true,
): ActiveSavePoints {
  const requirements = 'choices' in source ? undefined : source
  const returns: ActiveSavePoint[] = []
  const active = Object.assign(new Map<string, ActiveSavePoint>(), { returns })
  const dated = (option: string) => [saveDates[option], option].filter(Boolean).map(id => title(id)).join(' ')
  const persistent = (id: string) => requirements?.missing.get(id)?.map(requirementLabel) ?? []

  function project(point: SavePoint, step?: ChoiceStep, fork?: ChoiceStep['fork']) {
    const missing = step ? [] : persistent(point.menu)
    if (!step && point.section === 'after-story' && requirements?.locked !== undefined) {
      missing.unshift(unlockLabel(requirements.locked))
    }
    const arms: RecoveryArm[] = []
    for (const { choice, targets, paths } of point.arms) {
      const selected = choice === step?.choice
      const ids = !fork ? targets : selected ? [fork.target] :
        fork.alternatives.find(arm => arm.choice === choice)?.targets ?? []
      const grouped = new Map<string, RecoveryArm['destinations'][number]>()
      for (const id of ids) {
        if (!point.replay && completed(id)) continue
        if (!step && requirements?.excluded.has(id)) continue
        const path = paths[id]
        const { section, event, prior, alternatives, outcome, followUp } = path
        const route = point.scope === 'cross-route' && !event ? section : undefined
        const key = route ?? id
        const needs = step ? [] : persistent(id)
        const existing = grouped.get(key)
        if (existing && existing.missing.length <= needs.length) continue
        const reasons = (selected ? [...path.implied, ...prior] : prior).map(c => [[c]])
        if (alternatives.length) {
          const example = point.scope === 'cross-route' && !alternatives.flat().every(c => outcome.includes(c))
          const canonical = (group: string[]) => [...group].sort().join(',')
          const groups = [...alternatives].sort((a, b) => a.length - b.length || canonical(a).localeCompare(canonical(b)))
          reasons.push(example ? [groups[0]] : groups)
        }
        if (point.scope === 'cross-route' || selected) reasons.sort((a, b) =>
          saveChoices[a[0][0]].order - saveChoices[b[0][0]].order)
        const earlier: SaveReason[] = reasons.map(groups => ({
          alternatives: groups.map(group => group.map(c => saveChoices[c].pick)),
          outcome: groups.every(group => group.every(c => outcome.includes(c))),
          label: groups.map(group => group.map(dated).join(' + ')).join(' / '),
        }))
        if (!step) for (const { question, choices } of requirements?.earlier.get(id) ?? []) {
          earlier.push({ alternatives: choices.map(c => [[question, c]]), outcome: false, label: choices.map(dated).join(' / ') })
        }
        grouped.set(key, { id, section, label: title(id, route), missing: needs, followUp, prior: earlier })
      }
      if (grouped.size) arms.push({ choice, label: title(choice), destinations: [...grouped.values()] })
    }
    if (step) {
      const current = arms.find(arm => arm.choice === step.choice)
      if (!current) return
      if (full) returns.unshift({ ...point, arms: [current], missing, kind: 'return', step })
      if (arms.length >= 2) active.set(point.menu, { ...point, arms, missing, kind: 'reminder', step })
    } else if (arms.length >= 2) active.set(point.menu, { ...point, arms, missing, kind: 'reference' })
  }
  if ('choices' in source) {
    for (const step of source.choices) {
      const fork = step.fork
      if (!fork) continue
      const point = savePoints.find(p => p.menu === step.menu)
      if (point) project(point, step, fork)
    }
  } else for (const point of savePoints) project(point)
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
  const point = points?.get(step.menu)
  return point?.kind === 'reminder' && point.step === step ? point.arms.filter(a => a.choice !== step.choice) : []
}
