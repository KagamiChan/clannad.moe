import type { ChoiceStep } from './path-planner.ts'
import type { SavePoint } from './planner-types.ts'

export type RecoveryArm = {
  choice: string
  label: string
  destinations: { id: string; section: string; label: string }[]
}
export type ActiveSavePoint = Omit<SavePoint, 'arms'> & { arms: RecoveryArm[] }
export type ActiveSavePoints = ReadonlyMap<string, ActiveSavePoint>

export function activeSavePoints(
  points: SavePoint[],
  progress: ReadonlySet<string>,
  completionKeys: (id: string) => string[],
  sectionOf: (id: string) => string,
  title: (id: string, route?: string) => string,
): ActiveSavePoints {
  const active = new Map<string, ActiveSavePoint>()
  for (const point of points) {
    const arms: RecoveryArm[] = []
    for (const { choice, targets } of point.arms) {
      const destinations: RecoveryArm['destinations'] = []
      for (const id of targets) {
        if (completionKeys(id).some(key => progress.has(key))) continue
        const section = sectionOf(id)
        const route = point.scope === 'cross-route' ? section : undefined
        if (route && destinations.some(dest => dest.section === route)) continue
        destinations.push({ id, section, label: title(id, route) })
      }
      if (destinations.length) arms.push({ choice, label: title(choice), destinations })
    }
    if (arms.length >= 2) active.set(point.menu, { ...point, arms })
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
  return activeSavePointForMenu(points, step.menu)?.arms.filter(arm => arm.choice !== step.choice) ?? []
}
