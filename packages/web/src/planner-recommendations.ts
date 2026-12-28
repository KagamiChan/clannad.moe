import type { createPathPlanner, RunHistory } from '@clannad/core/path-planner'
import type { PlannerData, PlannerTarget } from '@clannad/core/planner-types'
import { MAX_ORBS, plannerClearKey } from '@clannad/core/progress-keys'

export function createRecommendations(plannerData: PlannerData, pathPlanner: ReturnType<typeof createPathPlanner>) {
  const {
    targets: plannerTargets,
    clears: plannerClears,
    replayClear,
    preferences: { schoolOrder },
  } = plannerData
  const orbTargets = plannerTargets.filter((item) => item.kind === 'orb')

  function completionKeys(target: PlannerTarget) {
    return plannerData.completionKeys[target.id]
  }

  function isCompleted(target: PlannerTarget, progress: string[]) {
    return completionKeys(target).some((key) => progress.includes(key))
  }

  function feasibleOrb(item: PlannerTarget, progress: string[], school: RunHistory['school']) {
    return pathPlanner.feasible(item.id, progress, { school })
  }

  function nextOrbs(progress: string[], school: RunHistory['school']) {
    const items: PlannerTarget[] = []
    for (const item of orbTargets) {
      if (item.flag === undefined || progress.includes(plannerClearKey(item.flag))) continue
      if (feasibleOrb(item, progress, school)) {
        items.push(item)
        if (items.length === 3) break
      }
    }
    const wish = pathPlanner.wishForFuko(progress)
    if (!items.length && wish) items.push(wish)
    return items
  }

  function recommendations(progress: string[], school: RunHistory['school'], orbCount: number) {
    const missingFlags = schoolOrder.filter((flag) => !progress.includes(plannerClearKey(flag)))
    if (missingFlags.length) {
      const items = missingFlags
        .map((flag) => plannerTargets.find((t) => t.id === plannerClears[flag]))
        .filter((item): item is PlannerTarget => Boolean(item))
      const first = items[0]
      const required = first?.kind === 'good' ? pathPlanner.requirements(progress).required : undefined
      const laterOrb =
        required &&
        orbTargets.find(
          (orb) =>
            !isCompleted(orb, progress) &&
            required[orb.id]?.some(
              (gate) => gate.kind === 'clear' && gate.matches && plannerClears[gate.flag] === first.id,
            ),
        )
      return {
        mode: 'school' as const,
        laterOrb,
        left: missingFlags.length,
        items: items.slice(0, 3),
      }
    }
    if (orbCount < MAX_ORBS) {
      const items = nextOrbs(progress, school)
      return {
        mode: 'orbs' as const,
        reconcile: !items.length && orbTargets.every((item) => isCompleted(item, progress)),
        left: MAX_ORBS - orbCount,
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
    const explore = plannerData.preferences.explore
      .map((id) => plannerTargets.find((item) => item.id === id))
      .filter((item): item is PlannerTarget => Boolean(item && !isCompleted(item, progress)))
      .slice(0, 3)
    return { mode: 'explore' as const, left: 0, items: explore }
  }

  return { completionKeys, isCompleted, feasibleOrb, nextOrbs, recommendations, orbTargets }
}
