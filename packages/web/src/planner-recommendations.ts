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
    const plan = pathPlanner.plan(item.id, progress, { school })
    return plan.status !== 'unavailable' && plan.missing.every((gate) => gate.kind === 'history')
  }

  function nextOrbs(progress: string[], school: RunHistory['school']) {
    const remainingOrbs = orbTargets.filter(
      (item) => item.flag !== undefined && !progress.includes(plannerClearKey(item.flag)),
    )
    const items = remainingOrbs.filter((item) => feasibleOrb(item, progress, school)).slice(0, 3)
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
      return {
        mode: 'school' as const,
        left: missingFlags.length,
        items: items.slice(0, 3),
      }
    }
    if (orbCount < MAX_ORBS) {
      const items = nextOrbs(progress, school)
      return {
        mode: 'orbs' as const,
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
