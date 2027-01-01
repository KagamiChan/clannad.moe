import type { createPathPlanner, RunHistory } from '@clannad/core/path-planner'
import type { PlannerData, PlannerTarget } from '@clannad/core/planner-types'
import { MAX_ORBS, plannerClearKey } from '@clannad/core/progress-keys'
import { getSteamAchievement } from '@clannad/core/progress-rules'

export function resolveTargetId(id: string) {
  const a = getSteamAchievement(id)
  return a?.kind === 'target' ? a.targetId : id
}

export function createRecommendations(plannerData: PlannerData, pathPlanner: ReturnType<typeof createPathPlanner>) {
  const { targets: plannerTargets, clears: plannerClears, campaignPolicy: policy } = plannerData
  const target = (id: string) => plannerTargets.find((item) => item.id === id)!
  const orbTargets = plannerTargets.filter((item) => item.kind === 'orb')
  const orderedOrbs = [...policy.schoolOrder, ...policy.afterOrbOrder].flatMap((flag) =>
    orbTargets.filter((item) => item.flag === flag),
  )

  function completionKeys(target: PlannerTarget) {
    return plannerData.completionKeys[target.id]
  }

  function isCompleted(target: PlannerTarget, progress: string[]) {
    return completionKeys(target).some((key) => progress.includes(key))
  }

  function feasibleOrb(item: PlannerTarget, progress: string[], school: RunHistory['school']) {
    return pathPlanner.feasible(item.id, progress, { school })
  }

  function nextOrbs(progress: string[], school: RunHistory['school'], exclude?: string) {
    const items: PlannerTarget[] = []
    let remaining = false
    for (const item of orderedOrbs) {
      if (isCompleted(item, progress)) continue
      remaining = true
      if (feasibleOrb(item, progress, school)) {
        items.push(item)
        if (items.length === 3) break
      }
    }
    if (!items.length) {
      if (pathPlanner.needsWish(progress)) items.push(target(policy.wish))
      else if (remaining) items.push(target(policy.refresh))
    }
    return items.filter((item) => item.id !== exclude)
  }

  function recommendations(progress: string[], school: RunHistory['school'], orbCount: number) {
    const missingFlags = policy.schoolOrder.filter((flag) => !progress.includes(plannerClearKey(flag)))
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
    if (!progress.includes(policy.completionKey)) {
      return {
        mode: 'true' as const,
        left: 0,
        items: [target(policy.trueEnd)],
      }
    }
    const explore = plannerData.preferences.explore
      .map((id) => plannerTargets.find((item) => item.id === id))
      .filter((item): item is PlannerTarget => Boolean(item && !isCompleted(item, progress)))
      .slice(0, 3)
    return { mode: 'explore' as const, left: 0, items: explore }
  }

  function sameEra(id: string, targetId: string) {
    const from = pathPlanner.sectionOf(id)
    const to = pathPlanner.sectionOf(targetId)
    return Boolean(from && to && (from === 'after-story') === (to === 'after-story'))
  }

  function rootOf(targetId: string) {
    return pathPlanner.sectionOf(resolveTargetId(targetId)) === 'after-story'
      ? plannerData.roots.after
      : plannerData.roots.school
  }

  function normalizeStart(targetId: string, start?: string) {
    if (!start) return undefined
    return start === rootOf(targetId) ? undefined : start
  }

  function canStartChapterGoal(focus: string, item: PlannerTarget, progress: string[], school?: RunHistory['school']) {
    const start = normalizeStart(item.id, focus)
    if (!start || start === item.id || !sameEra(start, item.id)) return false
    return pathPlanner.feasible(item.id, progress, { start, school }, isCompleted(item, progress))
  }

  return {
    completionKeys,
    isCompleted,
    feasibleOrb,
    nextOrbs,
    recommendations,
    orbTargets,
    sameEra,
    normalizeStart,
    canStartChapterGoal,
  }
}
