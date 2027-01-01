import type { createPathPlanner, Plan, RunHistory } from '@clannad/core/path-planner'
import type { PlannerData, PlannerTarget } from '@clannad/core/planner-types'
import { countOrbs, MAX_ORBS, plannerClearKey, setOrbCount } from '@clannad/core/progress-keys'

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

  function orbPreview(target: PlannerTarget, progress: string[], school: RunHistory['school'], active?: Plan) {
    const { required, locked } = pathPlanner.requirements(progress)
    const gates = required?.[target.id] ?? []
    const earlier = gates.flatMap((gate) => (gate.kind === 'clear' && gate.matches ? [gate.flag] : []))
    const inherited = gates.flatMap((gate) => (gate.kind === 'history' && gate.school ? [gate] : []))
    const after = pathPlanner.sectionOf(target.id) === pathPlanner.sectionOf(plannerData.roots.after)
    const unlock = after ? locked : undefined

    // A conditional example can show what to do after prerequisite unlocks,
    // clears, orb thresholds, or School Life carryover choices. Keep those
    // assumptions out of the player's progress and overlay.
    let example: Plan
    if (active && active.path.length > 0) {
      example = active
    } else {
      const neededClears = [...(after && unlock !== undefined ? policy.schoolOrder : []), ...earlier].map(
        plannerClearKey,
      )
      const pending = [...new Set(neededClears)].filter((key) => !progress.includes(key))
      let previewProgress = [...progress, ...pending]
      const minOrbs = gates.reduce(
        (max, gate) =>
          gate.kind === 'progress' && gate.requirement.kind === 'orbs' && 'minimum' in gate.requirement
            ? Math.max(max, gate.requirement.minimum)
            : max,
        0,
      )
      if (countOrbs(previewProgress) < minOrbs) {
        previewProgress = setOrbCount(previewProgress, minOrbs)
      }
      const replay = isCompleted(target, progress)
      example = pathPlanner.plan(target.id, previewProgress, { school }, replay)
      if (example.status === 'blocked' && example.missing.length > 0) {
        const extraClears: string[] = []
        let previewSchool = school
        for (const gate of example.missing) {
          if (gate.kind === 'clear' && gate.matches) {
            const key = plannerClearKey(gate.flag)
            if (!previewProgress.includes(key) && !extraClears.includes(key)) extraClears.push(key)
          } else if (gate.kind === 'history' && gate.school && gate.accepts.length > 0) {
            if (previewSchool?.[gate.key] === undefined) {
              previewSchool = { ...previewSchool, [gate.key]: gate.accepts[0] }
            }
          }
        }
        if (extraClears.length > 0 || previewSchool !== school) {
          example = pathPlanner.plan(target.id, [...previewProgress, ...extraClears], { school: previewSchool }, replay)
        }
      }
    }
    return { earlier, inherited, unlock, gates, ...pathPlanner.routeLandmarks(example) }
  }

  return { completionKeys, isCompleted, feasibleOrb, nextOrbs, recommendations, orbTargets, orbPreview }
}
