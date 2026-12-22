import { buildPlannerIndex, isKeyChoice, type ChoiceStep, type Plan, type RunHistory } from './planner-index.ts'
import { createTransferChecker } from './planner-join.ts'
import { createQueryHandlers } from './planner-queries.ts'
import type { Ranking } from './planner-ranking.ts'
import { createSearch, type SearchFn } from './planner-solver.ts'
import type { PlannerGraph, SavePath } from './planner-types.ts'

export { isKeyChoice, type ChoiceStep, type Plan, type RunHistory }

export function matchesSavePrefix(path: SavePath, visits: { has(choice: string): boolean }) {
  const seen = (choice: string) => visits.has(choice)
  return path.prior.every(seen) && (!path.alternatives.length || path.alternatives.some((group) => group.every(seen)))
}

export function createPathPlanner(data: PlannerGraph, ranking: Ranking = 'normal') {
  const index = buildPlannerIndex(data, ranking)
  let search!: SearchFn
  const schoolRun = createTransferChecker(index, (...args) => search(...args))
  search = createSearch(index, schoolRun)
  const queries = createQueryHandlers(index, search, schoolRun)
  return {
    activeSite: index.activeSite,
    siteChoice: index.siteChoice,
    plan: queries.plan,
    resume: queries.resume,
    recoveryQuestions: queries.recoveryQuestions,
    playOrder: index.playOrder,
    dominates: index.dominates,
    requirements: queries.requirements,
    canHaveHistory: index.canHaveHistory,
    observationParent: index.observationParent,
    sectionOf: index.sectionOf,
    canRecordHistory: queries.canRecordHistory,
    canSkipHistory: queries.canSkipHistory,
    rewind: queries.rewind,
    wishForFuko: queries.wishForFuko,
  }
}
