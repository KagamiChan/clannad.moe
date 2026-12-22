import { achievementKey, plannerClearKey } from '@clannad/core/progress-keys'
import type { PlannerData } from '@clannad/core/planner-types'
import { generateGraph } from './graph-compiler.ts'
import { loadGuide } from './guide-loader.ts'
import { historySets } from './history-sets.ts'
import { deriveSavePoints, verifyForks } from './save-points.ts'

export function generatePlanner(guide = loadGuide()): PlannerData {
  const { graph } = generateGraph(guide)
  const compiled = { ...graph, transfers: historySets(graph).schoolTransfers() }
  const completionKeys: PlannerData['completionKeys'] = {}
  for (const target of graph.targets) {
    completionKeys[target.id] = [target.eventKey ?? target.id]
    if (target.kind === 'event') continue
    const flags = new Set<number>()
    if (target.flag !== undefined) flags.add(target.flag)
    for (const c of guide.saves.clears) {
      // A shared clear cannot identify which ending was played.
      if ('endings' in c && c.endings?.length === 1 && c.endings[0] === target.id) flags.add(c.flag)
    }
    if (flags.size) completionKeys[target.id] = [...flags].map(plannerClearKey)
  }
  for (const a of guide.achievements) {
    if (a.kind === 'target' && a.independent) completionKeys[a.targetId] = [achievementKey(a.id)]
  }
  return { ...compiled, ...deriveSavePoints(compiled), completionKeys, preferences: guide.preferences }
}

export { generateGraph, verifyForks, historySets }
