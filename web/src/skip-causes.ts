import type { SkipCauses } from './node-schema.ts'
import type { GraphNode } from './types.ts'

type Branch = Pick<GraphNode, 'includesSkipped' | 'skippedOnly' | 'choiceRef'> & { routeBadges: { effect: string }[] }

export function hasSkip(branch: Branch) {
  return branch.includesSkipped || branch.skippedOnly || branch.routeBadges.some(b => b.effect === 'untrigger')
}

export function skipSource(
  parent: Pick<GraphNode, 'id' | 'conditionRef'>,
  branch: Branch,
  data: SkipCauses,
) {
  if (hasSkip(branch))
    return parent.conditionRef?.nodeId ?? branch.choiceRef?.nodeId ?? data.formulaSources[parent.id]
}
