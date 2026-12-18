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

// A fallback branch can itself mean that an earlier menu was skipped.
// Follow its declared causes so the player can recognize that path too.
export function skipPaths(source: string, data: SkipCauses) {
  const cause = data.causes[source]
  if (!cause.bypasses) return {
    excluded: true,
    items: cause.expr.items.map(({ parentId, ref }) => ({ parentId, nodeId: ref.nodeId, skipped: undefined })),
  }
  const items = [...cause.bypasses]
  const expanded = new Set([source])
  for (const { skipped } of items) {
    if (!skipped || expanded.has(skipped)) continue
    expanded.add(skipped)
    items.push(...data.causes[skipped]?.bypasses ?? [])
  }
  return { excluded: false, items }
}
