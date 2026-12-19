import type { SkipCauses } from './node-schema.ts'
import type { GraphNode } from './types.ts'

type Branch = Pick<GraphNode, 'includesSkipped' | 'skippedOnly' | 'choiceRef'> & { routeBadges: { effect: string }[] }

export function skipBadgeKind(branch: Branch) {
  if (branch.includesSkipped) return 'ui_includes_skipped'
  if (branch.skippedOnly || branch.routeBadges.some(b => b.effect === 'untrigger')) return 'ui_untrigger'
}

export type SkipPath = { parentId: string; nodeId: string; skipped?: string }
export type SkipPaths = { source: string; excluded: boolean; items: SkipPath[] }

export function skipSource(
  parent: Pick<GraphNode, 'id' | 'conditionRef'>,
  branch: Branch,
  data: SkipCauses,
) {
  if (skipBadgeKind(branch))
    return parent.conditionRef?.nodeId ?? branch.choiceRef?.nodeId ?? data.formulaSources[parent.id]
}

// A fallback branch can itself mean that an earlier menu was skipped.
// Follow its declared causes so the player can recognize that path too.
export function skipPaths(source: string, data: SkipCauses, compatible: (item: SkipPath) => boolean): SkipPaths {
  const cause = data.causes[source]
  if (!cause.bypasses) return {
    source, excluded: true,
    items: cause.expr.items.map(({ parentId, ref }) => ({ parentId, nodeId: ref.nodeId })).filter(compatible),
  }
  const items: SkipPath[] = []
  const expanded = new Set([source])
  for (const key of expanded) {
    for (const row of data.causes[key].bypasses ?? []) {
      if (!compatible({ parentId: row.parentId, nodeId: row.nodeId })) continue
      const skipped = row.skipped && compatible(row) ? row.skipped : undefined
      if (skipped) expanded.add(skipped)
      items.push({ ...row, skipped })
    }
  }
  return { source, excluded: false, items }
}
