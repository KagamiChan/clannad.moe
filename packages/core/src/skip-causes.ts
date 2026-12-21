import type { SkipCauses } from './node-schema.ts'
import type { GraphNode } from './types.ts'

type Branch = Pick<GraphNode, 'includesSkipped' | 'skippedOnly'> & { routeBadges: { effect: string }[] }

export function skipBadgeKind(branch: Branch) {
  if (branch.includesSkipped) return 'ui_includes_skipped'
  if (branch.skippedOnly || branch.routeBadges.some((b) => b.effect === 'untrigger')) return 'ui_untrigger'
}

export type SkipPath = { parentId: string; nodeId: string; skipped?: string }
export type SkipPaths = { source: string; excluded: boolean; items: SkipPath[] }

// A fallback branch can itself mean that an earlier menu was skipped.
// Follow its declared causes so the player can recognize that path too.
export function skipPaths(source: string, data: SkipCauses, compatible: (path: SkipPath[]) => boolean): SkipPaths {
  const cause = data.causes[source]
  if (!cause.bypasses)
    return {
      source,
      excluded: true,
      items: cause.expr.items
        .map(({ parentId, ref }) => ({ parentId, nodeId: ref.nodeId }))
        .filter((row) => compatible([row])),
    }
  const items: SkipPath[] = []
  const pending: { key: string; path: SkipPath[] }[] = [{ key: source, path: [] }]
  for (const { key, path } of pending) {
    for (const row of data.causes[key].bypasses ?? []) {
      const { parentId, nodeId } = row
      if (!compatible([...path, { parentId, nodeId }])) continue
      const skipped = row.skipped && compatible([...path, row]) ? row.skipped : undefined
      if (skipped && !path.some((step) => step.skipped === skipped))
        pending.push({ key: skipped, path: [...path, row] })
      if (!items.some((item) => item.parentId === parentId && item.nodeId === nodeId && item.skipped === skipped))
        items.push({ parentId, nodeId, skipped })
    }
  }
  return { source, excluded: false, items }
}
