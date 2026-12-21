import { updates } from './planner-transition.ts'
import type { PlannerGraph } from './planner-types.ts'

// Propagate sets of possible history writes in parallel, including retries.
// Forward projection and backward substitution must agree on skipped menus.
export function historyMasks(graph: PlannerGraph) {
  const nodes = new Map(graph.nodes.map((n) => [n.id, n]))
  const bits = new Map<string, bigint>()
  const written = new Map<string, bigint>()
  const pending = new Set<string>()
  for (const node of graph.nodes) {
    let mask = 0n
    for (const op of updates(node)) {
      if (op.kind === 'award') continue
      if (!bits.has(op.key)) {
        const bit = 1n << BigInt(bits.size)
        bits.set(op.key, bit)
      }
      mask |= bits.get(op.key)!
    }
    written.set(node.id, mask)
    pending.add(node.id)
  }
  for (const id of pending) {
    pending.delete(id)
    for (const { to } of nodes.get(id)!.edges) {
      const next = written.get(to)! | written.get(id)!
      if (next !== written.get(to)) {
        written.set(to, next)
        pending.add(to)
      }
    }
  }
  function canHaveHistory(key: string, id: string) {
    return Boolean((written.get(id) ?? 0n) & (bits.get(key) ?? 0n))
  }
  return { bits, written, canHaveHistory }
}
