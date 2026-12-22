import { rankChoices } from './planner-ranking.ts'
import type { Facts, PlannerIndex } from './planner-index.ts'

export type AnalysisResult = ReturnType<typeof prepare>
export type Workspace = Map<string, AnalysisResult>

export function prepare(
  index: PlannerIndex,
  targetId: string,
  knownStart: boolean,
  after: boolean,
  goal: bigint,
  join: boolean,
) {
  const { data, ranking, nodes, reverse, writes, writtenAt, retryMask, gateMask, keysOf } = index
  // A prefix trial adds its own terminal reads. Track which of them can
  // reach each node without an intervening overwrite.
  const inherited = new Map<string, bigint>([[targetId, -1n]])
  const relevant = new Map<string, bigint>([[targetId, goal]])
  // Process children before parents so joins usually propagate only once.
  const pending: string[] = []
  function collect(id: string) {
    for (const parent of reverse.get(id) ?? []) {
      if (relevant.has(parent)) continue
      relevant.set(parent, 0n)
      collect(parent)
    }
    pending.push(id)
  }
  collect(targetId)
  pending.reverse()
  const order = new Map(pending.map((id, i) => [id, i]))
  const queued = new Set(pending)
  for (let i = 0; i < pending.length; i++) {
    const id = pending[i]
    queued.delete(id)
    const node = nodes.get(id)!
    let live = relevant.get(id)!
    if (node.menu) for (const edge of node.edges) live |= gateMask(edge.gates)
    relevant.set(id, live)
    const kill = join && id === targetId ? 0n : writes.get(id)!
    const before = gateMask(node.gates) | (live & ~kill)
    for (const parent of reverse.get(id) ?? []) {
      if (parent === targetId) continue
      const old = relevant.get(parent)!
      let next = old | before
      for (const edge of nodes.get(parent)!.edges) if (edge.to === id) next |= gateMask(edge.gates)
      relevant.set(parent, next)
      const prior = inherited.get(parent) ?? 0n
      const extra = join ? prior | ((inherited.get(id) ?? 0n) & ~kill) : prior
      if (join) inherited.set(parent, extra)
      if ((next !== old || extra !== prior) && !queued.has(parent)) {
        queued.add(parent)
        pending.push(parent)
      }
    }
  }

  const preferred = rankChoices(nodes, order, after, ranking, data.preferences?.preferred)
  // Only split alternatives in the acyclic tail. Retrying a menu can
  // supply observations that a single backward pass has not seen yet.
  const tail = new Set([targetId])
  if (join)
    for (const id of order.keys()) {
      if (nodes.get(id)!.edges.every((edge) => !relevant.has(edge.to) || tail.has(edge.to))) tail.add(id)
    }
  const projected = new Map<string, string[]>()
  const frames = new Map<string, string[]>()
  for (const [id, live] of relevant) {
    const mask = knownStart ? live & writtenAt.get(id)! : live
    if (mask & retryMask) frames.set(id, keysOf(mask & retryMask))
  }
  const caches = new Map<string, Map<string, Facts | undefined>>()
  return { relevant, preferred, projected, frames, inherited, caches, tail }
}
