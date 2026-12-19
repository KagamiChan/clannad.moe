import { guard, updates, type Value } from './planner-transition.ts'
import { countOrbs, MAX_ORBS, plannerClearKey } from './save.ts'
import type { Gate, PlannerGraph, PlannerEdge } from './planner-types.ts'

// Propagate sets of possible history writes in parallel, including retries.
// Forward projection and backward substitution must agree on skipped menus.
export function historyWrites(graph: PlannerGraph) {
  const nodes = new Map(graph.nodes.map(n => [n.id, n]))
  const writers = new Map<string, string[]>()
  const bits = new Map<string, bigint>()
  const names = new Map<bigint, string>()
  const written = new Map<string, bigint>()
  const pending = new Set<string>()
  for (const node of graph.nodes) {
    let mask = 0n
    for (const op of updates(node)) {
      if (op.kind === 'award') continue
      if (!writers.has(op.key)) {
        const bit = 1n << BigInt(bits.size)
        bits.set(op.key, bit)
        names.set(bit, op.key)
        writers.set(op.key, [])
      }
      writers.get(op.key)!.push(node.id)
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
  function unset(from: string, to: string) {
    const result: string[] = []
    for (let diff = written.get(to)! & ~written.get(from)!; diff; diff &= diff - 1n) {
      result.push(names.get(diff & -diff)!)
    }
    return result
  }
  return { writers, canHaveHistory, unset }
}

// An unknown answer at a resume cannot satisfy even a guard accepting
// a confirmed skip (null). Keep that distinction through diagram reduction.
export const unknownAnswer = '?'
export function historyDiagram(graph: PlannerGraph, forSaves = false, writes = historyWrites(graph)) {
  const domains = new Map<string, Value[]>()
  for (const node of graph.nodes) {
    if (node.menu && graph.questions[node.id]) domains.set(node.id, [null, ...graph.questions[node.id]])
    if (node.seen) domains.set(node.id, [null, node.id])
  }
  if (forSaves) for (const values of domains.values()) values.push(unknownAnswer)
  for (const flag of Object.keys(graph.clears)) domains.set(plannerClearKey(Number(flag)), [null, 'yes'])
  domains.set('orbs', Array.from({ length: MAX_ORBS + 1 }, (_, n) => String(n)))
  function register(g: Gate) {
    if (g.kind === 'progress' && g.requirement.kind === 'event') domains.set(g.requirement.key, [null, 'yes'])
  }
  for (const node of graph.nodes) {
    node.gates?.forEach(register)
    for (const edge of node.edges) edge.gates?.forEach(register)
  }
  for (const target of graph.targets) target.routes?.flat().forEach(register)
  const rank = new Map<string, number>()
  for (const key of [...domains.keys()].reverse()) {
    rank.set(key, rank.size)
    rank.set('@' + key, rank.size)
  }
  const table: { key: string; children: number[] }[] = []
  const ids = new Map<string, number>()
  const memo = new Map<string, number>()
  // Terminals 0 and 1 mean no histories and all histories respectively.
  function branch(key: string, children: number[]) {
    if (children.every(c => c === children[0])) return children[0]
    const signature = key + ':' + children.join(',')
    let id = ids.get(signature)
    if (id === undefined) {
      id = table.push({ key, children }) + 1
      ids.set(signature, id)
    }
    return id
  }
  function combine(a: number, b: number, union: boolean): number {
    if (a === b) return a
    if (a > b) return combine(b, a, union)
    if (a === 0) return union ? b : 0
    if (a === 1) return union ? 1 : b
    const signature = a + (union ? '+' : '*') + b
    const cached = memo.get(signature)
    if (cached !== undefined) return cached
    const x = table[a - 2], y = table[b - 2]
    const key = rank.get(x.key)! < rank.get(y.key)! ? x.key : y.key
    const result = branch(key, domains.get(key)!.map((_, i) =>
      combine(x.key === key ? x.children[i] : a, y.key === key ? y.children[i] : b, union)))
    memo.set(signature, result)
    return result
  }
  const and = (a: number, b: number) => combine(a, b, false)
  const or = (a: number, b: number) => combine(a, b, true)
  function invert(id: number): number {
    if (id < 2) return 1 - id
    const cached = memo.get('!' + id)
    if (cached !== undefined) return cached
    const { key, children } = table[id - 2]
    const result = branch(key, children.map(invert))
    memo.set('!' + id, result)
    return result
  }
  const equals = (key: string, value: Value) => branch(key, domains.get(key)!.map(v => Number(v === value)))
  const nodes = new Map(graph.nodes.map(n => [n.id, n]))

  function gate(g: Gate) {
    const { key, accepts } = guard(g)
    return branch(key, domains.get(key)!.map(v => Number(accepts.includes(v))))
  }
  const compiled = new Map<Gate[], number>()
  function guards(gates?: Gate[]) {
    if (!gates) return 1
    if (!compiled.has(gates)) compiled.set(gates, gates.map(gate).reduce(and, 1))
    return compiled.get(gates)!
  }
  // Substitute the value written by a node into its continuation.
  function before(id: number, key: string, value: Value, counts?: number[]): number {
    if (id < 2) return id
    const node = table[id - 2]
    if (rank.get(node.key)! > rank.get(key)!) return id
    if (node.key === key) return counts
      ? branch(key, node.children.map((_, i) => node.children[counts[i]]))
      : node.children[domains.get(key)!.indexOf(value)]
    const signature = id + ':' + key + ':' + value + ':' + counts
    const cached = memo.get(signature)
    if (cached !== undefined) return cached
    const result = branch(node.key, node.children.map(c => before(c, key, value, counts)))
    memo.set(signature, result)
    return result
  }

  function load(entries: typeof table) {
    for (const { key, children } of entries) branch(key, children)
  }
  // A bypass can only supply the unset value at a join if its predecessor
  // cannot have written that key. Eliminate those variables at the join.
  const keys = [...domains.keys()]
  const { unset } = writes
  const parents = new Map<string, { from: string; edge: PlannerEdge; unset: string[] }[]>()
  for (const n of graph.nodes) for (const edge of n.edges) {
    if (edge.unresolved) continue
    if (!parents.has(edge.to)) parents.set(edge.to, [])
    parents.get(edge.to)!.push({ from: n.id, edge, unset: unset(n.id, edge.to) })
  }
  // Least fixed point: a retry succeeds only if some finite continuation wins.
  function backward(end: string, condition: number, stop?: string, fromRoot = false, beforeEntry = false) {
    const wins = new Map<string, number>()
    const visited = new Set<string>()
    const order: string[] = []
    function visit(id: string) {
      if (id === stop || visited.has(id)) return
      visited.add(id)
      for (const { from } of parents.get(id) ?? []) visit(from)
      order.push(id)
    }
    visit(end)
    const queue = new Set(order.reverse())
    function add(id: string, value: number) {
      const node = nodes.get(id)!
      for (const op of [...updates(node)].reverse()) {
        value = before(value, op.key, op.value)
        if (op.kind === 'award') {
          const fresh = before(value, 'orbs', null, op.counts)
          if (fresh !== value) value = or(and(equals(op.key, null), fresh), and(equals(op.key, 'yes'), value))
        }
      }
      const old = wins.get(id) ?? 0
      const next = or(old, and(guards(node.gates), value))
      if (next === old) return
      wins.set(id, next)
      if (id !== stop) queue.add(id)
    }
    if (beforeEntry) wins.set(end, condition)
    else add(end, condition)
    for (const id of queue) {
      queue.delete(id)
      if (!wins.has(id)) continue
      for (const { from, edge, unset } of parents.get(id) ?? []) {
        if (from === end) continue
        let value = and(guards(edge.gates), wins.get(id)!)
        if (fromRoot) for (const key of unset) value = before(value, key, null)
        add(from, value)
      }
    }
    return wins
  }
  function contains(set: number, read: (key: string) => Value) {
    while (set >= 2) {
      const { key, children } = table[set - 2]
      set = children[domains.get(key)!.indexOf(read(key))]
    }
    return set === 1
  }
  function matches(set: number, progress: string[], current: Record<string, Value> = {}) {
    return contains(set, key => key === 'orbs' ? String(countOrbs(progress)) : progress.includes(key) ? 'yes' : current[key] ?? null)
  }
  return { load, table, domains, keys, branch, nodes, equals, invert, before, contains, matches, guards, backward, and, or }
}
