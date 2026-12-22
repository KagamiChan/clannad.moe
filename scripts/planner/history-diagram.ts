import { guard, updates, type Value } from '@clannad/core/planner-transition'
import { countOrbs, MAX_ORBS, plannerClearKey } from '@clannad/core/progress-keys'
import type { Gate, PlannerGraph, PlannerEdge } from '@clannad/core/planner-types'
import { historyMasks } from '@clannad/core/history-sets'

export function historyDiagram(graph: PlannerGraph) {
  const { bits, written } = historyMasks(graph)
  const names = new Map([...bits].map(([key, bit]) => [bit, key]))
  function unset(from: string, to: string) {
    const result: string[] = []
    for (let diff = written.get(to)! & ~written.get(from)!; diff; diff &= diff - 1n) {
      result.push(names.get(diff & -diff)!)
    }
    return result
  }

  const domains = new Map<string, Value[]>()
  for (const node of graph.nodes) {
    const choices = node.menu ? graph.questions[node.id] : undefined
    if (!choices && !node.seen) continue
    const domain = new Set<Value>([null, ...(choices ?? [])])
    if (node.seen) domain.add(node.id)
    domains.set(node.id, [...domain])
  }
  for (const flag of Object.keys(graph.clears)) domains.set(plannerClearKey(Number(flag)), [null, 'yes'])
  domains.set(
    'orbs',
    Array.from({ length: MAX_ORBS + 1 }, (_, n) => String(n)),
  )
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
    if (children.every((c) => c === children[0])) return children[0]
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
    const x = table[a - 2],
      y = table[b - 2]
    const key = rank.get(x.key)! < rank.get(y.key)! ? x.key : y.key
    const result = branch(
      key,
      domains
        .get(key)!
        .map((_, i) => combine(x.key === key ? x.children[i] : a, y.key === key ? y.children[i] : b, union)),
    )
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
  const equals = (key: string, value: Value) =>
    branch(
      key,
      domains.get(key)!.map((v) => Number(v === value)),
    )
  const nodes = new Map(graph.nodes.map((n) => [n.id, n]))

  function gate(g: Gate) {
    const { key, accepts } = guard(g)
    return branch(
      key,
      domains.get(key)!.map((v) => Number(accepts.includes(v))),
    )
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
    if (node.key === key)
      return counts
        ? branch(
            key,
            node.children.map((_, i) => node.children[counts[i]]),
          )
        : node.children[domains.get(key)!.indexOf(value)]
    const signature = id + ':' + key + ':' + value + ':' + counts
    const cached = memo.get(signature)
    if (cached !== undefined) return cached
    const result = branch(
      node.key,
      node.children.map((c) => before(c, key, value, counts)),
    )
    memo.set(signature, result)
    return result
  }

  // A bypass can only supply the unset value at a join if its predecessor
  // cannot have written that key. Eliminate those variables at the join.
  const keys = [...domains.keys()]
  const parents = new Map<string, { from: string; edge: PlannerEdge; unset: string[] }[]>()
  for (const n of graph.nodes)
    for (const edge of n.edges) {
      if (edge.unresolved) continue
      if (!parents.has(edge.to)) parents.set(edge.to, [])
      parents.get(edge.to)!.push({ from: n.id, edge, unset: unset(n.id, edge.to) })
    }
  // Cache ancestor traversal order per (end, stop) within this diagram instance.
  const orders = new Map<string, string[]>()
  function ancestorOrder(end: string, stop?: string) {
    const key = stop === undefined ? end : end + '\0' + stop
    let order = orders.get(key)
    if (!order) {
      const visited = new Set<string>()
      order = []
      function visit(id: string) {
        if (id === stop || visited.has(id)) return
        visited.add(id)
        for (const { from } of parents.get(id) ?? []) visit(from)
        order!.push(id)
      }
      visit(end)
      order.reverse()
      orders.set(key, order)
    }
    return order
  }

  const reversedUpdates = new Map(graph.nodes.map((n) => [n.id, [...updates(n)].reverse()]))
  const stats = { backward: 0, unstopped: 0 }

  // Least fixed point: a retry succeeds only if some finite continuation wins.
  function backwardCore(
    end: string,
    condition: number,
    stop?: string,
    fromRoot = false,
    maxTableSize?: number,
  ): Map<string, number> | undefined {
    stats.backward++
    if (stop === undefined) stats.unstopped++
    const wins = new Map<string, number>()
    const queue = new Set(ancestorOrder(end, stop))
    let exceeded = false
    function add(id: string, value: number) {
      if (exceeded || !value) return
      const node = nodes.get(id)!
      for (const op of reversedUpdates.get(id)!) {
        value = before(value, op.key, op.value)
        if (op.kind === 'award') {
          const fresh = before(value, 'orbs', null, op.counts)
          if (fresh !== value) value = or(and(equals(op.key, null), fresh), and(equals(op.key, 'yes'), value))
        }
      }
      const old = wins.get(id) ?? 0
      const next = or(old, and(guards(node.gates), value))
      if (maxTableSize !== undefined && table.length > maxTableSize) {
        exceeded = true
        return
      }
      if (next === old) return
      wins.set(id, next)
      if (id !== stop) queue.add(id)
    }
    add(end, condition)
    for (const id of queue) {
      if (exceeded) return
      queue.delete(id)
      const win = wins.get(id)
      if (!win) continue
      for (const { from, edge, unset } of parents.get(id) ?? []) {
        if (from === end) continue
        let value = and(guards(edge.gates), win)
        if (!value) continue
        if (fromRoot) for (const key of unset) value = before(value, key, null)
        add(from, value)
        if (exceeded) return
      }
    }
    return wins
  }
  function backward(end: string, condition: number, stop?: string, fromRoot = false) {
    return backwardCore(end, condition, stop, fromRoot)!
  }
  function collectKeys(id: number, out: Set<string>, filter?: (key: string) => boolean) {
    const visited = new Set<number>()
    function walk(nodeId: number) {
      if (nodeId < 2 || visited.has(nodeId)) return
      visited.add(nodeId)
      const { key, children } = table[nodeId - 2]
      if (!filter || filter(key)) out.add(key)
      for (const child of children) walk(child)
    }
    walk(id)
  }
  function supportedBy(id: number, allowed: ReadonlySet<string>): boolean {
    const visited = new Set<number>()
    function walk(nodeId: number): boolean {
      if (nodeId < 2 || visited.has(nodeId)) return true
      visited.add(nodeId)
      const { key, children } = table[nodeId - 2]
      return allowed.has(key) && children.every(walk)
    }
    return walk(id)
  }
  // Project reachable histories at `end` onto `queryKeys` using @key shadow
  // variables. Returns undefined if key-count or MDD-node guardrails trigger.
  function project(
    end: string,
    queryKeys: Iterable<string>,
    root: string,
    limits: { maxKeys?: number; maxNodes?: number } = {},
  ): number | undefined {
    const maxKeys = limits.maxKeys ?? 48
    const maxNodes = limits.maxNodes ?? 50_000
    const unique: string[] = []
    const seen = new Set<string>()
    for (const key of queryKeys) {
      if (key.startsWith('@') || seen.has(key) || !domains.has(key)) continue
      seen.add(key)
      unique.push(key)
      if (unique.length > maxKeys) return
    }
    const maxTableSize = table.length + maxNodes
    let condition = 1
    for (const key of unique) {
      const values = domains.get(key)!
      const shadowKey = '@' + key
      if (!domains.has(shadowKey)) domains.set(shadowKey, values)
      condition = and(
        condition,
        branch(
          key,
          values.map((value) => equals(shadowKey, value)),
        ),
      )
      if (table.length > maxTableSize) return
    }
    const wins = backwardCore(end, condition, undefined, true, maxTableSize)
    if (!wins) return
    return wins.get(root) ?? 0
  }
  // Restrict non-@ variables to concrete initial values and unshadow @k -> k.
  function restrictShadow(id: number, read: (key: string) => Value): number {
    const seen = new Map<number, number>()
    function walk(nodeId: number): number {
      if (nodeId < 2) return nodeId
      const cached = seen.get(nodeId)
      if (cached !== undefined) return cached
      const { key, children } = table[nodeId - 2]
      const result = key.startsWith('@')
        ? branch(key.slice(1), children.map(walk))
        : walk(children[domains.get(key)!.indexOf(read(key))])
      seen.set(nodeId, result)
      return result
    }
    return walk(id)
  }
  // Eliminate non-@ variables by fixing to null, keeping, or existential union.
  // When `unshadow` is true, all non-@ keys must be eliminated ('null' or 'any')
  // so unshadowed @k -> k preserves canonical MDD variable rank order.
  function quantifyShadow(id: number, classify: (key: string) => 'null' | 'keep' | 'any', unshadow: boolean): number {
    const seen = new Map<number, number>()
    function walk(nodeId: number): number {
      if (nodeId < 2) return nodeId
      const cached = seen.get(nodeId)
      if (cached !== undefined) return cached
      const { key, children } = table[nodeId - 2]
      let result: number
      if (key.startsWith('@')) {
        result = branch(unshadow ? key.slice(1) : key, children.map(walk))
      } else {
        const action = classify(key)
        if (action === 'keep') result = branch(key, children.map(walk))
        else if (action === 'null') result = walk(children[domains.get(key)!.indexOf(null)])
        else result = children.map(walk).reduce(or, 0)
      }
      seen.set(nodeId, result)
      return result
    }
    return walk(id)
  }
  function contains(set: number, read: (key: string) => Value) {
    while (set >= 2) {
      const { key, children } = table[set - 2]
      set = children[domains.get(key)!.indexOf(read(key))]
    }
    return set === 1
  }
  function matches(set: number, progress: string[], current: Record<string, Value> = {}) {
    return contains(set, (key) =>
      key === 'orbs' ? String(countOrbs(progress)) : progress.includes(key) ? 'yes' : (current[key] ?? null),
    )
  }
  return {
    table,
    domains,
    keys,
    branch,
    nodes,
    equals,
    invert,
    before,
    contains,
    matches,
    guards,
    backward,
    and,
    or,
    collectKeys,
    supportedBy,
    project,
    restrictShadow,
    quantifyShadow,
    stats,
  }
}
