import { guard, updates, type Value } from '@clannad/core/planner-transition'
import { countOrbs, MAX_ORBS, plannerClearKey } from '@clannad/core/progress-keys'
import type { Gate, PlannerGraph } from '@clannad/core/planner-types'
import { historyMasks } from '@clannad/core/history-sets'

// A question has one MDD variable. Only the school transfer between
// independent roots may change which bank that variable represents.
function useBank(banks: Map<string, boolean>, key: string, school: boolean) {
  if (banks.has(key) && banks.get(key) !== school) throw new Error(`Mixed history banks for ${key}`)
  banks.set(key, school)
}

function checkBanks(banks: Map<string, boolean>, gates?: Gate[]) {
  for (const g of gates ?? []) if (g.kind === 'history') useBank(banks, g.key, !!g.school)
}

export function historyDiagram(graph: PlannerGraph) {
  const { bits, written } = historyMasks(graph)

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

  const keys = [...domains.keys()]
  const numVars = keys.length * 2
  const rank = new Map<string, number>()
  const varKey: string[] = new Array(numVars)
  const domainSize: number[] = new Array(numVars)
  const valueIndex: Map<Value, number>[] = new Array(numVars)
  const nullIndex: number[] = new Array(numVars)
  for (let i = keys.length - 1; i >= 0; i--) {
    const key = keys[i]
    const values = domains.get(key)!
    const idxMap = new Map<Value, number>()
    for (let j = 0; j < values.length; j++) idxMap.set(values[j], j)
    const nIdx = idxMap.get(null) ?? -1
    const r = rank.size
    rank.set(key, r)
    varKey[r] = key
    domainSize[r] = values.length
    valueIndex[r] = idxMap
    nullIndex[r] = nIdx
    const shadowKey = '@' + key
    const sr = r + 1
    rank.set(shadowKey, sr)
    varKey[sr] = shadowKey
    domainSize[sr] = values.length
    valueIndex[sr] = idxMap
    nullIndex[sr] = nIdx
  }

  const table: { key: string; children: number[] }[] = []
  const nodeRank: number[] = []
  const nodeChildren: number[][] = []
  type VarTable = { slots: Int32Array; count: number }
  const varTables: (VarTable | undefined)[] = new Array(numVars)

  type CombineCache = { a: Int32Array; b: Int32Array; res: Int32Array; mask: number; count: number }
  const MAX_COMBINE_CACHE = 1 << 20
  function createCombineCache(size = 1 << 10): CombineCache {
    return {
      a: new Int32Array(size),
      b: new Int32Array(size),
      res: new Int32Array(size),
      mask: size - 1,
      count: 0,
    }
  }
  function growCombineCache(cache: CombineCache) {
    const oldA = cache.a
    const oldB = cache.b
    const oldRes = cache.res
    const nextSize = oldA.length * 2
    const nextA = new Int32Array(nextSize)
    const nextB = new Int32Array(nextSize)
    const nextRes = new Int32Array(nextSize)
    const nextMask = nextSize - 1
    let count = 0
    for (let i = 0; i < oldA.length; i++) {
      const a = oldA[i]
      if (a === 0) continue
      const b = oldB[i]
      const h = (Math.imul(a, 0x9e3779b1) ^ Math.imul(b, 0x85ebca6b)) & nextMask
      if (nextA[h] === 0) count++
      nextA[h] = a
      nextB[h] = b
      nextRes[h] = oldRes[i]
    }
    cache.a = nextA
    cache.b = nextB
    cache.res = nextRes
    cache.mask = nextMask
    cache.count = count
  }
  const andCache = createCombineCache()
  const orCache = createCombineCache()
  const invertMemo = new Map<number, number>()
  const beforeValueMemo: (Map<number, number>[] | undefined)[] = new Array(numVars)
  const beforeCountsMemo: (Map<string, Map<number, number>> | undefined)[] = new Array(numVars)

  // Recursive calls can replace scratch. Compute each child before indexing the buffer.
  let scratch = new Int32Array(1024)
  let scratchTop = 0
  function allocScratch(len: number): number {
    const base = scratchTop
    const next = base + len
    if (next > scratch.length) {
      let cap = scratch.length * 2
      while (cap < next) cap *= 2
      const grown = new Int32Array(cap)
      grown.set(scratch)
      scratch = grown
    }
    scratchTop = next
    return base
  }

  function hashChildren(children: number[]): number {
    let h = 2166136261
    for (let i = 0; i < children.length; i++) {
      h = Math.imul(h ^ children[i], 16777619)
    }
    return h ^ (h >>> 16)
  }

  function hashScratch(base: number, len: number): number {
    let h = 2166136261
    for (let i = 0; i < len; i++) {
      h = Math.imul(h ^ scratch[base + i], 16777619)
    }
    return h ^ (h >>> 16)
  }

  function insertVarTable(r: number, bucket: VarTable, idx: number, children: number[]): number {
    const id = table.push({ key: varKey[r], children }) + 1
    nodeRank.push(r)
    nodeChildren.push(children)
    const slots = bucket.slots
    slots[idx] = id
    bucket.count++
    if (bucket.count * 2 >= slots.length) {
      const nextSlots = new Int32Array(slots.length * 2)
      const nextMask = nextSlots.length - 1
      for (let i = 0; i < slots.length; i++) {
        const existing = slots[i]
        if (existing === 0) continue
        let j = hashChildren(nodeChildren[existing - 2]) & nextMask
        while (nextSlots[j] !== 0) j = (j + 1) & nextMask
        nextSlots[j] = existing
      }
      bucket.slots = nextSlots
    }
    return id
  }

  // Terminals 0 and 1 mean no histories and all histories respectively.
  function branchRankScratch(r: number, base: number, len: number): number {
    const first = scratch[base]
    let allEqual = true
    for (let i = 1; i < len; i++) {
      if (scratch[base + i] !== first) {
        allEqual = false
        break
      }
    }
    if (allEqual) return first

    let bucket = varTables[r]
    if (!bucket) {
      bucket = { slots: new Int32Array(16), count: 0 }
      varTables[r] = bucket
    }
    const slots = bucket.slots
    const mask = slots.length - 1
    let idx = hashScratch(base, len) & mask
    while (true) {
      const existing = slots[idx]
      if (existing === 0) break
      const ec = nodeChildren[existing - 2]
      let same = true
      for (let i = 0; i < len; i++) {
        if (ec[i] !== scratch[base + i]) {
          same = false
          break
        }
      }
      if (same) return existing
      idx = (idx + 1) & mask
    }

    const children = new Array<number>(len)
    for (let i = 0; i < len; i++) children[i] = scratch[base + i]
    return insertVarTable(r, bucket, idx, children)
  }

  function branchRank(r: number, children: number[]): number {
    const len = children.length
    const first = children[0]
    let allEqual = true
    for (let i = 1; i < len; i++) {
      if (children[i] !== first) {
        allEqual = false
        break
      }
    }
    if (allEqual) return first

    let bucket = varTables[r]
    if (!bucket) {
      bucket = { slots: new Int32Array(16), count: 0 }
      varTables[r] = bucket
    }
    const slots = bucket.slots
    const mask = slots.length - 1
    let idx = hashChildren(children) & mask
    while (true) {
      const existing = slots[idx]
      if (existing === 0) break
      const ec = nodeChildren[existing - 2]
      let same = true
      for (let i = 0; i < len; i++) {
        if (ec[i] !== children[i]) {
          same = false
          break
        }
      }
      if (same) return existing
      idx = (idx + 1) & mask
    }

    return insertVarTable(r, bucket, idx, children)
  }

  function branch(key: string, children: number[]) {
    return branchRank(rank.get(key)!, children)
  }

  function combine(a: number, b: number, union: boolean): number {
    if (a === b) return a
    if (a > b) {
      const t = a
      a = b
      b = t
    }
    if (a === 0) return union ? b : 0
    if (a === 1) return union ? 1 : b
    const cache = union ? orCache : andCache
    const hash = Math.imul(a, 0x9e3779b1) ^ Math.imul(b, 0x85ebca6b)
    let slot = hash & cache.mask
    if (cache.a[slot] === a && cache.b[slot] === b) return cache.res[slot]
    const rx = nodeRank[a - 2]
    const ry = nodeRank[b - 2]
    const r = rx < ry ? rx : ry
    const len = domainSize[r]
    const base = allocScratch(len)
    if (rx === ry) {
      const xc = nodeChildren[a - 2]
      const yc = nodeChildren[b - 2]
      for (let i = 0; i < len; i++) {
        const child = combine(xc[i], yc[i], union)
        scratch[base + i] = child
      }
    } else if (rx < ry) {
      const xc = nodeChildren[a - 2]
      for (let i = 0; i < len; i++) {
        const child = combine(xc[i], b, union)
        scratch[base + i] = child
      }
    } else {
      const yc = nodeChildren[b - 2]
      for (let i = 0; i < len; i++) {
        const child = combine(a, yc[i], union)
        scratch[base + i] = child
      }
    }
    const result = branchRankScratch(r, base, len)
    scratchTop = base
    slot = hash & cache.mask
    if (cache.a[slot] === 0) {
      cache.count++
      if (cache.count * 2 >= cache.a.length && cache.a.length < MAX_COMBINE_CACHE) {
        growCombineCache(cache)
        slot = hash & cache.mask
      }
    }
    cache.a[slot] = a
    cache.b[slot] = b
    cache.res[slot] = result
    return result
  }
  const and = (a: number, b: number) => combine(a, b, false)
  const or = (a: number, b: number) => combine(a, b, true)

  function invert(id: number): number {
    if (id < 2) return 1 - id
    const cached = invertMemo.get(id)
    if (cached !== undefined) return cached
    const r = nodeRank[id - 2]
    const src = nodeChildren[id - 2]
    const len = src.length
    const base = allocScratch(len)
    for (let i = 0; i < len; i++) {
      const child = invert(src[i])
      scratch[base + i] = child
    }
    const result = branchRankScratch(r, base, len)
    scratchTop = base
    invertMemo.set(id, result)
    if (result >= 2) invertMemo.set(result, id)
    return result
  }

  function equalsRank(r: number, valIdx: number): number {
    const len = domainSize[r]
    const base = allocScratch(len)
    for (let i = 0; i < len; i++) scratch[base + i] = i === valIdx ? 1 : 0
    const result = branchRankScratch(r, base, len)
    scratchTop = base
    return result
  }
  const equals = (key: string, value: Value) => {
    const r = rank.get(key)!
    return equalsRank(r, valueIndex[r].get(value) ?? -1)
  }
  const nodes = new Map(graph.nodes.map((n) => [n.id, n]))

  const routes = new Map(graph.targets.map((t) => [t.id, t.routes]))
  for (const root of Object.values(graph.roots)) {
    const banks = new Map<string, boolean>()
    const reachable = new Set([root])
    for (const id of reachable) {
      const n = nodes.get(id)
      if (!n) continue
      checkBanks(banks, n.gates)
      for (const op of updates(n)) if (op.kind !== 'award') useBank(banks, op.key, false)
      for (const route of routes.get(id) ?? []) checkBanks(banks, route)
      for (const edge of n.edges) {
        if (edge.unresolved) continue
        checkBanks(banks, edge.gates)
        reachable.add(edge.to)
      }
    }
  }

  function gate(g: Gate) {
    const { key, accepts } = guard(g)
    const r = rank.get(key)!
    const len = domainSize[r]
    const base = allocScratch(len)
    for (let i = 0; i < len; i++) scratch[base + i] = 0
    const map = valueIndex[r]
    for (let i = 0; i < accepts.length; i++) {
      const idx = map.get(accepts[i])
      if (idx !== undefined) scratch[base + idx] = 1
    }
    const result = branchRankScratch(r, base, len)
    scratchTop = base
    return result
  }
  const compiled = new Map<Gate[], number>()
  function guards(gates?: Gate[]) {
    if (!gates) return 1
    let result = compiled.get(gates)
    if (result === undefined) {
      // Callers can also supply conjunctions outside the graph.
      if (gates.length > 1) checkBanks(new Map(), gates)
      result = 1
      for (let i = 0; i < gates.length; i++) result = and(result, gate(gates[i]))
      compiled.set(gates, result)
    }
    return result
  }

  function getBeforeValueCache(targetRank: number, valIdx: number): Map<number, number> {
    let byVal = beforeValueMemo[targetRank]
    if (!byVal) {
      byVal = new Array(domainSize[targetRank])
      beforeValueMemo[targetRank] = byVal
    }
    let cache = byVal[valIdx]
    if (!cache) {
      cache = new Map<number, number>()
      byVal[valIdx] = cache
    }
    return cache
  }

  function getBeforeCountsCache(targetRank: number, counts: number[]): Map<number, number> {
    let byCounts = beforeCountsMemo[targetRank]
    if (!byCounts) {
      byCounts = new Map<string, Map<number, number>>()
      beforeCountsMemo[targetRank] = byCounts
    }
    const countsKey = counts.join(',')
    let cache = byCounts.get(countsKey)
    if (!cache) {
      cache = new Map<number, number>()
      byCounts.set(countsKey, cache)
    }
    return cache
  }

  function beforeValue(id: number, targetRank: number, valIdx: number, cache: Map<number, number>): number {
    if (id < 2) return id
    const r = nodeRank[id - 2]
    if (r > targetRank) return id
    if (r === targetRank) return nodeChildren[id - 2][valIdx]
    const cached = cache.get(id)
    if (cached !== undefined) return cached
    const src = nodeChildren[id - 2]
    const len = src.length
    const base = allocScratch(len)
    for (let i = 0; i < len; i++) {
      const child = beforeValue(src[i], targetRank, valIdx, cache)
      scratch[base + i] = child
    }
    const result = branchRankScratch(r, base, len)
    scratchTop = base
    cache.set(id, result)
    return result
  }

  function beforeCounts(id: number, targetRank: number, counts: number[], cache: Map<number, number>): number {
    if (id < 2) return id
    const r = nodeRank[id - 2]
    if (r > targetRank) return id
    if (r === targetRank) {
      const src = nodeChildren[id - 2]
      const len = src.length
      const base = allocScratch(len)
      for (let i = 0; i < len; i++) scratch[base + i] = src[counts[i]]
      const result = branchRankScratch(targetRank, base, len)
      scratchTop = base
      return result
    }
    const cached = cache.get(id)
    if (cached !== undefined) return cached
    const src = nodeChildren[id - 2]
    const len = src.length
    const base = allocScratch(len)
    for (let i = 0; i < len; i++) {
      const child = beforeCounts(src[i], targetRank, counts, cache)
      scratch[base + i] = child
    }
    const result = branchRankScratch(r, base, len)
    scratchTop = base
    cache.set(id, result)
    return result
  }

  // Substitute the value written by a node into its continuation.
  function before(id: number, key: string, value: Value, counts?: number[]): number {
    if (id < 2) return id
    const targetRank = rank.get(key)!
    if (counts) return beforeCounts(id, targetRank, counts, getBeforeCountsCache(targetRank, counts))
    const valIdx = valueIndex[targetRank].get(value) ?? -1
    if (valIdx < 0) return beforeValue(id, targetRank, -1, new Map())
    return beforeValue(id, targetRank, valIdx, getBeforeValueCache(targetRank, valIdx))
  }

  // A bypass can only supply the unset value at a join if its predecessor
  // cannot have written that key. Eliminate those variables at the join.
  const numNodes = graph.nodes.length
  const nodeIndex = new Map<string, number>()
  const nodeIds: string[] = new Array(numNodes)
  for (let i = 0; i < numNodes; i++) {
    const id = graph.nodes[i].id
    nodeIndex.set(id, i)
    nodeIds[i] = id
  }

  const bitRanks = new Map<bigint, number>()
  for (const [key, bit] of bits) {
    const r = rank.get(key)
    if (r !== undefined) bitRanks.set(bit, r)
  }
  type UnsetOp = { rank: number; valIdx: number; cache: Map<number, number> }
  function unsetOps(from: string, to: string): UnsetOp[] {
    const result: UnsetOp[] = []
    for (let diff = written.get(to)! & ~written.get(from)!; diff; diff &= diff - 1n) {
      const r = bitRanks.get(diff & -diff)!
      const valIdx = nullIndex[r]
      result.push({ rank: r, valIdx, cache: getBeforeValueCache(r, valIdx) })
    }
    return result
  }

  type ParentEdge = { from: number; guardId: number; unset: UnsetOp[] }
  const parents: ParentEdge[][] = Array.from({ length: numNodes }, () => [])
  for (let i = 0; i < numNodes; i++) {
    const n = graph.nodes[i]
    for (const edge of n.edges) {
      if (edge.unresolved) continue
      const toIdx = nodeIndex.get(edge.to)!
      parents[toIdx].push({ from: i, guardId: guards(edge.gates), unset: unsetOps(n.id, edge.to) })
    }
  }

  // Cache ancestor traversal order per (end, stop) within this diagram instance.
  const unstoppedOrders: (Int32Array | undefined)[] = new Array(numNodes)
  const stoppedOrders: (Map<number, Int32Array> | undefined)[] = new Array(numNodes)
  function ancestorOrder(endIdx: number, stopIdx: number): Int32Array {
    let order = stopIdx < 0 ? unstoppedOrders[endIdx] : stoppedOrders[endIdx]?.get(stopIdx)
    if (!order) {
      const visited = new Uint8Array(numNodes)
      const list: number[] = []
      function visit(idx: number) {
        if (idx === stopIdx || visited[idx]) return
        visited[idx] = 1
        const ps = parents[idx]
        for (let i = 0; i < ps.length; i++) visit(ps[i].from)
        list.push(idx)
      }
      visit(endIdx)
      list.reverse()
      order = Int32Array.from(list)
      if (stopIdx < 0) {
        unstoppedOrders[endIdx] = order
      } else {
        let byStop = stoppedOrders[endIdx]
        if (!byStop) {
          byStop = new Map<number, Int32Array>()
          stoppedOrders[endIdx] = byStop
        }
        byStop.set(stopIdx, order)
      }
    }
    return order
  }

  const orbsRank = rank.get('orbs')!
  type CompiledOp =
    | { kind: 'set'; rank: number; valIdx: number; cache: Map<number, number> }
    | {
        kind: 'award'
        rank: number
        valIdx: number
        cache: Map<number, number>
        counts: number[]
        countsCache: Map<number, number>
        eqNull: number
        eqYes: number
      }
  type CompiledNode = { guardId: number; ops: CompiledOp[] }
  const compiledNodes: CompiledNode[] = new Array(numNodes)
  for (let idx = 0; idx < numNodes; idx++) {
    const n = graph.nodes[idx]
    const raw = updates(n)
    const ops: CompiledOp[] = new Array(raw.length)
    for (let i = raw.length - 1, j = 0; i >= 0; i--, j++) {
      const op = raw[i]
      const r = rank.get(op.key)!
      const valIdx = valueIndex[r].get(op.value)!
      const cache = getBeforeValueCache(r, valIdx)
      if (op.kind === 'award') {
        ops[j] = {
          kind: 'award',
          rank: r,
          valIdx,
          cache,
          counts: op.counts,
          countsCache: getBeforeCountsCache(orbsRank, op.counts),
          eqNull: equalsRank(r, nullIndex[r]),
          eqYes: equalsRank(r, valIdx),
        }
      } else {
        ops[j] = { kind: 'set', rank: r, valIdx, cache }
      }
    }
    compiledNodes[idx] = { guardId: guards(n.gates), ops }
  }
  const stats = { backward: 0, unstopped: 0 }

  // Least fixed point: a retry succeeds only if some finite continuation wins.
  function backwardCore(
    end: string,
    condition: number,
    stop?: string,
    fromRoot = false,
    maxTableSize?: number,
  ): { wins: Int32Array; touched: number[] } | undefined {
    stats.backward++
    if (stop === undefined) stats.unstopped++
    const endIdx = nodeIndex.get(end)!
    const stopIdx = stop === undefined ? -1 : (nodeIndex.get(stop) ?? -1)
    const wins = new Int32Array(numNodes)
    const touched: number[] = []
    const order = ancestorOrder(endIdx, stopIdx)
    const inQueue = new Uint8Array(numNodes)
    const queue: number[] = new Array(order.length)
    for (let i = 0; i < order.length; i++) {
      const idx = order[i]
      queue[i] = idx
      inQueue[idx] = 1
    }
    let exceeded = false
    function add(idx: number, value: number) {
      if (exceeded || !value) return
      const compiledNode = compiledNodes[idx]
      const ops = compiledNode.ops
      for (let i = 0; i < ops.length; i++) {
        if (value < 2) break
        const op = ops[i]
        value = beforeValue(value, op.rank, op.valIdx, op.cache)
        if (op.kind === 'award' && value >= 2) {
          const fresh = beforeCounts(value, orbsRank, op.counts, op.countsCache)
          if (fresh !== value) value = or(and(op.eqNull, fresh), and(op.eqYes, value))
        }
      }
      const old = wins[idx]
      const next = or(old, and(compiledNode.guardId, value))
      if (maxTableSize !== undefined && table.length > maxTableSize) {
        exceeded = true
        return
      }
      if (next === old) return
      if (old === 0) touched.push(idx)
      wins[idx] = next
      if (idx !== stopIdx && !inQueue[idx]) {
        inQueue[idx] = 1
        queue.push(idx)
      }
    }
    add(endIdx, condition)
    for (let qHead = 0; qHead < queue.length; qHead++) {
      if (exceeded) return
      const idx = queue[qHead]
      inQueue[idx] = 0
      const win = wins[idx]
      if (!win) continue
      const parentList = parents[idx]
      for (let i = 0; i < parentList.length; i++) {
        const { from, guardId, unset } = parentList[i]
        if (from === endIdx) continue
        let value = and(guardId, win)
        if (!value) continue
        if (fromRoot && value >= 2) {
          for (let j = 0; j < unset.length; j++) {
            const u = unset[j]
            value = beforeValue(value, u.rank, u.valIdx, u.cache)
            if (value < 2) break
          }
        }
        add(from, value)
        if (exceeded) return
      }
    }
    return { wins, touched }
  }
  function backward(end: string, condition: number, stop?: string, fromRoot = false) {
    const { wins, touched } = backwardCore(end, condition, stop, fromRoot)!
    const result = new Map<string, number>()
    for (let i = 0; i < touched.length; i++) {
      const idx = touched[i]
      result.set(nodeIds[idx], wins[idx])
    }
    return result
  }
  function collectKeys(id: number, out: Set<string>, filter?: (key: string) => boolean) {
    const visited = new Set<number>()
    function walk(nodeId: number) {
      if (nodeId < 2 || visited.has(nodeId)) return
      visited.add(nodeId)
      const key = varKey[nodeRank[nodeId - 2]]
      const children = nodeChildren[nodeId - 2]
      if (!filter || filter(key)) out.add(key)
      for (let i = 0; i < children.length; i++) walk(children[i])
    }
    walk(id)
  }
  function supportedBy(id: number, allowed: ReadonlySet<string>): boolean {
    const visited = new Set<number>()
    function walk(nodeId: number): boolean {
      if (nodeId < 2 || visited.has(nodeId)) return true
      visited.add(nodeId)
      if (!allowed.has(varKey[nodeRank[nodeId - 2]])) return false
      const children = nodeChildren[nodeId - 2]
      for (let i = 0; i < children.length; i++) {
        if (!walk(children[i])) return false
      }
      return true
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
    for (let i = 0; i < unique.length; i++) {
      const key = unique[i]
      const values = domains.get(key)!
      const shadowKey = '@' + key
      if (!domains.has(shadowKey)) domains.set(shadowKey, values)
      const r = rank.get(key)!
      const sr = r + 1
      const len = values.length
      const children = new Array<number>(len)
      for (let j = 0; j < len; j++) children[j] = equalsRank(sr, j)
      condition = and(condition, branchRank(r, children))
      if (table.length > maxTableSize) return
    }
    const res = backwardCore(end, condition, undefined, true, maxTableSize)
    if (!res) return
    const rootIdx = nodeIndex.get(root)
    return rootIdx === undefined ? 0 : res.wins[rootIdx]
  }
  // Restrict non-@ variables to concrete initial values and unshadow @k -> k.
  function restrictShadow(id: number, read: (key: string) => Value): number {
    const seen = new Map<number, number>()
    function walk(nodeId: number): number {
      if (nodeId < 2) return nodeId
      const cached = seen.get(nodeId)
      if (cached !== undefined) return cached
      const r = nodeRank[nodeId - 2]
      const src = nodeChildren[nodeId - 2]
      let result: number
      if (r & 1) {
        const len = src.length
        const children = new Array<number>(len)
        for (let i = 0; i < len; i++) children[i] = walk(src[i])
        result = branchRank(r - 1, children)
      } else {
        result = walk(src[valueIndex[r].get(read(varKey[r]))!])
      }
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
      const r = nodeRank[nodeId - 2]
      const src = nodeChildren[nodeId - 2]
      let result: number
      if (r & 1) {
        const len = src.length
        const children = new Array<number>(len)
        for (let i = 0; i < len; i++) children[i] = walk(src[i])
        result = branchRank(unshadow ? r - 1 : r, children)
      } else {
        const action = classify(varKey[r])
        if (action === 'keep') {
          const len = src.length
          const children = new Array<number>(len)
          for (let i = 0; i < len; i++) children[i] = walk(src[i])
          result = branchRank(r, children)
        } else if (action === 'null') {
          result = walk(src[nullIndex[r]])
        } else {
          result = 0
          for (let i = 0; i < src.length; i++) result = or(result, walk(src[i]))
        }
      }
      seen.set(nodeId, result)
      return result
    }
    return walk(id)
  }
  function contains(set: number, read: (key: string) => Value | undefined): boolean {
    if (set < 2) return set === 1
    let visited: Set<number> | undefined
    function walk(nodeId: number): boolean {
      while (nodeId >= 2) {
        const r = nodeRank[nodeId - 2]
        const value = read(varKey[r])
        if (value !== undefined) {
          const idx = valueIndex[r].get(value)
          if (idx === undefined) return false
          nodeId = nodeChildren[nodeId - 2][idx]
          continue
        }
        if (visited?.has(nodeId)) return false
        ;(visited ??= new Set()).add(nodeId)
        const children = nodeChildren[nodeId - 2]
        for (let i = 0; i < children.length; i++) {
          if (walk(children[i])) return true
        }
        return false
      }
      return nodeId === 1
    }
    return walk(set)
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
