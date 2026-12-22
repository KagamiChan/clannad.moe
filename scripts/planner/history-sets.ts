import { historyDiagram } from './history-diagram.ts'
import { flagBit, forward, initialState, type State, type Value } from '@clannad/core/planner-transition'
import { createPathPlanner } from '@clannad/core/path-planner'
import { countOrbs, plannerClearKey } from '@clannad/core/progress-keys'
import type { Gate, HistoryGate, PlannerGraph, PlannerNode } from '@clannad/core/planner-types'

type Projection = {
  keys: ReadonlySet<string>
  failed(): boolean
  reachable(condition: number): boolean
  possible(condition: number, progress: string[], school?: Record<string, Value>): boolean
  reachableSet(): number | undefined
}

type HistoryContext = {
  graph: PlannerGraph
  planner: ReturnType<typeof createPathPlanner>
  diagram: ReturnType<typeof historyDiagram>
  reach: Map<string, number>
  analyzedWins: Map<string, Map<string, number>>
  analyzedTargets: Map<string, { visible: number; success: number }>
  projections: Map<string, Projection[]>
  schoolEndReachable: boolean | undefined
  schoolTransferKeyList: string[] | undefined
}

function collectSchoolTransferKeys(graph: PlannerGraph): string[] {
  const found = new Set<string>()
  function collect(g: Gate) {
    if (g.kind === 'history' && g.school) found.add(g.key)
  }
  for (const node of graph.nodes) {
    node.gates?.forEach(collect)
    for (const edge of node.edges) edge.gates?.forEach(collect)
  }
  for (const target of graph.targets) target.routes?.flat().forEach(collect)
  return [...found]
}

function getSchoolTransferKeys(ctx: HistoryContext): string[] {
  if (ctx.schoolTransferKeyList) return ctx.schoolTransferKeyList
  if (ctx.graph.transfers?.keys.length) return (ctx.schoolTransferKeyList = [...ctx.graph.transfers.keys])
  return (ctx.schoolTransferKeyList = collectSchoolTransferKeys(ctx.graph))
}

function isReachable(ctx: HistoryContext, end: string, condition: number): boolean {
  const { graph, planner, diagram } = ctx
  const { table, keys, nodes, before, backward, or } = diagram
  const after = planner.sectionOf(end) === 'after-story'
  const root = after ? graph.roots.after : graph.roots.school
  let set = backward(end, condition, undefined, true).get(root) ?? 0
  for (const key of keys) {
    if (nodes.has(key) && (planner.sectionOf(key) === 'after-story') === after) set = before(set, key, null)
  }
  if (!after || !set) return set !== 0
  // Persistent state can change between runs. Retain only school history.
  function transfer(id: number): number {
    if (id < 2) return id
    const { key, children } = table[id - 2]
    return nodes.has(key) ? id : children.map(transfer).reduce(or, 0)
  }
  return isReachable(ctx, graph.clears[graph.schoolClear], transfer(set))
}

function computeReachableSet(
  ctx: HistoryContext,
  after: boolean,
  base: number | undefined,
  limits?: { maxKeys?: number; maxNodes?: number },
): number | undefined {
  const { graph, planner, diagram, projections } = ctx
  const { nodes, and, collectKeys, quantifyShadow } = diagram
  if (base === undefined) return undefined
  if (base === 0) return 0
  if (!after) {
    return quantifyShadow(
      base,
      (key) => (nodes.has(key) && planner.sectionOf(key) !== 'after-story' ? 'null' : 'any'),
      true,
    )
  }
  // Persistent state can change between runs. Retain school history and @-keys.
  const transferred = quantifyShadow(
    base,
    (key) => (nodes.has(key) ? (planner.sectionOf(key) === 'after-story' ? 'null' : 'keep') : 'any'),
    false,
  )
  if (transferred === 0) return 0
  const schoolKeys = new Set<string>()
  collectKeys(transferred, schoolKeys, (key) => !key.startsWith('@'))
  const schoolEnd = graph.clears[graph.schoolClear]
  if (!schoolKeys.size) {
    if (ctx.schoolEndReachable === undefined) ctx.schoolEndReachable = isReachable(ctx, schoolEnd, 1)
    return ctx.schoolEndReachable ? quantifyShadow(transferred, () => 'any', true) : 0
  }
  // Project schoolEnd once onto all school-transfer keys when covered, or
  // onto just `schoolKeys` if an extra key (e.g. an observed bypass) appears.
  const transferKeyList = getSchoolTransferKeys(ctx)
  const coveredByTransfers = [...schoolKeys].every((k) => transferKeyList.includes(k))
  const targetSchoolKeys = coveredByTransfers ? transferKeyList : schoolKeys
  const schoolLimits = limits ?? { maxKeys: Math.max(32, [...targetSchoolKeys].length), maxNodes: 100_000 }
  let schoolProj = projections.get(schoolEnd)?.find((p) => !p.failed() && [...schoolKeys].every((k) => p.keys.has(k)))
  if (!schoolProj) {
    schoolProj = projectNode(ctx, schoolEnd, targetSchoolKeys, schoolLimits)
    if (!limits) {
      const list = projections.get(schoolEnd) ?? []
      list.push(schoolProj)
      projections.set(schoolEnd, list)
    }
  }
  const schoolValid = schoolProj.reachableSet()
  if (schoolValid === undefined) return undefined
  return quantifyShadow(and(transferred, schoolValid), () => 'any', true)
}

function projectNode(
  ctx: HistoryContext,
  end: string,
  queryKeys: Iterable<string>,
  limits?: { maxKeys?: number; maxNodes?: number },
): Projection {
  const { graph, planner, diagram, reach, projections } = ctx
  const { domains, matches, backward, and, supportedBy, project: projectRaw, restrictShadow } = diagram
  const keySet = new Set<string>()
  for (const key of queryKeys) {
    if (!key.startsWith('@') && domains.has(key)) keySet.add(key)
  }
  const existingList = projections.get(end)
  if (!limits && existingList) {
    const covering = existingList.find((p) => !p.failed() && [...keySet].every((k) => p.keys.has(k)))
    if (covering) return covering
    // If a smaller or equal projection on this same end already exceeded the
    // guardrail, avoid retrying a doomed projection on the same node.
    const doomed = existingList.find((p) => p.failed() && p.keys.size <= keySet.size)
    if (doomed) return doomed
  }

  const after = planner.sectionOf(end) === 'after-story'
  const root = after ? graph.roots.after : graph.roots.school
  let computed = false
  let raw: number | undefined
  let computedReachable = false
  let cachedReachable: number | undefined
  const restrictedCache = new Map<string, number>()

  function ensureRaw(): number | undefined {
    if (!computed) {
      computed = true
      raw = projectRaw(end, keySet, root, limits)
    }
    return raw
  }

  function reachableSet(): number | undefined {
    if (computedReachable) return cachedReachable
    computedReachable = true
    cachedReachable = computeReachableSet(ctx, after, ensureRaw(), limits)
    return cachedReachable
  }

  function fallbackPossible(condition: number, progress: string[], school: Record<string, Value>) {
    const key = end + ':' + condition
    if (!reach.has(key)) reach.set(key, backward(end, condition, undefined, true).get(root) ?? 0)
    return matches(reach.get(key)!, progress, school)
  }

  const projection: Projection = {
    keys: keySet,
    failed: () => computed && raw === undefined,
    reachableSet,
    reachable(condition: number) {
      if (condition === 0) return false
      if (!supportedBy(condition, keySet)) return isReachable(ctx, end, condition)
      const set = reachableSet()
      if (set === undefined) return isReachable(ctx, end, condition)
      return and(set, condition) !== 0
    },
    possible(condition: number, progress: string[], school: Record<string, Value> = {}) {
      if (condition === 0) return false
      if (!supportedBy(condition, keySet)) return fallbackPossible(condition, progress, school)
      const base = ensureRaw()
      if (base === undefined) return fallbackPossible(condition, progress, school)
      if (base === 0) return false
      const cacheKey = Object.keys(school).length ? JSON.stringify([progress, school]) : progress.join('\0')
      let restricted = restrictedCache.get(cacheKey)
      if (restricted === undefined) {
        restricted = restrictShadow(base, (key) =>
          key === 'orbs' ? String(countOrbs(progress)) : progress.includes(key) ? 'yes' : (school[key] ?? null),
        )
        restrictedCache.set(cacheKey, restricted)
      }
      return and(restricted, condition) !== 0
    },
  }
  if (!limits) {
    const list = existingList ?? []
    list.push(projection)
    projections.set(end, list)
  }
  return projection
}

function walkWitness(
  ctx: HistoryContext,
  root: string,
  menu: string,
  prefix: Map<string, number>,
  progress: string[],
  school: Record<string, Value>,
  reverse: boolean,
) {
  const { graph, diagram } = ctx
  const { nodes, contains, matches } = diagram
  if (!matches(prefix.get(root) ?? 0, progress, school)) return []
  const events = new Set(progress)
  const clears = Object.keys(graph.clears).reduce(
    (bits, flag) => (events.has(plannerClearKey(+flag)) ? bits | flagBit(+flag) : bits),
    0n,
  )
  const { enter, leave } = forward(events, (g, state) => (g.school ? state.school : state.current)[g.key] ?? null)
  const choices: { choice: string; menu: PlannerNode; matches: (set: number) => boolean }[] = []
  const visited = new Set<string>()
  function walk(at: string, previous: State): State | undefined {
    const n = nodes.get(at)!
    const state = enter(n, previous, [], 'strict')
    if (!state) return
    if (at === menu) return state
    const key = JSON.stringify([at, state.current, String(state.clears), state.orbs])
    if (visited.has(key)) return
    visited.add(key)
    // Retain the exact forward state before each option, including
    // observations, retries and any intervening first-clear awards.
    const matchesState = (set: number) =>
      contains(set, (key) =>
        key === 'orbs'
          ? String(state.orbs)
          : key.startsWith('clear:')
            ? state.clears & flagBit(Number(key.slice(6)))
              ? 'yes'
              : null
            : events.has(key)
              ? 'yes'
              : (state.current[key] ?? state.school[key] ?? null),
      )
    for (const e of reverse ? [...n.edges].reverse() : n.edges) {
      if (e.unresolved || !leave(e, state, [], 'strict') || !matchesState(prefix.get(e.to) ?? 0)) continue
      const pick = nodes.get(e.to)!.pick
      if (pick) choices.push({ choice: pick[1], menu: n, matches: matchesState })
      const result = walk(e.to, state)
      if (result) return result
      if (pick) choices.pop()
    }
  }
  const result = walk(root, initialState(countOrbs(progress), clears, {}, school))
  if (!result) throw Error('No witness at ' + menu)
  return choices.filter(({ choice }) => result.current[nodes.get(choice)!.pick![0]] === choice)
}

function analyzeTarget(
  ctx: HistoryContext,
  menu: string,
  choice: string,
  target: string,
  progress: string[],
  school: Record<string, Value> = {},
) {
  const { graph, planner, diagram, reach, analyzedWins, analyzedTargets, projections } = ctx
  const { nodes, matches, guards, backward, and, or, supportedBy } = diagram
  const root = planner.sectionOf(menu) === 'after-story' ? graph.roots.after : graph.roots.school
  const targetKey = menu + '\0' + choice + '\0' + target
  let cached = analyzedTargets.get(targetKey)
  if (!cached) {
    const winsKey = menu + '\0' + target
    let wins = analyzedWins.get(winsKey)
    if (!wins) {
      const routes = graph.targets.find((t) => t.id === target)!.routes
      wins = backward(target, routes?.map(guards).reduce(or, 0) ?? 1, menu, true)
      analyzedWins.set(winsKey, wins)
    }
    const visible = nodes
      .get(menu)!
      .edges.filter((e) => e.to === choice && !e.unresolved)
      .map((e) => guards(e.gates))
      .reduce(or, 0)
    const success = and(wins.get(choice) ?? 0, visible)
    cached = { visible, success }
    analyzedTargets.set(targetKey, cached)
  }
  const { visible, success } = cached
  function possible(condition: number) {
    if (condition === 0) return false
    const list = projections.get(menu)
    if (list) {
      for (const proj of list) {
        if (!proj.failed() && supportedBy(condition, proj.keys)) return proj.possible(condition, progress, school)
      }
    }
    const key = menu + ':' + condition
    if (!reach.has(key)) reach.set(key, backward(menu, condition, undefined, true).get(root) ?? 0)
    return matches(reach.get(key)!, progress, school)
  }
  let lastWitnessCondition: number | undefined
  let lastWitnessPrefix: Map<string, number> | undefined
  function witness(condition: number, reverse = false) {
    const prefix =
      lastWitnessCondition === condition && lastWitnessPrefix
        ? lastWitnessPrefix
        : (lastWitnessPrefix = backward(menu, (lastWitnessCondition = condition), undefined, true))
    return walkWitness(ctx, root, menu, prefix, progress, school, reverse)
  }
  return { visible, success, possible, witness }
}

function dependsInTable(table: ReturnType<typeof historyDiagram>['table'], set: number, key: string): boolean {
  const visited = new Set<number>()
  function walk(id: number): boolean {
    if (id < 2 || visited.has(id)) return false
    visited.add(id)
    const n = table[id - 2]
    return n.key === key || n.children.some(walk)
  }
  return walk(set)
}

// Keep a copy of each transferred answer while substituting writes
// backwards. This projects complete School Life runs onto exactly the
// questions After Story can ask, preserving correlations between answers.
function computeSchoolTransfers(ctx: HistoryContext) {
  const { graph, diagram } = ctx
  const { table, domains, branch, equals, backward, and } = diagram
  const keys = collectSchoolTransferKeys(graph)
  let condition = 1
  for (const key of keys) {
    const values = domains.get(key)!
    domains.set('@' + key, values)
    condition = and(
      condition,
      branch(
        key,
        values.map((value) => equals('@' + key, value)),
      ),
    )
  }
  const root = backward(graph.clears[graph.schoolClear], condition, undefined, true).get(graph.roots.school) ?? 0
  const runs: HistoryGate[][] = []
  function visit(id: number, gates: HistoryGate[]) {
    if (id === 0) return
    if (id === 1) {
      // A reduced branch can omit an unconstrained key. Keep its domain
      // so an invalid answer or empty intersection still has no witness.
      runs.push(
        keys.map((key) => gates.find((g) => g.key === key) ?? { kind: 'history', key, accepts: domains.get(key)! }),
      )
      return
    }
    const { key, children } = table[id - 2]
    if (!key.startsWith('@')) return visit(children[0], gates)
    for (const child of new Set(children)) {
      const accepts = domains.get(key)!.filter((_, i) => children[i] === child)
      visit(child, [...gates, { kind: 'history', key: key.slice(1), accepts }])
    }
  }
  visit(root, [])
  return { keys, runs }
}

// Fix one input at a time, retaining a jointly reachable assignment.
function findWitnessAssignment(ctx: HistoryContext, end: string, condition: number, inputs: Iterable<string>) {
  const { domains, equals, and } = ctx.diagram
  const history: Record<string, Value> = {}
  for (const key of inputs) {
    for (const value of domains.get(key)!) {
      const next = and(condition, equals(key, value))
      if (!next || !isReachable(ctx, end, next)) continue
      history[key] = value
      condition = next
      break
    }
  }
  return history
}

// A reduced decision diagram represents sets of run histories. Each question
// has one branch per answer plus the unset branch. Sharing equal suffixes
// keeps independent menus from multiplying the number of runs.
export function historySets(graph: PlannerGraph) {
  const planner = createPathPlanner(graph)
  const diagram = historyDiagram(graph)
  const { table, nodes, equals, invert, matches, guards, backward, and, or, collectKeys, supportedBy, stats } = diagram
  const picked = (id: string) => equals(...nodes.get(id)!.pick!)
  const ctx: HistoryContext = {
    graph,
    planner,
    diagram,
    reach: new Map<string, number>(),
    analyzedWins: new Map<string, Map<string, number>>(),
    analyzedTargets: new Map<string, { visible: number; success: number }>(),
    projections: new Map<string, Projection[]>(),
    schoolEndReachable: undefined,
    schoolTransferKeyList: undefined,
  }
  return {
    schoolTransfers: () => computeSchoolTransfers(ctx),
    reachable: (end: string, condition: number) => isReachable(ctx, end, condition),
    witness: (end: string, condition: number, inputs: Iterable<string>) =>
      findWitnessAssignment(ctx, end, condition, inputs),
    equals,
    analyze: (menu: string, choice: string, target: string, progress: string[], school: Record<string, Value> = {}) =>
      analyzeTarget(ctx, menu, choice, target, progress, school),
    picked,
    invert,
    and,
    or,
    backward,
    matches,
    guards,
    depends: (set: number, key: string) => dependsInTable(table, set, key),
    collectKeys,
    supportedBy,
    project: (end: string, queryKeys: Iterable<string>, limits?: { maxKeys?: number; maxNodes?: number }) =>
      projectNode(ctx, end, queryKeys, limits),
    stats,
  }
}

export type HistorySets = ReturnType<typeof historySets>
