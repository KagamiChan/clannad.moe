import { allCounts, flagBit, forward, initialState, updates, type State } from './planner-transition.ts'
import { MAX_ORBS, countOrbs, plannerClearKey } from './progress-keys.ts'
import { prepare, type AnalysisResult, type Workspace } from './planner-analysis.ts'
import {
  addFact,
  blank,
  canonicalEvidence,
  mergeFacts,
  orbKey,
  type Facts,
  type Plan,
  type PlannerIndex,
  type RunHistory,
  type Visit,
} from './planner-index.ts'
import { collectEntries, createJoinValidator, type SchoolRunFn } from './planner-join.ts'
import { inspectPlan, type SolverRunner } from './planner-inspection.ts'
import type { Gate, HistoryGate, PlannerEdge } from './planner-types.ts'

export type SearchOptions = {
  workspace?: Workspace
  witness?: (visit: Visit) => void
  join?: (state: State) => boolean
  forbidden?: ReadonlySet<string>
  resumeRoutes?: Gate[][]
  feasibilityOnly?: boolean
}

export type SearchFn = (
  targetId: string,
  progress: readonly string[],
  history: RunHistory,
  replay: boolean,
  options?: SearchOptions,
) => Plan

type SearchFrame = { depth: number; low: number; reads: bigint; written: bigint; pre: bigint }
type FailureEntry = { keys: string[]; values: Set<string> }
type FailureMap = Map<string, Map<bigint, FailureEntry>>

function computeGoalFacts(routes?: Gate[][]): Facts | undefined {
  let goalFacts: Facts | undefined
  for (const route of routes ?? []) {
    const facts: Facts = new Map()
    for (const gate of route) addFact(facts, gate)
    if (!goalFacts) goalFacts = facts
    else mergeFacts(goalFacts, facts)
  }
  return goalFacts
}

function createFutureFacts(
  index: PlannerIndex,
  targetId: string,
  goalFacts: Facts | undefined,
  forbidden: ReadonlySet<string> | undefined,
  join: ((state: State) => boolean) | undefined,
  relevant: Map<string, bigint>,
  tail: Set<string>,
  factCache: Map<string, Facts | undefined>,
) {
  const { nodes, cycleFacts, canHaveHistory } = index
  // Backward necessary conditions let the forward search reject an
  // incompatible choice before replaying days of otherwise identical flow.
  // Keep small disjunctions intact through prefix joins. Once widened,
  // these are still necessary conditions, never a substitute for replay.
  const maxArms = 8
  const alternatives = new Map<Facts, Facts[]>()
  const computing = new Map<string, number>()
  return function futureFacts(id: string, parent?: { low: number }): Facts | undefined {
    if (forbidden?.has(id)) return
    if (id === targetId) return goalFacts ?? new Map()
    if (factCache.has(id)) return factCache.get(id)
    const ancestor = computing.get(id)
    if (ancestor !== undefined) {
      parent!.low = Math.min(parent!.low, ancestor)
      return
    }
    const depth = computing.size
    const frame = { low: Infinity }
    computing.set(id, depth)
    let merged: Facts | undefined
    const arms: Facts[] = []
    for (const edge of nodes.get(id)!.edges) {
      if (!relevant.has(edge.to) || (edge.unresolved && forbidden)) continue
      const next = futureFacts(edge.to, frame)
      if (!next) continue
      const child = nodes.get(edge.to)!
      branches: for (const arm of alternatives.get(next) ?? [next]) {
        const before = new Map(arm)
        if (!join || child.id !== targetId)
          for (const op of [...updates(child)].reverse()) {
            const key = op.kind === 'award' ? op.key : 'r:' + op.key
            const accepts = before.get(key)
            if (accepts && !accepts.has(op.value)) continue branches
            before.delete(key)
            const need = before.get(orbKey)
            if (op.kind === 'award' && need)
              before.set(
                orbKey,
                new Set(
                  allCounts
                    .filter((count) => need.has(String(count)) || need.has(String(op.counts[count])))
                    .map(String),
                ),
              )
          }
        for (const gate of [...(edge.gates ?? []), ...(child.gates ?? [])]) addFact(before, gate)
        const required: string[] = []
        for (const [key, values] of before) {
          if (!values.size) continue branches
          if (!key.startsWith('r:') || values.has(null)) continue
          const name = key.slice(2)
          if (!canHaveHistory(name, id)) continue branches
          if (join && tail.has(id) && nodes.get(name)?.seen && !nodes.get(name)?.menu) {
            for (const other of required) {
              if (!canHaveHistory(name, other) && !canHaveHistory(other, name)) continue branches
            }
            required.push(name)
          }
        }
        if (join && tail.has(id) && arms.length <= maxArms) arms.push(before)
        if (!merged) merged = new Map(before)
        else mergeFacts(merged, before)
      }
    }
    // A cut retry may establish any write in this component before
    // taking the exit. Keep all facts when the resume point breaks the loop.
    if (merged && frame.low <= depth) {
      for (const key of cycleFacts.get(id)!) merged.delete(key)
    }
    if (merged && arms.length > 1 && arms.length <= maxArms) alternatives.set(merged, arms)
    computing.delete(id)
    if (parent) parent.low = Math.min(parent.low, frame.low)
    if (frame.low >= depth) factCache.set(id, merged)
    return merged
  }
}

function isCompatible(
  index: PlannerIndex,
  available: bigint,
  keys: Set<string>,
  futureFacts: (id: string) => Facts | undefined,
  id: string,
  state: State,
  mode: 'strict' | 'history' | 'all',
  frame: SearchFrame,
) {
  const facts = futureFacts(id)
  if (!facts) return false
  for (const [key, values] of facts) {
    if (key.startsWith('r:') || key.startsWith('s:')) {
      const school = key.startsWith('s:')
      const name = key.slice(2)
      const recorded = (school ? state.school : state.current)[name]
      const value = recorded === undefined && !school && !(available & index.bit(name)) ? null : recorded
      if (value === undefined && (school || mode !== 'strict')) continue
      if (value === undefined || !values.has(value)) {
        if (!school) frame.reads |= index.bit(name)
        return false
      }
    } else if (mode !== 'all') {
      const value =
        key === orbKey
          ? String(state.orbs)
          : key.startsWith('clear:')
            ? state.clears & flagBit(Number(key.slice(6)))
              ? 'yes'
              : null
            : keys.has(key)
              ? 'yes'
              : null
      if (!values.has(value)) return false
    }
  }
  return true
}

function stateValues(keys: string[], state: State) {
  let result = ''
  for (const key of keys) result += '|' + (state.current[key] === undefined ? '?' : (state.current[key] ?? ''))
  return result
}

function visitCost(visit: Visit, orbs: number) {
  // A later clear can open a repeat branch. Lowering the initial
  // count is only a diagnostic of last resort.
  if (visit.allowed.every((n) => n < orbs)) return Infinity
  return visit.missing.length + Number(!visit.allowed.includes(orbs))
}

function prepend(visit: Visit, state: State, missing: Gate[]) {
  if (visit.state === state && !missing.length) return visit
  return { ...visit, state, missing: [...missing, ...visit.missing] }
}

function storeFailure(failures: FailureMap, base: string, mask: bigint, state: State, keysOf: (m: bigint) => string[]) {
  let group = failures.get(base)
  if (!group) group = new Map()
  failures.set(base, group)
  let entry = group.get(mask)
  if (!entry) {
    const keys = keysOf(mask)
    entry = { keys, values: new Set<string>() }
    group.set(mask, entry)
  }
  entry.values.add(stateValues(entry.keys, state))
}

function computeIdentity(
  id: string,
  state: State,
  join: ((state: State) => boolean) | undefined,
  goal: bigint,
  retryMask: bigint,
  live: bigint,
  relevant: Map<string, bigint>,
  frames: Map<string, string[]>,
  keysOf: (mask: bigint) => string[],
) {
  let identity = id
  const extra = join && goal & retryMask & live & ~relevant.get(id)!
  for (const key of extra ? keysOf(live & retryMask) : (frames.get(id) ?? [])) {
    if (state.current[key] != null) identity += '|' + key + '=' + state.current[key]
  }
  return identity
}

function collectCriticalChoices(
  path: Visit,
  mode: 'strict' | 'history' | 'all',
  leave: (edge: PlannerEdge, state: State, missing: Gate[], mode: 'strict' | 'history' | 'all') => State | undefined,
  solve: (id: string, previous: State) => Visit | undefined,
) {
  const choices: string[] = []
  for (let item: Visit | undefined = path; item; item = item.next) {
    if (!item.node.menu || !item.next?.node.pick) continue
    for (const edge of item.node.edges) {
      if (edge === item.edge) continue
      const state = leave(edge, item.state, [], mode)
      if (edge.unresolved || !state || !solve(edge.to, state)) choices.push(edge.to)
    }
  }
  return choices.join('|')
}

function selectRouteEntry(
  routes: Gate[][],
  entry: State,
  mode: 'strict' | 'history' | 'all',
  missing: Gate[],
  permits: (
    gates: Gate[] | undefined,
    state: State,
    missing: Gate[],
    mode: 'strict' | 'history' | 'all',
  ) => State | undefined,
  connected: (state: State) => boolean,
) {
  for (const route of routes) {
    const needs: Gate[] = []
    const result = permits(route, entry, needs, mode)
    if (!result || !connected(result)) continue
    missing.push(...needs)
    return result
  }
}

function updateBestBranch(
  result: Visit | undefined,
  branch: Visit,
  question: HistoryGate | undefined | false,
  mode: 'strict' | 'history' | 'all',
  orbs: number,
) {
  if (
    !result ||
    visitCost(branch, orbs) < visitCost(result, orbs) ||
    (visitCost(branch, orbs) === visitCost(result, orbs) && branch.missing.length < result.missing.length)
  ) {
    return branch
  }
  if (!question && mode === 'all' && JSON.stringify(result.missing) === JSON.stringify(branch.missing)) {
    // Different counter arms can jointly cover an entire interval.
    result.allowed = [...new Set([...result.allowed, ...branch.allowed])].sort((a, b) => a - b)
  }
  return result
}

function meetsLowerBound(
  futureFacts: (id: string) => Facts | undefined,
  id: string,
  state: State,
  orbs: number,
  result: Visit,
) {
  const facts = futureFacts(id)!
  const counts = facts.get(orbKey)
  const possible = allCounts.filter(
    (n) => state.orbOptions[n] !== -1 && (!counts || counts.has(String(state.orbOptions[n]))),
  )
  let bound = Number(!possible.includes(orbs))
  for (const [key, values] of facts) {
    if (key.startsWith('clear:') && !values.has(state.clears & flagBit(Number(key.slice(6))) ? 'yes' : null)) bound++
  }
  return visitCost(result, orbs) === bound && possible.every((n) => result.allowed.includes(n))
}

function resolveSchoolQuestion(
  index: PlannerIndex,
  schoolRun: SchoolRunFn,
  orbs: number,
  mode: 'strict' | 'history' | 'all',
  node: PlannerIndex['data']['nodes'][number],
  state: State,
  question: HistoryGate,
  branches: Visit[],
  result: Visit,
  criticalChoices: (path: Visit) => string,
): Visit | undefined {
  const { branchHistory } = index
  const common = result.allowed.filter((n) => branches.every((branch) => branch.allowed.includes(n)))
  const covered = node.edges.every((edge) => {
    if (branches.some((b) => b.edge === edge)) return true
    const gate = branchHistory(edge).find((g) => g.school && g.key === question.key)
    return gate && !schoolRun(state.school, { ...state.evidence, ['s:' + gate.key]: gate.accepts })
  })
  const equivalent =
    common.length > 0 &&
    covered &&
    branches.every(
      (branch) =>
        JSON.stringify(branch.missing) === JSON.stringify(result.missing) &&
        branch.allowed.includes(orbs) === result.allowed.includes(orbs),
    ) &&
    new Set(branches.map(criticalChoices)).size === 1
  if (equivalent) {
    result.allowed = common
    return result
  }
  if (mode === 'strict') return undefined
  const gate = branchHistory(result.edge!).find((g) => g.school && g.key === question.key)!
  return prepend(result, state, [gate])
}

type SolverContext = {
  index: PlannerIndex
  targetId: string
  start: string
  knownStart: boolean
  after: boolean
  available: bigint
  keys: Set<string>
  orbs: number
  routes: Gate[][] | undefined
  forbidden: ReadonlySet<string> | undefined
  join: ((state: State) => boolean) | undefined
  goal: bigint
  analysis: AnalysisResult
  signature: (id: string, state: State) => string
  baseKey: (id: string, state: State) => string
  valueOf: (gate: HistoryGate, state: State) => string | null | undefined
  futureFacts: (id: string) => Facts | undefined
  schoolRun: SchoolRunFn
  plausible: (state: State) => boolean
  connected: (state: State) => boolean
  step: () => number
}

function createSolver(ctx: SolverContext, mode: 'strict' | 'history' | 'all', skip?: string): SolverRunner {
  const { index, targetId, start, knownStart, after, available, keys, orbs, routes, forbidden, join, goal } = ctx
  const { analysis, signature, baseKey, valueOf, futureFacts, schoolRun, plausible, connected, step } = ctx
  const { nodes, reverse, writes, writtenAt, retryMask, bit, keysOf, gateMask, branchHistory } = index
  const { relevant, preferred, frames, inherited } = analysis
  const memo = new Map<string, Visit>()
  const failures: FailureMap = new Map()
  let inStack = new Map<string, SearchFrame>()
  let budget = Infinity
  let lastJoinCheck = 0
  let active: SearchFrame | undefined
  const { enter, leave, permits } = forward(keys, (gate, state) => {
    if (active && !gate.school) active.reads |= bit(gate.key)
    return valueOf(gate, state)
  })
  const successful = new Map<string, PlannerEdge[]>()

  function criticalChoices(path: Visit) {
    const stack = inStack
    const outer = active
    inStack = new Map()
    active = undefined
    try {
      return collectCriticalChoices(path, mode, leave, solve)
    } finally {
      inStack = stack
      active = outer
    }
  }

  function solve(id: string, previous: State): Visit | undefined {
    if (--budget < 0 || id === skip || forbidden?.has(id) || !relevant.has(id)) return
    const parent = active
    const depth = inStack.size
    const frame = { depth, low: depth, reads: 0n, written: 0n, pre: 0n }
    active = frame
    const result = explore(id, previous, frame)
    active = parent
    if (parent) {
      parent.low = Math.min(parent.low, frame.low)
      parent.reads |= frame.pre | (frame.reads & ~frame.written)
    }
    return result
  }

  function explore(id: string, previous: State, frame: SearchFrame): Visit | undefined {
    const searchSteps = step()
    const missing: Gate[] = []
    const node = nodes.get(id)!
    if (id === targetId && join) {
      if (!permits(routes![0], previous, [], 'strict') || !join(previous)) return
      return { node, state: previous, missing, allowed: allCounts }
    }
    const live = relevant.get(id)! | (join ? goal & (inherited.get(id) ?? 0n) : 0n)
    const written = live & writes.get(id)!
    let state = enter(node, previous, missing, mode, (key) => Boolean(written & bit(key)))
    if (!state) return
    frame.pre = frame.reads
    frame.reads = 0n
    frame.written = written
    if (id === targetId && routes) state = selectRouteEntry(routes, state, mode, missing, permits, connected)
    if (
      !state ||
      ((node.pick || id === start || mode !== 'strict') &&
        !isCompatible(index, available, keys, futureFacts, id, state, mode, frame))
    )
      return
    const joinFailed =
      id === targetId
        ? !connected(state)
        : !knownStart &&
          !after &&
          missing.length > 0 &&
          (!plausible(state) ||
            (searchSteps - lastJoinCheck >= 8192 && ((lastJoinCheck = searchSteps), !connected(state))))
    if (joinFailed) return
    if (id === targetId)
      return {
        node,
        state,
        missing,
        allowed: mode === 'all' ? allCounts.filter((n) => state.orbOptions[n] !== -1) : allCounts,
      }

    const base = (reverse.get(id)?.length ?? 0) > 1 ? baseKey(id, state) : undefined
    if (base)
      for (const [mask, entry] of failures.get(base) ?? []) {
        if (entry.values.has(stateValues(entry.keys, state))) {
          frame.reads |= mask
          return
        }
      }
    const identity = computeIdentity(id, state, join, goal, retryMask, live, relevant, frames, keysOf)
    const ancestor = inStack.get(identity)
    if (ancestor) {
      const progress = live & retryMask & (knownStart ? writtenAt.get(id)! : -1n)
      frame.low = ancestor.depth
      ancestor.reads |= progress
      frame.reads |= progress
      return
    }
    const key = base && !join ? signature(id, state) : undefined
    const cached = key && memo.get(key)
    if (cached) {
      frame.reads |= live
      return prepend(cached, state, missing)
    }
    inStack.set(identity, frame)
    let result: Visit | undefined
    const question =
      after &&
      node.edges
        .flatMap(branchHistory)
        .find((g) => g.school && state.school[g.key] === undefined && !state.evidence['s:' + g.key])
    const branches: Visit[] = []
    const edges =
      mode === 'strict' && node.menu
        ? ((budget === Infinity ? undefined : successful.get(id)) ?? preferred.get(id) ?? node.edges)
        : node.edges
    for (const edge of edges) {
      if (!relevant.has(edge.to) || (edge.unresolved && forbidden)) continue
      const edgeMissing: Gate[] = []
      const gate = question && branchHistory(edge).find((g) => g.school && g.key === question.key)
      const before = gate ? { ...state, evidence: { ...state.evidence, ['s:' + gate.key]: gate.accepts } } : state
      const nextState = leave(edge, before, edgeMissing, mode)
      if (
        !nextState ||
        (!knownStart &&
          !after &&
          edgeMissing.length &&
          (!plausible(nextState) ||
            (searchSteps - lastJoinCheck >= 8192 && ((lastJoinCheck = searchSteps), !connected(nextState)))))
      )
        continue
      const next = solve(edge.to, nextState)
      if (!next) continue
      const branch = {
        node,
        state,
        next,
        edge,
        missing: edgeMissing.length ? [...edgeMissing, ...next.missing] : next.missing,
        allowed: next.allowed,
      }
      if (mode === 'strict' && !after && node.menu && edge !== edges[0]) {
        successful.set(id, [edge, ...node.edges.filter((other) => other !== edge)])
      }
      if (question) branches.push(branch)
      result = updateBestBranch(result, branch, question, mode, orbs)
      if (join || (!question && !visitCost(result, orbs))) break
      if (!question && mode === 'history') {
        const needed = gateMask(result.missing)
        if (!node.menu || !edges.some((e) => relevant.has(e.to) && (relevant.get(e.to)! & needed) !== needed)) break
      }
      if (
        !question &&
        mode === 'all' &&
        edges.length > 1 &&
        edge !== edges.at(-1) &&
        meetsLowerBound(futureFacts, id, state, orbs, result)
      )
        break
    }
    if (question && result && !join) {
      result = resolveSchoolQuestion(
        index,
        schoolRun,
        orbs,
        mode,
        node,
        state,
        question,
        branches,
        result,
        criticalChoices,
      )
    }
    inStack.delete(identity)
    if (budget >= 0 && base) {
      if (result && key) memo.set(key, result)
      if (!result && frame.low >= frame.depth) {
        storeFailure(failures, base, frame.reads & (knownStart ? writtenAt.get(id)! : -1n), state, keysOf)
      }
    }
    return result ? prepend(result, state, missing) : undefined
  }

  return Object.assign(
    (id: string, state: State, limit = Infinity) => {
      budget = limit
      const result = solve(id, state)
      return { result, limited: budget < 0 }
    },
    { criticalChoices },
  )
}

function buildBlockers(candidate: Visit, orbs: number): Gate[] {
  const blockers = [
    ...new Map(
      candidate.missing.map((gate) => [
        gate.kind === 'history' ? (gate.school ? 's:' : 'r:') + gate.key : JSON.stringify(gate),
        gate,
      ]),
    ).values(),
  ]
  const allowed = candidate.allowed
  if (!allowed.includes(orbs)) {
    const minimum = allowed[0]
    const nearest = allowed.reduce((best, count) => (Math.abs(count - orbs) < Math.abs(best - orbs) ? count : best))
    const maximum = allowed[allowed.length - 1]
    const requirement =
      allowed.length === MAX_ORBS - minimum + 1
        ? { minimum }
        : minimum === 0 && allowed.length === maximum + 1
          ? { maximum }
          : { exact: nearest }
    blockers.unshift({ kind: 'progress', matches: true, requirement: { kind: 'orbs', ...requirement } })
  }
  return blockers
}

function buildInitialCurrent(
  index: PlannerIndex,
  history: RunHistory,
  start: string,
  knownStart: boolean,
  after: boolean,
  projection: (id: string) => string[],
) {
  const { data, nodes, dominates, sectionOf } = index
  const current = knownStart
    ? {}
    : Object.fromEntries(
        Object.entries(history.current ?? {}).filter(([key]) => !after || sectionOf(key) === sectionOf(start)),
      )
  if (!knownStart)
    for (const key of projection(start)) {
      if (
        key !== start &&
        current[key] === undefined &&
        nodes.get(key)?.seen &&
        !nodes.get(key)?.menu &&
        dominates(after ? data.roots.after : data.roots.school, key, start)
      ) {
        current[key] = key
      }
    }
  return current
}

function createStateKeyBuilders(
  knownStart: boolean,
  after: boolean,
  projection: (id: string) => string[],
  getInitial: () => State,
) {
  // School answers and progress keys are fixed for this solver instance.
  const evidenceKeys = new WeakMap<State['evidence'], string>()
  const evidenceKey = (evidence: State['evidence']) => {
    let cached = evidenceKeys.get(evidence)
    if (cached === undefined) {
      cached = JSON.stringify(canonicalEvidence(evidence))
      evidenceKeys.set(evidence, cached)
    }
    return cached
  }
  const baseKey = (id: string, state: State) => {
    const initial = getInitial()
    let result = id + '|' + state.orbs + '|' + state.clears + '|' + state.checked
    if (!knownStart) result += '|' + initial.orbs + '|' + initial.clears
    if (!knownStart || after) result += evidenceKey(state.evidence)
    if (state.orbOptions !== allCounts) result += ':' + state.orbOptions.join(',')
    return result
  }
  const signature = (id: string, state: State) => {
    let result = baseKey(id, state)
    for (const key of projection(id)) {
      const value = state.current[key]
      result += '|' + (value === undefined && !knownStart ? '?' : (value ?? ''))
    }
    return result
  }
  return { baseKey, signature }
}

function prepareSearchSetup(
  index: PlannerIndex,
  targetId: string,
  progress: readonly string[],
  history: RunHistory,
  replay: boolean,
  forbidden: ReadonlySet<string> | undefined,
  resumeRoutes: Gate[][] | undefined,
  join: ((state: State) => boolean) | undefined,
) {
  const { data, nodes, reverse, targets, bit, prefixMask, gateMask, sectionOf } = index
  const target = forbidden ? undefined : targets.get(targetId)
  if (!forbidden && !target && !nodes.get(targetId)?.sideTarget) return { early: blank('unavailable') }
  const orbs = countOrbs(progress)
  const keys = new Set(progress)
  let simulated = false
  if (replay) {
    // Some first endings can only be entered through their award card.
    // Simulate just that first award, retaining repeat-route flags such as 43.
    const parents = reverse.get(targetId)
    const node = nodes.get(targetId)
    const awardNode = node?.award ? node : parents?.length === 1 ? nodes.get(parents[0]) : undefined
    const flag = awardNode?.award?.flag
    if (
      flag !== undefined &&
      awardNode?.gates?.some((gate) => gate.kind === 'clear' && gate.flag === flag && !gate.matches)
    ) {
      simulated = keys.delete(plannerClearKey(flag))
    }
  }
  if (!replay && target?.eventKey && keys.has(target.eventKey)) return { early: blank('collected') }
  const clears = Object.keys(data.clears).reduce(
    (bits, flag) => (keys.has(plannerClearKey(Number(flag))) ? bits | flagBit(Number(flag)) : bits),
    0n,
  )
  if (!replay && target?.kind === 'orb' && target.flag !== undefined && clears & flagBit(target.flag)) {
    return { early: blank('collected') }
  }
  const after = sectionOf(targetId) === sectionOf(data.roots.after)
  const start = history.start ?? (after ? data.roots.after : data.roots.school)
  if (after) {
    const unlock =
      nodes
        .get(data.roots.after)
        ?.gates?.filter((gate) => gate.kind === 'clear' && gate.matches && !(clears & flagBit(gate.flag))) ?? []
    if (unlock.length) return { early: blank('blocked', unlock) }
  }
  const routes = resumeRoutes ?? target?.routes
  const goalFacts = computeGoalFacts(routes)
  const knownStart = start === data.roots.school || start === data.roots.after
  const goal = gateMask(routes?.flat())
  if (join && goal & ~prefixMask(targetId)) {
    for (const gate of routes![0]) {
      if (
        gate.kind === 'history' &&
        !gate.school &&
        !gate.accepts.includes(null) &&
        !(prefixMask(targetId) & bit(gate.key))
      )
        return { early: blank('unavailable') }
    }
  }
  return { orbs, keys, simulated, clears, after, start, routes, goalFacts, knownStart, goal }
}

function runSearch(
  index: PlannerIndex,
  schoolRun: SchoolRunFn,
  self: SearchFn,
  targetId: string,
  progress: readonly string[],
  history: RunHistory,
  replay: boolean,
  { forbidden, resumeRoutes, feasibilityOnly, join, workspace = new Map(), witness }: SearchOptions = {},
): Plan {
  const setup = prepareSearchSetup(index, targetId, progress, history, replay, forbidden, resumeRoutes, join)
  if ('early' in setup) return setup.early!
  const { orbs, keys, simulated, clears, after, start, routes, goalFacts, knownStart, goal } = setup
  const { writtenAt, bit, prefixMask, keysOf } = index

  const cacheKey = JSON.stringify([targetId, knownStart, !!join])
  let analysis = workspace.get(cacheKey)
  if (!analysis) {
    analysis = prepare(index, targetId, knownStart, after, join ? 0n : goal, !!join)
    workspace.set(cacheKey, analysis)
  }
  const { relevant, projected, caches, tail } = analysis
  function projection(id: string) {
    let result = projected.get(id)
    if (!result) {
      result = keysOf((relevant.get(id) ?? 0n) & (knownStart ? writtenAt.get(id)! : -1n))
      projected.set(id, result)
    }
    return result
  }
  // Scope join fact caches to the current prefix query so distinct suffix
  // evidence combinations do not accumulate unbounded maps in analysis.caches.
  let factCache: Map<string, Facts | undefined>
  if (join) {
    factCache = new Map<string, Facts | undefined>()
  } else {
    const existing = caches.get('')
    if (existing) {
      factCache = existing
    } else {
      factCache = new Map<string, Facts | undefined>()
      caches.set('', factCache)
    }
  }
  const futureFacts = createFutureFacts(index, targetId, goalFacts, forbidden, join, relevant, tail, factCache)
  const available = knownStart ? 0n : prefixMask(start)
  function valueOf(gate: HistoryGate, state: State) {
    const recorded = (gate.school ? state.school : state.current)[gate.key]
    return recorded === undefined && !gate.school && !(available & bit(gate.key)) ? null : recorded
  }
  const { enter, leave, permits } = forward(keys, valueOf)
  const school = history.school ?? {}
  const current = buildInitialCurrent(index, history, start, knownStart, after, projection)
  let initial = initialState(orbs, clears, current, school)
  let searchSteps = 0

  const { baseKey, signature } = createStateKeyBuilders(knownStart, after, projection, () => initial)
  const joinValidator = createJoinValidator({
    index,
    start,
    knownStart,
    after,
    available,
    current,
    keys,
    workspace,
    getInitial: () => initial,
    getSearchSteps: () => searchSteps,
    futureFacts,
    schoolRun,
    runSearch: self,
  })
  const { plausible, connected } = joinValidator

  const solverCtx: SolverContext = {
    index,
    targetId,
    start,
    knownStart,
    after,
    available,
    keys,
    orbs,
    routes,
    forbidden,
    join,
    goal,
    analysis,
    signature,
    baseKey,
    valueOf,
    futureFacts,
    schoolRun,
    plausible,
    connected,
    step: () => ++searchSteps,
  }
  const solver = (mode: 'strict' | 'history' | 'all', skip?: string) => createSolver(solverCtx, mode, skip)
  const candidates = collectEntries(index, relevant, start, knownStart, after, initial, enter, permits)
  const solve = solver('strict')
  const withHistory = solver('history')
  function run(mode: 'strict' | 'history' | 'all') {
    const attempt = mode === 'strict' ? solve : mode === 'history' ? withHistory : solver(mode)
    for (initial of candidates) {
      const result = attempt(start, initial).result
      if (result) return result
    }
  }
  if (!knownStart && (!relevant.has(start) || !candidates.length)) return blank('unavailable')
  const first = run('strict')
  if (first) witness?.(first)
  if (forbidden) return blank(first ? 'reachable' : 'unavailable')
  if (first && feasibilityOnly) {
    for (let visit: Visit | undefined = first; visit; visit = visit.next) {
      if (visit.edge?.unresolved) return blank('conditional')
    }
    return blank('reachable')
  }
  if (!first) {
    if (
      !knownStart &&
      !candidates.some((entry) => {
        initial = entry
        return connected(entry)
      })
    )
      return blank('unavailable')
    const candidate = run('history') ?? run('all')
    if (!candidate) return blank('unavailable')
    const blockers = buildBlockers(candidate, orbs)
    return blank('blocked', blockers)
  }

  return inspectPlan(
    {
      index,
      targetId,
      start,
      initial,
      knownStart,
      after,
      replay,
      simulated,
      keys,
      history,
      school,
      relevant,
      solve,
      withHistory,
      createSolver: solver,
      signature,
      leave,
      valueOf,
    },
    first,
  )
}

export function createSearch(index: PlannerIndex, schoolRun: SchoolRunFn): SearchFn {
  const search: SearchFn = (targetId, progress, history, replay, options) =>
    runSearch(index, schoolRun, search, targetId, progress, history, replay, options)
  return search
}
