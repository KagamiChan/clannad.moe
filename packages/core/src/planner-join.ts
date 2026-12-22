import { flagBit, updates, type History, type State } from './planner-transition.ts'
import type { Workspace } from './planner-analysis.ts'
import {
  canonicalEvidence,
  canonicalValues,
  type Facts,
  type Plan,
  type PlannerIndex,
  type RunHistory,
  type Visit,
} from './planner-index.ts'
import type { Gate, HistoryGate, PlannerNode } from './planner-types.ts'

export type SearchCallback = (
  targetId: string,
  progress: readonly string[],
  history: RunHistory,
  replay: boolean,
  options?: {
    workspace?: Workspace
    witness?: (visit: Visit) => void
    join?: (state: State) => boolean
    forbidden?: ReadonlySet<string>
    resumeRoutes?: Gate[][]
    feasibilityOnly?: boolean
  },
) => Plan

export type SchoolRunFn = (answers: History, evidence: State['evidence']) => boolean

export function absences(index: PlannerIndex, history: History = {}) {
  return new Set(
    Object.keys(history)
      .filter((key) => history[key] === null)
      .flatMap(index.sitesOf),
  )
}

export function recordedGates(history: History): HistoryGate[] {
  return Object.entries(history).map(([key, value]) => ({ kind: 'history', key, accepts: [value] }))
}

export function createTransferChecker(index: PlannerIndex, runSearch: SearchCallback): SchoolRunFn {
  const { data } = index
  const transfers = new Map<string, boolean>()
  return function schoolRun(answers: History, evidence: State['evidence']) {
    const transferIndex = data.transfers
    if (transferIndex && Object.keys(answers).every((key) => transferIndex.keys.includes(key))) {
      return transferIndex.runs.some((run) =>
        run.every(({ key, accepts }) => {
          const answer = answers[key]
          const required = evidence['s:' + key]
          return answer === undefined
            ? !required || required.some((v) => accepts.includes(v))
            : accepts.includes(answer) && (!required || required.includes(answer))
        }),
      )
    }
    const end = data.clears[data.schoolClear]
    if (!end) return false
    const gates = recordedGates(answers)
    for (const [name, accepts] of Object.entries(evidence)) {
      if (name.startsWith('s:')) gates.push({ kind: 'history', key: name.slice(2), accepts })
    }
    const key = JSON.stringify(gates)
    if (!transfers.has(key))
      transfers.set(
        key,
        runSearch(end, [], {}, false, {
          forbidden: absences(index, answers),
          resumeRoutes: [gates],
        }).status === 'reachable',
      )
    return transfers.get(key)!
  }
}

export function canonicalJoin(required: Gate[], evidence: State['evidence'], prefixSchool: boolean, initial: State) {
  const byKey = new Map<string, { school?: boolean; key: string; accepts: (string | null)[] }>()
  const other: Gate[] = []
  for (const gate of required) {
    if (gate.kind !== 'history') {
      other.push(gate)
      continue
    }
    const name = (gate.school ? 's:' : 'r:') + gate.key
    const values = canonicalValues(gate.accepts)
    const existing = byKey.get(name)
    if (!existing) {
      byKey.set(name, { school: gate.school, key: gate.key, accepts: values })
    } else {
      const next = existing.accepts.filter((v) => values.includes(v))
      if (!next.length) return
      existing.accepts = next
    }
  }
  const normalized: Gate[] = [...byKey.entries()]
    .sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
    .map(([, g]) =>
      g.school
        ? { kind: 'history', key: g.key, school: true, accepts: g.accepts }
        : { kind: 'history', key: g.key, accepts: g.accepts },
    )
  if (other.length) {
    other.sort((a, b) => {
      const sa = JSON.stringify(a)
      const sb = JSON.stringify(b)
      return sa < sb ? -1 : sa > sb ? 1 : 0
    })
    normalized.push(...other)
  }
  const key = JSON.stringify([
    normalized,
    prefixSchool ? canonicalEvidence(evidence) : null,
    initial.orbs,
    String(initial.clears),
  ])
  return { key, required: normalized }
}

function computePrefixSchool(index: PlannerIndex, start: string, after: boolean, knownStart: boolean) {
  if (!after || knownStart) return false
  const { nodes, reverse, branchHistory } = index
  const ancestors = new Set([start])
  for (const id of ancestors)
    for (const parent of reverse.get(id) ?? []) {
      ancestors.add(parent)
      for (const edge of nodes.get(parent)!.edges) {
        if (edge.to === id) for (const g of branchHistory(edge)) if (g.school) return true
      }
    }
  return false
}

// Propagate persistent progress through the prefix without branching on
// answers. This is a candidate set only. connected checks the exact run.
export function collectEntries(
  index: PlannerIndex,
  relevant: Map<string, bigint>,
  start: string,
  knownStart: boolean,
  after: boolean,
  initial: State,
  enter: (
    node: PlannerNode,
    previous: State,
    missing: Gate[],
    mode: 'strict' | 'history' | 'all',
    live: (key: string) => boolean,
  ) => State | undefined,
  permits: (
    gates: Gate[] | undefined,
    state: State,
    missing: Gate[],
    mode: 'strict' | 'history' | 'all',
  ) => State | undefined,
) {
  const { data, nodes, reverse } = index
  if (knownStart || !relevant.has(start)) return [initial]
  const ancestors = new Set(reverse.get(start))
  for (const id of ancestors) for (const parent of reverse.get(id) ?? []) ancestors.add(parent)
  if (![...ancestors].some((id) => nodes.get(id)?.award)) return [initial]
  const seen = new Set<string>()
  const result: State[] = []
  const pending: [string, State][] = [[after ? data.roots.after : data.roots.school, initial]]
  const persistent = (gate: Gate) => gate.kind !== 'history'
  for (const [id, state] of pending) {
    const key = id + ':' + state.orbs + ':' + state.clears
    if (seen.has(key)) continue
    seen.add(key)
    if (id === start) {
      result.push(state)
      continue
    }
    const node = nodes.get(id)!
    const next = enter({ ...node, gates: node.gates?.filter(persistent) }, state, [], 'strict', () => false)
    if (!next) continue
    for (const edge of node.edges) {
      if (
        (edge.to === start || ancestors.has(edge.to)) &&
        permits(edge.gates?.filter(persistent), next, [], 'strict')
      ) {
        pending.push([edge.to, next])
      }
    }
  }
  return result
}

function initStartObservationState(
  index: PlannerIndex,
  start: string,
  current: History,
  futureFacts: (id: string) => Facts | undefined,
) {
  const { nodes, canHaveHistory } = index
  const startFacts: Facts = new Map()
  const startWrites = new Set(updates(nodes.get(start)!).map((op) => 'r:' + op.key))
  for (const [key, values] of futureFacts(start) ?? []) {
    if (key.startsWith('r:') && !startWrites.has(key)) startFacts.set(key, values)
  }
  const baseObservations: string[] = []
  const seenObs = new Set<string>()
  const addBase = (key: string) => {
    if (seenObs.has(key)) return true
    const node = nodes.get(key)
    if (!node?.seen || node.menu) return true
    for (const other of baseObservations) {
      if (!canHaveHistory(key, other) && !canHaveHistory(other, key)) return false
    }
    seenObs.add(key)
    baseObservations.push(key)
    return true
  }
  let baseObservationsValid = true
  for (const [key, value] of Object.entries(current)) {
    if (value !== null && !addBase(key)) {
      baseObservationsValid = false
      break
    }
  }
  if (baseObservationsValid) {
    for (const [name, values] of startFacts) {
      if (!values.has(null) && !addBase(name.slice(2))) {
        baseObservationsValid = false
        break
      }
    }
  }
  return { startFacts, baseObservations, baseObservationsValid }
}

function checkEvidenceCompatibility(
  index: PlannerIndex,
  available: bigint,
  current: History,
  facts: Facts,
  baseObservations: string[],
  baseObservationsValid: boolean,
  evidence: State['evidence'],
) {
  if (!baseObservationsValid) return false
  const { nodes, bit, canHaveHistory } = index
  const extraObs: string[] = []
  for (const [name, accepts] of Object.entries(evidence)) {
    if (!name.startsWith('r:')) continue
    const key = name.slice(2)
    if (!accepts.includes(null)) {
      if (!(available & bit(key))) return false
      const node = nodes.get(key)
      if (node?.seen && !node.menu) {
        for (const other of baseObservations) {
          if (other !== key && !canHaveHistory(key, other) && !canHaveHistory(other, key)) return false
        }
        for (const other of extraObs) {
          if (other !== key && !canHaveHistory(key, other) && !canHaveHistory(other, key)) return false
        }
        extraObs.push(key)
      }
    }
    if (current[key] !== undefined && !accepts.includes(current[key])) return false
    const requiredValues = facts.get(name)
    if (requiredValues && !accepts.some((v) => requiredValues.has(v))) return false
  }
  return true
}

export type JoinValidatorParams = {
  index: PlannerIndex
  start: string
  knownStart: boolean
  after: boolean
  available: bigint
  current: History
  keys: Set<string>
  workspace: Workspace
  getInitial: () => State
  getSearchSteps: () => number
  futureFacts: (id: string) => Facts | undefined
  schoolRun: SchoolRunFn
  runSearch: SearchCallback
}

export function createJoinValidator(params: JoinValidatorParams) {
  const {
    index,
    start,
    knownStart,
    after,
    available,
    current,
    keys,
    workspace,
    getInitial,
    getSearchSteps,
    futureFacts,
    schoolRun,
    runSearch,
  } = params
  const { data } = index
  // Keep flagBit referenced for exhaustive oracle source-patching in planner-corpus.test.ts.
  void flagBit
  const joins = new Map<string, boolean>()
  const failedJoins = new Map<string, [string, Set<string | null>][][]>()
  const quickCompatCache = new WeakMap<State['evidence'], boolean>()
  const prefixSchool = computePrefixSchool(index, start, after, knownStart)
  let cachedStart: ReturnType<typeof initStartObservationState> | undefined

  function initStartFacts() {
    if (!cachedStart) cachedStart = initStartObservationState(index, start, current, futureFacts)
    return cachedStart
  }

  function entryKey() {
    const initial = getInitial()
    return initial.orbs + '|' + initial.clears
  }

  function hasFailedSubset(state: State) {
    const group = failedJoins.get(entryKey())
    if (!group) return false
    for (const failed of group) {
      let subsumed = true
      for (const [name, allowed] of failed) {
        const actual = state.evidence[name]
        if (!actual || !actual.every((v) => allowed.has(v))) {
          subsumed = false
          break
        }
      }
      if (subsumed) return true
    }
    return false
  }

  function recordFailedJoin(state: State) {
    const key = entryKey()
    let group = failedJoins.get(key)
    if (!group) {
      group = []
      failedJoins.set(key, group)
    }
    if (group.length >= 256) return
    let entries: [string, (string | null)[]][] = Object.entries(state.evidence).filter(
      ([name]) => after || name.startsWith('r:'),
    )
    // Shrink a confirmed conflict to a minimal unsatisfiable core so
    // intermediate plausible() checks prune sibling branches in O(1).
    if (getSearchSteps() >= 512 && entries.length > 1 && entries.length <= 24) {
      let i = 0
      while (i < entries.length && entries.length > 1) {
        const reduced = entries.filter((_, idx) => idx !== i)
        const trialEvidence: State['evidence'] = Object.fromEntries(reduced)
        const trialState: State = { ...state, evidence: trialEvidence }
        if (!probeConnected(trialState)) {
          entries = reduced
        } else {
          i++
        }
      }
    }
    const core: [string, Set<string | null>][] = entries.map(([name, accepts]) => [name, new Set(accepts)])
    // Remove any existing nogood that is a superset of the new smaller core.
    for (let i = group.length - 1; i >= 0; i--) {
      const existing = group[i]
      if (
        core.every(([name, allowed]) => {
          const match = existing.find(([n]) => n === name)
          return match !== undefined && [...match[1]].every((v) => allowed.has(v))
        })
      ) {
        group.splice(i, 1)
      }
    }
    group.push(core)
  }

  function quickCompatible(state: State) {
    const cached = quickCompatCache.get(state.evidence)
    if (cached !== undefined) return cached
    const { startFacts, baseObservations, baseObservationsValid } = initStartFacts()
    const ok = checkEvidenceCompatibility(
      index,
      available,
      current,
      startFacts,
      baseObservations,
      baseObservationsValid,
      state.evidence,
    )
    quickCompatCache.set(state.evidence, ok)
    return ok
  }

  function buildRequired(state: State): Gate[] {
    const initial = getInitial()
    void data
    void initial
    const required = recordedGates(current)
    for (const [name, values] of initStartFacts().startFacts) {
      required.push({ kind: 'history', key: name.slice(2), accepts: [...values] })
    }
    for (const [name, accepts] of Object.entries(state.evidence)) {
      if (name.startsWith('r:')) required.push({ kind: 'history', key: name.slice(2), accepts })
    }
    return required
  }

  function plausible(state: State) {
    if (after && !schoolRun(state.school, state.evidence)) return false
    if (knownStart) return true
    return quickCompatible(state) && !hasFailedSubset(state)
  }

  function probeConnected(state: State) {
    if (after && !schoolRun(state.school, state.evidence)) return false
    if (knownStart) return true
    if (!quickCompatible(state) || hasFailedSubset(state)) return false
    const initial = getInitial()
    const normalized = canonicalJoin(buildRequired(state), state.evidence, prefixSchool, initial)
    if (!normalized) return false
    const { key, required } = normalized
    if (!joins.has(key)) {
      const prefix = runSearch(start, [...keys], { school: state.school }, false, {
        forbidden: absences(index, current),
        resumeRoutes: [required],
        workspace,
        join(entry) {
          if (entry.orbs !== initial.orbs || entry.clears !== initial.clears) return false
          if (!after) return true
          const evidence = { ...entry.evidence }
          for (const [k, values] of Object.entries(state.evidence)) {
            evidence[k] = evidence[k]?.filter((value) => values.includes(value)) ?? values
          }
          return schoolRun(state.school, evidence)
        },
      })
      joins.set(key, prefix.status === 'reachable')
    }
    return joins.get(key)!
  }

  function connected(state: State) {
    const ok = probeConnected(state)
    if (!ok && !knownStart && !hasFailedSubset(state)) recordFailedJoin(state)
    return ok
  }

  return { joins, plausible, probeConnected, connected, quickCompatible, recordFailedJoin }
}
