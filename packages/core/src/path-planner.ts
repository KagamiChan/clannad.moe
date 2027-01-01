import { historyMasks } from './history-sets.ts'
import {
  allCounts,
  flagBit,
  forward,
  guard,
  initialState,
  updates,
  type State,
  type History,
} from './planner-transition.ts'
import { rankChoices, type Ranking } from './planner-ranking.ts'
import { countOrbs, MAX_ORBS, plannerClearKey } from './progress-keys.ts'
import type {
  BypassStatus,
  ForkAlternative,
  PersistentGate,
  Gate,
  HistoryGate,
  PathOverlay,
  PlannerGraph,
  PlannerEdge,
  PlannerNode,
  SavePath,
  SavePoint,
} from './planner-types.ts'

export type RunHistory = {
  start?: string
  current?: History
  school?: History
}

export function checkpointAnswers(
  nodes: ReadonlyMap<string, PlannerNode>,
  path: readonly string[],
  visit: number,
  current: History,
  checkpoint: State,
  tests: SavePoint['tests'],
  read: (gate: HistoryGate, state: State) => string | null | undefined,
  passes: (gate: Gate, state: State) => boolean,
) {
  // Search prunes writes dead for the selected goal. Restore them
  // before either arm writes, including visits with a single option.
  const answers = { ...current }
  for (let i = 0; i < visit; i++)
    for (const op of updates(nodes.get(path[i])!)) if (op.kind !== 'award') answers[op.key] = op.value
  const state = { ...checkpoint, current: answers }
  const wins = [false, true]
  for (const { gate, yes, no } of tests) {
    // Missing resume evidence is not a known skip.
    const unknown = gate.kind === 'history' && read(gate, state) === undefined
    wins.push(unknown ? wins[yes] && wins[no] : wins[passes(gate, state) ? yes : no])
  }
  return { answers, wins }
}

export function matchesSavePrefix(path: SavePath, visits: { has(choice: string): boolean }) {
  const seen = (choice: string) => visits.has(choice)
  return path.prior.every(seen) && (!path.alternatives.length || path.alternatives.some((group) => group.every(seen)))
}

export type ChoiceStep = {
  variable?: boolean
  visit: number
  fork?: { target: string; alternatives: ForkAlternative[]; current?: History }
  menu: string
  choice: string
  date?: string
  kind: 'critical' | 'recommended' | 'free'
  conditional: BypassStatus
  free: string[]
  unresolvedAlternatives: boolean
  traps: string[]
}

export function isKeyChoice(step: ChoiceStep) {
  return step.kind !== 'free'
}

export type Plan = {
  status: 'reachable' | 'conditional' | 'blocked' | 'unavailable' | 'collected'
  missing: Gate[]
  inferred?: [question: string, answer: string][]
  path: string[]
  choices: ChoiceStep[]
  conditions: {
    node: string
    branch: string
    basis: NonNullable<PlannerEdge['basis']> | 'eventOutcome'
    skipped?: string[]
    prior?: boolean
    modeled?: true
    date?: string
  }[]
  checks?: { at: number; gate: HistoryGate }[]
  overlay?: PathOverlay
}

type Visit = { node: PlannerNode; state: State; next?: Visit; edge?: PlannerEdge; missing: Gate[]; allowed: number[] }
type Facts = Map<string, Set<string | null>>
const orbKey = 'orbs'
function restrict(facts: Facts, key: string, allowed: (string | null)[]) {
  const existing = facts.get(key)
  facts.set(key, new Set(existing ? allowed.filter((value) => existing.has(value)) : allowed))
}

function mergeFacts(merged: Facts, branch: Facts) {
  for (const [key, values] of merged) {
    const other = branch.get(key)
    if (!other) merged.delete(key)
    else merged.set(key, new Set([...values, ...other]))
  }
}

function addFact(facts: Facts, gate: Gate) {
  const { key, accepts } = guard(gate)
  restrict(facts, gate.kind === 'history' ? (gate.school ? 's:' : 'r:') + key : key, accepts)
}

function compareValue(a: string | null, b: string | null) {
  return a === b ? 0 : a === null ? -1 : b === null ? 1 : a < b ? -1 : 1
}

function canonicalValues(values: readonly (string | null)[]) {
  return [...new Set(values)].sort(compareValue)
}

function canonicalEvidence(evidence: State['evidence']) {
  return Object.keys(evidence)
    .sort()
    .map((name) => [name, canonicalValues(evidence[name])] as const)
}

type PathPlannerTestOptions = {
  disablePruning?: boolean
  disableMemo?: boolean
  disableWitnessCache?: boolean
  disableRecoveryWorkspace?: boolean
  bypassProbeLimit?: number
  limitedConditional?: 'unknown' | boolean
  exposeJoinPersistentGates?: boolean
  failFastKnownStart?: boolean
  replayCacheHits?: boolean
  unreachableThreshold?: number
  unreachable?: (
    target: string,
    skip: string | undefined,
    id: string,
    state: State,
    events: Set<string>,
    routes: Gate[][] | undefined,
    forbidden: ReadonlySet<string> | undefined,
    after: boolean,
  ) => boolean
  faultIgnoreStackLow?: boolean
  faultObservationOnlyRetry?: boolean
  faultDropGuardReads?: boolean
  onRunMode?: (mode: 'strict' | 'history' | 'all') => void
  onRewind?: (info: { key: string; accepts: (string | null)[]; retained: History }) => void
  onResolveStep?: (maxCaches: number) => void
  onJoinMiss?: () => void
  onJoinsSize?: (size: number) => void
}

export function createPathPlanner(data: PlannerGraph, ranking: Ranking = 'normal', hooks?: PathPlannerTestOptions) {
  const nodes = new Map(data.nodes.map((node) => [node.id, node]))
  const reverse = new Map<string, string[]>()
  for (const node of data.nodes)
    for (const edge of node.edges) {
      const parents = reverse.get(edge.to) ?? []
      parents.push(node.id)
      reverse.set(edge.to, parents)
    }
  const schoolReachable = new Set<string>()
  for (const node of data.nodes) {
    if (
      node.gates?.some((g) => g.kind === 'history' && g.school) ||
      node.edges.some((e) => e.gates?.some((g) => g.kind === 'history' && g.school))
    ) {
      schoolReachable.add(node.id)
    }
  }
  for (const id of schoolReachable) {
    for (const parent of reverse.get(id) ?? []) schoolReachable.add(parent)
  }

  const sites = new Map<string, string[]>()
  const aliases = new Map<string, Map<string, string>>()
  for (const { id, pick } of data.nodes) {
    if (!pick) continue
    const [key, answer] = pick
    for (const site of reverse.get(id) ?? []) {
      if (!nodes.get(site)!.menu) continue
      const occurrences = sites.get(key) ?? []
      if (!occurrences.includes(site)) occurrences.push(site)
      sites.set(key, occurrences)
      const choices = aliases.get(site) ?? new Map<string, string>()
      choices.set(answer, id)
      aliases.set(site, choices)
    }
  }
  const sitesOf = (key: string) => sites.get(key) ?? [key]
  const siteChoice = (site: string, answer: string) => aliases.get(site)?.get(answer) ?? answer
  function ancestorsOf(id: string) {
    const ancestors = new Set([id])
    for (const member of ancestors) for (const parent of reverse.get(member) ?? []) ancestors.add(parent)
    return ancestors
  }
  function activeSites(key: string, prefix: Set<string>) {
    const possible = sitesOf(key).filter((site) => prefix.has(site))
    return possible.length ? possible : sitesOf(key)
  }
  function activeSite(key: string, start?: string) {
    if (!start || sitesOf(key).length < 2) return key
    const possible = activeSites(key, ancestorsOf(start))
    return possible.length === 1 ? possible[0] : key
  }

  const cycleFacts = new Map<string, Set<string>>()
  // Kosaraju's two passes order the graph of strongly connected components.
  // Inside a retry loop there is no strict order without a concrete visit.
  function indexComponents() {
    const seen = new Set<string>()
    const finished: string[] = []
    function visit(id: string) {
      if (seen.has(id)) return
      seen.add(id)
      for (const to of nodes
        .get(id)!
        .edges.map((edge) => edge.to)
        .sort()
        .reverse())
        visit(to)
      finished.push(id)
    }
    for (const id of [...nodes.keys()].sort()) visit(id)
    const order = new Map<string, number>()
    for (const id of finished.reverse()) {
      if (order.has(id)) continue
      const component = new Set([id])
      for (const member of component)
        for (const parent of reverse.get(member) ?? []) {
          if (!order.has(parent)) component.add(parent)
        }
      if (component.size > 1 || nodes.get(id)!.edges.some((edge) => edge.to === id)) {
        const facts = new Set<string>()
        for (const member of component)
          for (const op of updates(nodes.get(member)!)) {
            if (op.kind === 'award') {
              facts.add(op.key)
              facts.add(orbKey)
            } else facts.add('r:' + op.key)
          }
        for (const member of component) cycleFacts.set(member, facts)
      }
      for (const member of [...component].sort()) order.set(member, order.size)
    }
    return order
  }

  const order = indexComponents()
  const playOrder = () => new Map(order)

  // A skipped menu is meaningful only where the script models a fallback.
  function branchHistory(edge: PlannerEdge) {
    return [...(edge.gates ?? []), ...(nodes.get(edge.to)?.gates ?? [])].filter(
      (gate): gate is HistoryGate => gate.kind === 'history',
    )
  }
  const { bits, written: writtenAt, canHaveHistory } = historyMasks(data)
  function bit(key: string) {
    if (!bits.has(key)) {
      bits.set(key, 1n << BigInt(bits.size))
      names.set(bits.get(key)!, key)
    }
    return bits.get(key)!
  }
  const names = new Map([...bits].map(([key, value]) => [value, key]))
  let retryMask = 0n
  const writes = new Map<string, bigint>()
  for (const node of data.nodes) {
    let mask = 0n
    for (const op of updates(node))
      if (op.kind !== 'award') {
        mask |= bit(op.key)
        if (hooks?.faultObservationOnlyRetry ? op.key === op.value : cycleFacts.has(node.id)) retryMask |= bit(op.key)
      }
    writes.set(node.id, mask)
  }
  // A resume joins at first entry. Writes reachable only by going
  // through the resume card cannot supply history for that entry.
  const prefixMasks = new Map<string, bigint>()
  function prefixMask(start: string) {
    if (!cycleFacts.has(start)) return writtenAt.get(start)!
    if (!prefixMasks.has(start)) {
      const pending = new Set(Object.values(data.roots))
      let mask = 0n
      for (const id of pending) {
        if (id === start || !nodes.has(id)) continue
        mask |= writes.get(id)!
        for (const edge of nodes.get(id)!.edges) pending.add(edge.to)
      }
      prefixMasks.set(start, mask & writtenAt.get(start)!)
    }
    return prefixMasks.get(start)!
  }
  function keysOf(mask: bigint) {
    const keys: string[] = []
    for (let rest = mask; rest; rest &= rest - 1n) keys.push(names.get(rest & -rest)!)
    return keys
  }
  function gateMask(gates?: Gate[]) {
    let mask = 0n
    for (const gate of gates ?? []) if (gate.kind === 'history' && !gate.school) mask |= bit(gate.key)
    return mask
  }
  // An observation dominating the resume card is already known. A merge
  // reachable without that observation still needs the player's history.
  function dominates(root: string, key: string, start: string) {
    const pending = new Set([start])
    for (const id of pending) {
      if (id === key) continue
      if (id === root) return false
      for (const parent of reverse.get(id) ?? []) pending.add(parent)
    }
    return pending.has(key)
  }
  const targets = new Map(data.targets.map((target) => [target.id, target]))
  const sectionOf = (id: string) => data.sections[nodes.get(id)?.section ?? -1]
  const blank = (status: Plan['status'], missing: Gate[] = []): Plan => ({
    status,
    missing,
    path: [],
    choices: [],
    conditions: [],
  })

  // Report unmet catalog prerequisites separately from any goal search.
  function requirements(progress: string[], school: History = {}) {
    const keys = new Set(progress)
    const missing = new Map<string, PersistentGate[]>()
    const earlier = new Map<string, { question: string; choices: string[]; school?: boolean }[]>()
    const excluded = new Set<string>()
    const full = countOrbs(progress) === MAX_ORBS
    const requirements = full ? { ...data.saveRequirements, ...data.fullOrbRequirements } : data.saveRequirements
    for (const [id, gates] of Object.entries(requirements ?? {})) {
      missing.set(
        id,
        gates.filter((g): g is PersistentGate => {
          const { key, accepts } = guard(g)
          if (g.kind === 'history') {
            const inherited = g.school ? school[key] : undefined
            if (inherited !== undefined) {
              if (!accepts.includes(inherited)) excluded.add(id)
              return false
            }
            const choices = accepts.filter((c) => c !== null)
            if (choices.length) {
              const requirements = earlier.get(id) ?? []
              requirements.push({ question: key, choices, school: g.school })
              earlier.set(id, requirements)
            }
            return false
          }
          return !accepts.includes(key === 'orbs' ? String(countOrbs(progress)) : keys.has(key) ? 'yes' : null)
        }),
      )
    }
    const unlock = nodes.get(data.roots.after)?.gates ?? []
    const done = unlock.filter((g) => g.kind === 'clear' && keys.has(plannerClearKey(g.flag))).length
    return { required: requirements, missing, earlier, excluded, locked: done < unlock.length ? done : undefined }
  }

  function plan(targetId: string, progress: readonly string[], history: RunHistory = {}, replay = false): Plan {
    return resolve(targetId, progress, history, replay, false)
  }

  // Feasibility queries omit checklist and overlay construction.
  function resume(target: string, progress: string[], history: RunHistory): Pick<Plan, 'status' | 'missing'> {
    return resolve(target, progress, history, false, true)
  }

  function feasible(targetId: string, progress: readonly string[], history: RunHistory = {}, replay = false): boolean {
    const result = resolve(targetId, progress, history, replay, true, true)
    return result.status !== 'unavailable' && result.missing.every((gate) => gate.kind === 'history')
  }

  function collected(target: PlannerGraph['targets'][number] | undefined, keys: Set<string>) {
    return (
      (target?.eventKey && keys.has(target.eventKey)) ||
      (target?.kind === 'orb' && target.flag !== undefined && keys.has(plannerClearKey(target.flag)))
    )
  }

  // Infer only facts forced by the prefix, never by the desired outcome.
  // Keep inferred answers local so changing the start cannot carry them over.
  function resolve(
    target: string,
    progress: readonly string[],
    history: RunHistory,
    replay: boolean,
    feasibilityOnly: boolean,
    historyOnly = false,
  ) {
    const workspace = new Map<string, ReturnType<typeof prepare>>()
    const inferred: NonNullable<Plan['inferred']> = []
    for (;;) {
      const result = search(target, progress, history, replay, { workspace, feasibilityOnly, historyOnly })
      if (hooks?.onResolveStep) {
        let maxCaches = 0
        for (const a of workspace.values()) maxCaches = Math.max(maxCaches, a.caches.size)
        hooks.onResolveStep(maxCaches)
      }
      if (inferred.length && !feasibilityOnly && result.status !== 'unavailable') result.inferred = inferred
      if (!history.start || result.status !== 'blocked' || !result.missing.every((g) => g.kind === 'history'))
        return result
      let changed = false
      for (const gate of result.missing) {
        if (gate.kind !== 'history') continue
        const scope = gate.school ? 'school' : 'current'
        if (history[scope]?.[gate.key] !== undefined) continue
        let only: string | null | undefined
        for (const answer of [...(data.questions[gate.key] ?? [gate.key]), null]) {
          if (!canRecordHistory(gate, answer, history.start, progress, history, workspace)) continue
          if (only !== undefined) {
            only = undefined
            break
          }
          only = answer
        }
        if (only === undefined) continue
        // A unique prefix can prove a choice without asking the player.
        // Keep that prerequisite visible separately from recorded answers.
        if (!gate.school && only !== null && data.questions[gate.key]) inferred.push([gate.key, only])
        history = { ...history, [scope]: { ...history[scope], [gate.key]: only } }
        changed = true
      }
      if (!changed) return result
    }
  }

  const transfers = new Map<string, boolean>()
  function absences(history: History = {}) {
    return new Set(
      Object.keys(history)
        .filter((key) => history[key] === null)
        .flatMap(sitesOf),
    )
  }
  function recordedGates(history: History): HistoryGate[] {
    return Object.entries(history).map(([key, value]) => ({ kind: 'history', key, accepts: [value] }))
  }
  function schoolRun(answers: History, evidence: State['evidence']) {
    const index = data.transfers
    if (index && Object.keys(answers).every((key) => index.keys.includes(key))) {
      return index.runs.some((run) =>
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
        search(end, [], {}, false, {
          forbidden: absences(answers),
          resumeRoutes: [gates],
        }).status === 'reachable',
      )
    return transfers.get(key)!
  }

  type Workspace = Map<string, ReturnType<typeof prepare>>
  function prepare(targetId: string, knownStart: boolean, after: boolean, goal: bigint, join: boolean) {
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

  function search(
    targetId: string,
    progress: readonly string[],
    history: RunHistory,
    replay: boolean,
    {
      forbidden,
      resumeRoutes,
      feasibilityOnly,
      historyOnly,
      join,
      workspace = new Map(),
      witness,
    }: {
      workspace?: Workspace
      witness?: (visit: Visit) => void
      join?: (state: State) => boolean
      forbidden?: ReadonlySet<string>
      resumeRoutes?: Gate[][]
      feasibilityOnly?: boolean
      historyOnly?: boolean
    } = {},
  ): Plan {
    const target = forbidden ? undefined : targets.get(targetId)
    if (!forbidden && !target && !nodes.get(targetId)?.sideTarget) return blank('unavailable')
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
    if (!replay && collected(target, keys)) return blank('collected')
    const clears = Object.keys(data.clears).reduce(
      (bits, flag) => (keys.has(plannerClearKey(Number(flag))) ? bits | flagBit(Number(flag)) : bits),
      0n,
    )
    const after = sectionOf(targetId) === sectionOf(data.roots.after)
    const start = history.start ?? (after ? data.roots.after : data.roots.school)
    if (after) {
      const unlock =
        nodes
          .get(data.roots.after)
          ?.gates?.filter((gate) => gate.kind === 'clear' && gate.matches && !(clears & flagBit(gate.flag))) ?? []
      if (unlock.length) return blank('blocked', unlock)
    }

    // Composite goals constrain only the requested outcome. Other paths
    // through its chart card retain the ordinary script continuations.
    const routes = resumeRoutes ?? target?.routes
    let goalFacts: Facts | undefined
    for (const route of routes ?? []) {
      const facts: Facts = new Map()
      for (const gate of route) addFact(facts, gate)
      if (!goalFacts) goalFacts = facts
      else mergeFacts(goalFacts, facts)
    }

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
          return blank('unavailable')
      }
    }
    const index = JSON.stringify([targetId, knownStart, !!join])
    let analysis = workspace.get(index)
    if (!analysis) {
      analysis = prepare(targetId, knownStart, after, join ? 0n : goal, !!join)
      workspace.set(index, analysis)
    }
    const { relevant, preferred, projected, frames, inherited, caches, tail } = analysis
    function projection(id: string) {
      let keys = projected.get(id)
      if (!keys) {
        keys = keysOf((relevant.get(id) ?? 0n) & (knownStart ? writtenAt.get(id)! : -1n))
        projected.set(id, keys)
      }
      return keys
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
    // Backward necessary conditions let the forward search reject an
    // incompatible choice before replaying days of otherwise identical flow.
    // Keep small disjunctions intact through prefix joins. Once widened,
    // these are still necessary conditions, never a substitute for replay.
    const maxArms = 8
    const alternatives = new Map<Facts, Facts[]>()
    const computing = new Map<string, number>()
    function futureFacts(id: string, parent?: { low: number }): Facts | undefined {
      if (hooks?.disablePruning) return new Map()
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

    const available = knownStart ? 0n : prefixMask(start)
    function valueOf(gate: HistoryGate, state: State) {
      const recorded = (gate.school ? state.school : state.current)[gate.key]
      return recorded === undefined && !gate.school && !(available & bit(gate.key)) ? null : recorded
    }

    function compatible(id: string, state: State, mode: 'strict' | 'history' | 'all', frame: SearchFrame) {
      const facts = futureFacts(id)
      if (!facts) return false
      for (const [key, values] of facts) {
        if (key.startsWith('r:') || key.startsWith('s:')) {
          const school = key.startsWith('s:')
          const name = key.slice(2)
          const recorded = (school ? state.school : state.current)[name]
          const value = recorded === undefined && !school && !(available & bit(name)) ? null : recorded
          if (value === undefined && (school || mode !== 'strict')) continue
          if (value === undefined || !values.has(value)) {
            if (!school) frame.reads |= bit(name)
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

    const { enter, leave, permits } = forward(keys, valueOf)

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
    const historyKeys = new WeakMap<History, string>()
    const historyKey = (history: History) => {
      let cached = historyKeys.get(history)
      if (cached === undefined) {
        const names = Object.keys(history)
        if (!names.length) {
          cached = ''
        } else {
          names.sort()
          let out = ''
          for (const name of names) {
            const value = history[name]
            if (value === undefined) continue
            out += '\0' + name + (value === null ? '!' : '=' + value)
          }
          cached = out
        }
        historyKeys.set(history, cached)
      }
      return cached
    }
    const baseKey = (id: string, state: State) => {
      let result = id + '|' + state.orbs + '|' + state.clears + '|' + state.checked
      if (!knownStart) result += '|' + initial.orbs + '|' + initial.clears
      if (!knownStart || after || state.evidence !== initial.evidence) result += evidenceKey(state.evidence)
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

    function cost(visit: Visit) {
      // A later clear can open a repeat branch. Lowering the initial
      // count is only a diagnostic of last resort.
      if (visit.allowed.every((n) => n < orbs)) return Infinity
      return visit.missing.length + Number(!visit.allowed.includes(orbs))
    }
    function prepend(visit: Visit, state: State, missing: Gate[]) {
      if (visit.state === state && !missing.length) return visit
      return { ...visit, state, missing: [...missing, ...visit.missing] }
    }

    type SearchFrame = { depth: number; low: number; reads: bigint; written: bigint; pre: bigint }
    function solver(mode: 'strict' | 'history' | 'all', skip?: string) {
      const memo = new Map<string, Visit>()
      const failures = new Map<string, Map<bigint, { keys: string[]; values: Set<string> }>>()
      let inStack = new Map<string, SearchFrame>()
      let budget = Infinity
      let replaying = false
      let work = 0
      const replayCache = hooks?.replayCacheHits ? new Map<string, Visit | undefined>() : undefined
      function fullStateKey(id: string, state: State) {
        let key =
          id +
          '|' +
          state.orbs +
          '|' +
          state.clears +
          '|' +
          state.checked +
          (!knownStart ? '|' + initial.orbs + '|' + initial.clears : '') +
          '|' +
          (state.orbOptions === allCounts ? '' : state.orbOptions.join(',')) +
          '|' +
          evidenceKey(state.evidence) +
          '|c:' +
          historyKey(state.current) +
          '|s:' +
          historyKey(state.school)
        const scc = cycleFacts.get(id)
        if (scc && inStack.size) {
          const stack: string[] = []
          for (const frameKey of inStack.keys()) {
            const sep = frameKey.indexOf('|')
            const frameNode = sep === -1 ? frameKey : frameKey.slice(0, sep)
            if (cycleFacts.get(frameNode) === scc) stack.push(frameKey)
          }
          if (stack.length) key += '|k:' + stack.sort().join('\0')
        }
        return key
      }
      function uncachedVisit(id: string, previous: State) {
        const remaining = budget
        const outerActive = active
        replaying = true
        budget = Infinity
        active = undefined
        const verified = solve(id, previous)
        active = outerActive
        budget = remaining
        replaying = false
        return verified
      }
      let lastJoinCheck = 0
      let active: SearchFrame | undefined
      const { enter, leave, permits } = forward(keys, (gate, state) => {
        if (!hooks?.faultDropGuardReads && active && !gate.school) active.reads |= bit(gate.key)
        return valueOf(gate, state)
      })
      function values(keys: string[], state: State) {
        let result = ''
        for (const key of keys) result += '|' + (state.current[key] === undefined ? '?' : (state.current[key] ?? ''))
        return result
      }
      const successful = new Map<string, PlannerEdge[]>()
      // Compare only decisions that can actually prevent the target. Optional
      // menus on one arm need not exist on the other arm.
      const firstMenu = (path: Visit): Visit | undefined => {
        for (let item: Visit | undefined = path; item; item = item.next) {
          if (item.node.menu && item.next?.node.pick) return item
        }
        return undefined
      }
      const menuKey = (head: Visit | undefined): string => {
        if (!head) return ''
        let out = ''
        for (let item: Visit | undefined = head; item; item = item.next) {
          if (!item.node.menu || !item.next?.node.pick) continue
          out += item.node.id + '>' + item.edge!.to + '@' + signature(item.node.id, item.state) + ';'
        }
        return out
      }
      function criticalChoices(path: Visit) {
        const stack = inStack
        const outer = active
        inStack = new Map()
        active = undefined
        try {
          return inspectChoices(path)
        } finally {
          inStack = stack
          active = outer
        }
      }
      function inspectChoices(path: Visit) {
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
      function solve(id: string, previous: State): Visit | undefined {
        if (--budget < 0 || id === skip || forbidden?.has(id) || !relevant.has(id)) return
        const replayKey = replaying && replayCache ? fullStateKey(id, previous) : undefined
        if (replayKey !== undefined && replayCache!.has(replayKey)) return replayCache!.get(replayKey)
        const parent = active
        const depth = inStack.size
        const frame = { depth, low: depth, reads: 0n, written: 0n, pre: 0n }
        active = frame
        if (
          hooks?.unreachable &&
          (!hooks.replayCacheHits || (replaying && ++work > (hooks.unreachableThreshold ?? 1000))) &&
          id !== targetId &&
          knownStart &&
          mode === 'strict' &&
          hooks.unreachable(targetId, skip, id, previous, keys, routes, forbidden, after)
        ) {
          active = parent
          if (replayKey !== undefined) replayCache!.set(replayKey, undefined)
          return
        }
        const result = explore(id, previous, frame)
        active = parent
        if (parent) {
          parent.low = Math.min(parent.low, frame.low)
          parent.reads |= frame.pre | (frame.reads & ~frame.written)
        }
        if (replayKey !== undefined) replayCache!.set(replayKey, result)
        return result
      }
      function explore(id: string, previous: State, frame: SearchFrame): Visit | undefined {
        searchSteps++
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
        // Gates run before the write. Only later reads can be killed.
        frame.pre = frame.reads
        frame.reads = 0n
        frame.written = written
        if (id === targetId && routes) {
          const entry = state
          state = undefined
          for (const route of routes) {
            const needs: Gate[] = []
            const result = permits(route, entry, needs, mode)
            if (!result || !connected(result)) continue
            state = result
            missing.push(...needs)
            break
          }
        }
        if (!state || ((node.pick || id === start || mode !== 'strict') && !compatible(id, state, mode, frame))) return
        if (
          id === targetId
            ? !connected(state)
            : !knownStart &&
              !after &&
              missing.length &&
              (!plausible(state) ||
                (searchSteps - lastJoinCheck >= 8192 && ((lastJoinCheck = searchSteps), !connected(state))))
        )
          return
        if (id === targetId)
          return {
            node,
            state,
            missing,
            allowed: mode === 'all' ? allCounts.filter((n) => state.orbOptions[n] !== -1) : allCounts,
          }

        const base = !replaying && (reverse.get(id)?.length ?? 0) > 1 ? baseKey(id, state) : undefined
        if (base)
          for (const [mask, entry] of failures.get(base) ?? []) {
            if (entry.values.has(values(entry.keys, state))) {
              frame.reads |= mask
              return hooks?.replayCacheHits ? uncachedVisit(id, previous) : undefined
            }
          }
        // A retry can change both an observation and an ordinary answer.
        let identity = id
        const extra = join && goal & retryMask & live & ~relevant.get(id)!
        for (const key of extra ? keysOf(live & retryMask) : (frames.get(id) ?? [])) {
          if (state.current[key] != null) identity += '|' + key + '=' + state.current[key]
        }
        const ancestor = inStack.get(identity)
        if (ancestor) {
          const progress = live & retryMask & (knownStart ? writtenAt.get(id)! : -1n)
          frame.low = ancestor.depth
          // Keep the header identity even if the loop body overwrote it.
          if (!hooks?.faultObservationOnlyRetry) {
            ancestor.reads |= progress
            frame.reads |= progress
          }
          return
        }
        const key = base && !join ? signature(id, state) : undefined
        const cached = key && memo.get(key)
        if (cached) {
          frame.reads |= live
          return hooks?.replayCacheHits ? uncachedVisit(id, previous) : prepend(cached, state, missing)
        }
        inStack.set(identity, frame)
        let result: Visit | undefined
        const question =
          after &&
          node.edges
            .flatMap(branchHistory)
            .find((g) => g.school && state.school[g.key] === undefined && !state.evidence['s:' + g.key])
        const branches: Visit[] = []
        const solvedByDest = question ? new Map<string, { state: State; next: Visit | undefined }>() : undefined
        const edges =
          mode === 'strict' && node.menu
            ? ((budget === Infinity ? undefined : successful.get(id)) ?? preferred.get(id) ?? node.edges)
            : node.edges
        for (const edge of edges) {
          if (!relevant.has(edge.to) || (edge.unresolved && forbidden)) continue
          const edgeMissing: Gate[] = []
          const schoolGates = question
            ? branchHistory(edge).filter(
                (g) => g.school && state.school[g.key] === undefined && !state.evidence['s:' + g.key],
              )
            : []
          const before = schoolGates.length
            ? {
                ...state,
                evidence: {
                  ...state.evidence,
                  ...Object.fromEntries(schoolGates.map((g) => ['s:' + g.key, g.accepts])),
                },
              }
            : state
          let nextState = leave(edge, before, edgeMissing, mode)
          if (
            !nextState ||
            (!knownStart &&
              !after &&
              edgeMissing.length &&
              (!plausible(nextState) ||
                (searchSteps - lastJoinCheck >= 8192 && ((lastJoinCheck = searchSteps), !connected(nextState)))))
          )
            continue
          if (knownStart && !join && schoolGates.length && !schoolReachable.has(edge.to)) {
            if (!schoolRun(nextState.school, nextState.evidence)) continue
            // Drop only the temporary assumptions when leave added no further evidence.
            if (nextState.evidence === before.evidence) nextState = { ...nextState, evidence: state.evidence }
          }
          const prevSolved = solvedByDest?.get(edge.to)
          const sameNextState =
            prevSolved &&
            prevSolved.state.orbs === nextState.orbs &&
            prevSolved.state.clears === nextState.clears &&
            prevSolved.state.checked === nextState.checked &&
            prevSolved.state.current === nextState.current &&
            prevSolved.state.evidence === nextState.evidence &&
            prevSolved.state.orbOptions === nextState.orbOptions
          const next = sameNextState ? prevSolved.next : solve(edge.to, nextState)
          if (solvedByDest && !prevSolved) solvedByDest.set(edge.to, { state: nextState, next })
          if (!next) continue
          const branch = {
            node,
            state,
            next,
            edge,
            missing: edgeMissing.length ? [...edgeMissing, ...next.missing] : next.missing,
            allowed: next.allowed,
          }
          // Reuse a successful detour when the first option failed, but always
          // replay its gates against the new history.
          if (mode === 'strict' && !after && node.menu && edge !== edges[0]) {
            successful.set(id, [edge, ...node.edges.filter((other) => other !== edge)])
          }
          if (question) branches.push(branch)
          if (
            !result ||
            cost(branch) < cost(result) ||
            (cost(branch) === cost(result) && branch.missing.length < result.missing.length)
          ) {
            result = branch
          } else if (!question && mode === 'all' && JSON.stringify(result.missing) === JSON.stringify(branch.missing)) {
            // Different counter arms can jointly cover an entire interval.
            result.allowed = [...new Set([...result.allowed, ...branch.allowed])].sort((a, b) => a - b)
          }
          // A later menu option may bypass history used only by an optional detour.
          if (join || (!question && !cost(result))) break
          if (!question && mode === 'history') {
            const needed = gateMask(result.missing)
            if (!node.menu || !edges.some((e) => relevant.has(e.to) && (relevant.get(e.to)! & needed) !== needed)) break
          }
          // Stop once the solution meets the necessary conditions' lower
          // bound and covers every initial count that can still succeed.
          if (!question && mode === 'all' && edges.length > 1 && edge !== edges.at(-1)) {
            const facts = futureFacts(id)!
            const counts = facts.get(orbKey)
            const possible = allCounts.filter(
              (n) => state.orbOptions[n] !== -1 && (!counts || counts.has(String(state.orbOptions[n]))),
            )
            let bound = Number(!possible.includes(orbs))
            for (const [key, values] of facts) {
              if (key.startsWith('clear:') && !values.has(state.clears & flagBit(Number(key.slice(6))) ? 'yes' : null))
                bound++
            }
            if (cost(result) === bound && possible.every((n) => result!.allowed.includes(n))) break
          }
        }
        if (question && result && !join) {
          const common = result.allowed.filter((n) => branches.every((branch) => branch.allowed.includes(n)))
          const covered = node.edges.every((edge) => {
            if (branches.some((b) => b.edge === edge)) return true
            const history = branchHistory(edge)
            if (
              history.some(
                (g) => g.school && state.school[g.key] !== undefined && !g.accepts.includes(state.school[g.key]),
              )
            )
              return true
            const gates = history.filter(
              (g) => g.school && state.school[g.key] === undefined && !state.evidence['s:' + g.key],
            )
            return (
              gates.length > 0 &&
              !schoolRun(state.school, {
                ...state.evidence,
                ...Object.fromEntries(gates.map((g) => ['s:' + g.key, g.accepts])),
              })
            )
          })
          const sameCriticalChoices = () => {
            const heads = branches.map(firstMenu)
            if (heads.every((h) => h === heads[0])) return true
            const keys = heads.map(menuKey)
            if (keys.every((k) => k === keys[0])) return true
            const seen = new Map<string, string>()
            let first: string | undefined
            for (let i = 0; i < branches.length; i++) {
              const head = heads[i]
              const key = keys[i]
              let sig = seen.get(key)
              if (sig === undefined) {
                sig = head ? criticalChoices(head) : ''
                seen.set(key, sig)
              }
              if (first === undefined) first = sig
              else if (sig !== first) return false
            }
            return true
          }
          const equivalent =
            common.length > 0 &&
            covered &&
            branches.every(
              (branch) =>
                JSON.stringify(branch.missing) === JSON.stringify(result!.missing) &&
                branch.allowed.includes(orbs) === result!.allowed.includes(orbs),
            ) &&
            sameCriticalChoices()
          if (equivalent) {
            result.allowed = common
          } else {
            if (mode === 'strict') result = undefined
            else {
              const gates = branchHistory(result.edge!).filter(
                (g) => g.school && state.school[g.key] === undefined && !state.evidence['s:' + g.key],
              )
              result = prepend(result, state, gates)
            }
          }
        }
        inStack.delete(identity)
        if (!hooks?.disableMemo && budget >= 0 && base) {
          if (result && key) memo.set(key, result)
          if (!result && (hooks?.faultIgnoreStackLow || frame.low >= frame.depth)) {
            // A back edge above this frame makes the proof stack-relative.
            let group = failures.get(base)
            if (!group) group = new Map()
            failures.set(base, group)
            const mask = frame.reads & (knownStart ? writtenAt.get(id)! : -1n)
            let entry = group.get(mask)
            if (!entry) {
              const keys = keysOf(mask)
              entry = { keys, values: new Set<string>() }
              group.set(mask, entry)
            }
            entry.values.add(values(entry.keys, state))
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
        {
          criticalChoices,
          sameCriticalChoices(a: Visit, b: Visit) {
            const headA = firstMenu(a)
            const headB = firstMenu(b)
            if (headA === headB) return true
            if (menuKey(headA) === menuKey(headB)) return true
            return criticalChoices(a) === criticalChoices(b)
          },
        },
      )
    }
    const school = history.school ?? {}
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
    let initial = initialState(orbs, clears, current, school)
    // Validate the whole conjunction, including facts no longer live in
    // the suffix. The join is immediately before the resume node's entry.
    const joins = new Map<string, boolean>()
    const failedJoins = new Map<string, [string, Set<string | null>][][]>()
    const quickCompatCache = new WeakMap<State['evidence'], boolean>()
    let searchSteps = 0
    let startFacts: Facts | undefined
    let baseObservations: string[] | undefined
    let baseObservationsValid = true
    function initStartFacts() {
      if (startFacts) return startFacts
      startFacts = new Map()
      const startWrites = new Set(updates(nodes.get(start)!).map((op) => 'r:' + op.key))
      for (const [key, values] of futureFacts(start) ?? []) {
        if (key.startsWith('r:') && !startWrites.has(key)) startFacts.set(key, values)
      }
      baseObservations = []
      const seenObs = new Set<string>()
      const addBase = (key: string) => {
        if (seenObs.has(key)) return true
        const node = nodes.get(key)
        if (!node?.seen || node.menu) return true
        for (const other of baseObservations!) {
          if (!canHaveHistory(key, other) && !canHaveHistory(other, key)) return false
        }
        seenObs.add(key)
        baseObservations!.push(key)
        return true
      }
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
      return startFacts
    }
    function entryKey() {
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
      if (searchSteps >= 512 && entries.length > 1 && entries.length <= 24) {
        let i = 0
        while (i < entries.length && entries.length > 1) {
          const reduced = entries.filter((_, index) => index !== i)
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
    function canonicalJoin(required: Gate[], evidence: State['evidence']) {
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
    function quickCompatible(state: State) {
      const cached = quickCompatCache.get(state.evidence)
      if (cached !== undefined) return cached
      const facts = initStartFacts()
      let ok = baseObservationsValid
      if (ok) {
        const extraObs: string[] = []
        for (const [name, accepts] of Object.entries(state.evidence)) {
          if (!name.startsWith('r:')) continue
          const key = name.slice(2)
          if (!accepts.includes(null)) {
            if (!(available & bit(key))) {
              ok = false
              break
            }
            const node = nodes.get(key)
            if (node?.seen && !node.menu) {
              for (const other of baseObservations!) {
                if (other !== key && !canHaveHistory(key, other) && !canHaveHistory(other, key)) {
                  ok = false
                  break
                }
              }
              if (!ok) break
              for (const other of extraObs) {
                if (other !== key && !canHaveHistory(key, other) && !canHaveHistory(other, key)) {
                  ok = false
                  break
                }
              }
              if (!ok) break
              extraObs.push(key)
            }
          }
          if (current[key] !== undefined && !accepts.includes(current[key])) {
            ok = false
            break
          }
          const requiredValues = facts.get(name)
          if (requiredValues && !accepts.some((v) => requiredValues.has(v))) {
            ok = false
            break
          }
        }
      }
      quickCompatCache.set(state.evidence, ok)
      return ok
    }
    function buildRequired(state: State): Gate[] {
      const required: Gate[] = recordedGates(current)
      if (hooks?.exposeJoinPersistentGates) {
        required.push({ kind: 'progress', matches: true, requirement: { kind: 'orbs', exact: initial.orbs } })
        for (const flag of Object.keys(data.clears).map(Number)) {
          required.push({ kind: 'clear', flag, matches: Boolean(initial.clears & flagBit(flag)) })
        }
      }
      for (const [name, values] of initStartFacts()) {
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
    // Suffix evidence is already checked above the join. Only a prefix
    // with school gates can further constrain the transferred answers.
    let prefixSchool = false
    if (after && !knownStart) {
      const ancestors = new Set([start])
      for (const id of ancestors)
        for (const parent of reverse.get(id) ?? []) {
          ancestors.add(parent)
          for (const edge of nodes.get(parent)!.edges) {
            if (edge.to === id) for (const g of branchHistory(edge)) if (g.school) prefixSchool = true
          }
        }
    }
    function probeConnected(state: State) {
      if (after && !schoolRun(state.school, state.evidence)) return false
      if (knownStart) return true
      if (!quickCompatible(state) || hasFailedSubset(state)) return false
      const normalized = canonicalJoin(buildRequired(state), state.evidence)
      if (!normalized) return false
      const { key, required } = normalized
      if (!joins.has(key)) {
        hooks?.onJoinMiss?.()
        const prefix = search(start, [...keys], { school: state.school }, false, {
          forbidden: absences(current),
          resumeRoutes: [required],
          workspace,
          join(entry) {
            if (entry.orbs !== initial.orbs || entry.clears !== initial.clears) return false
            if (!after) return true
            const evidence = { ...entry.evidence }
            for (const [key, values] of Object.entries(state.evidence)) {
              evidence[key] = evidence[key]?.filter((value) => values.includes(value)) ?? values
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

    // Propagate persistent progress through the prefix without branching on
    // answers. This is a candidate set only. connected checks the exact run.
    function entries() {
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
    const candidates = entries()
    function run(mode: 'strict' | 'history' | 'all') {
      hooks?.onRunMode?.(mode)
      const attempt = mode === 'strict' ? solve : mode === 'history' ? withHistory : solver(mode)
      for (initial of candidates) {
        const result = attempt(start, initial).result
        if (result) return result
      }
    }
    const solve = solver('strict')
    const withHistory = solver('history')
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
    if (!first && hooks?.failFastKnownStart && knownStart) return blank('unavailable')
    if (!first) {
      if (
        !knownStart &&
        !candidates.some((entry) => {
          initial = entry
          return connected(entry)
        })
      )
        return blank('unavailable')
      const candidate = run('history') ?? (historyOnly ? undefined : run('all'))
      if (!candidate) return blank('unavailable')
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
      hooks?.onJoinsSize?.(joins.size)
      return blank('blocked', blockers)
    }

    const bypassed = new Set<string>()
    const arrivals = new Map<Visit, Map<string, State>>()
    const checks: NonNullable<Plan['checks']> = []
    const path: string[] = []
    const choices: ChoiceStep[] = []
    const conditions: Plan['conditions'] = []
    const overlay = {
      nodes: new Set<string>(),
      edges: new Set<string>(),
      critical: new Set<string>(),
      free: new Set<string>(),
      traps: new Set<string>(),
      trapEdges: new Set<string>(),
    }
    let date: string | undefined
    let unresolved = false
    let lastVisible: string | undefined
    for (let item: Visit | undefined = first; item; item = item.next) {
      const { node, edge } = item
      if (edge?.unresolved) unresolved = true
      if (edge) for (const gate of branchHistory(edge)) checks.push({ at: path.length, gate })
      path.push(node.id)
      if (node.date) date = node.id
      if (!node.hidden) {
        overlay.nodes.add(node.id)
        if (lastVisible && sectionOf(lastVisible) === sectionOf(node.id)) {
          overlay.edges.add(lastVisible + '--' + node.id)
        }
        lastVisible = node.id
      }
      if (edge) {
        // Equivalent paths may use a hypothetical School Life answer.
        // Only report transferred answers actually supplied by the player.
        const transferred =
          after &&
          branchHistory(edge).some(
            (gate) =>
              gate.school && history.school?.[gate.key] !== undefined && history.school[gate.key] === school[gate.key],
          )
        if (edge.unresolved || edge.basis || transferred) {
          const prior = transferred || edge.prior || edge.gates?.some((gate) => gate.kind === 'clear')
          const skipped = branchHistory(edge).filter(
            (gate) => !gate.school && gate.accepts.length > 1 && valueOf(gate, item.state) === null,
          )
          conditions.push({
            skipped: skipped.map((gate) => gate.key),
            node: node.id,
            branch: edge.to,
            basis: edge.basis ?? 'sourceGuard',
            modeled: edge.unresolved ? undefined : transferred ? true : edge.modeled,
            prior,
            date,
          })
        }
      }
      const eventKey = targets.get(node.id)?.eventKey
      if (eventKey && (!keys.has(eventKey) || (replay && node.id === targetId))) {
        conditions.push({ node: node.id, branch: node.id, basis: 'eventOutcome', date })
      }
      if (node.menu) inspect(item, date)
    }

    function pathHasMenu(path: Visit) {
      for (let visit = path.next; visit; visit = visit.next) if (visit.node.menu) return true
      return false
    }

    // Each admitted deviation must still follow the selected answers at
    // later visits. Record its live histories there before widening another
    // choice. Matching visits in order permits bypasses but not extra retries.
    function admits(item: Visit, edge: PlannerEdge, alternative: Visit) {
      const pending: [Visit, string, State][] = []
      const optional = new Set<string>()
      function follows(path: Visit, cursor = item.next): boolean {
        for (let v: Visit | undefined = path; v; v = v.next) {
          if (!v.node.menu || !v.next) continue
          const id = v.node.id
          let planned = cursor
          while (planned && planned.node !== v.node) planned = planned.next
          if (!planned) {
            // No instruction exists on this detour. Every visible reply
            // must work, and a player must not be able to loop forever.
            if (optional.has(id) || id === item.node.id) return false
            optional.add(id)
            for (const reply of v.node.edges) {
              const state = leave(reply, v.state, [], 'strict')
              if (!state) continue
              if (reply.unresolved) return false
              if (reply === v.edge) {
                if (!follows(v.next, cursor)) return false
              } else if (!continues(reply, state, cursor)) return false
            }
            optional.delete(id)
            return true
          }
          if (planned.next?.node !== v.next.node) return false
          const key = signature(id, v.state)
          if (key === signature(id, planned.state) || arrivals.get(planned)?.has(key)) break
          // A newly visible reply would also be covered by an "Any" label.
          if (v.node.edges.some((e) => !!leave(e, v.state, [], 'strict') !== !!leave(e, planned!.state, [], 'strict')))
            return false
          pending.push([planned, key, v.state])
          cursor = planned.next
        }
        return true
      }
      function continues(reply: PlannerEdge, state: State, cursor: Visit | undefined) {
        const attempt = solve(reply.to, state, 12000)
        return !attempt.limited && !!attempt.result && follows(attempt.result, cursor)
      }
      if (!follows(alternative)) return false
      for (const prior of arrivals.get(item)?.values() ?? []) {
        const state = leave(edge, prior, [], 'strict')
        if (!state || !continues(edge, state, item.next)) return false
      }
      for (const [visit, key, state] of pending) {
        if (!arrivals.has(visit)) arrivals.set(visit, new Map())
        arrivals.get(visit)!.set(key, state)
      }
      return true
    }

    function inspect(item: Visit, date: string | undefined) {
      const { node, next } = item
      if (!next) return
      if (!next.node.pick) {
        // An uncarded exit links to the menu itself, never to the next day.
        choices.push({
          visit: path.length - 1,
          menu: node.id,
          choice: node.id,
          date,
          kind: 'recommended',
          free: [],
          traps: [],
          unresolvedAlternatives: false,
          conditional: false,
        })
        return
      }
      const [menu] = next.node.pick
      // Conditional menus omit unavailable destinations entirely.
      const options = node.edges.flatMap((edge) => {
        if (nodes.get(edge.to)?.pick?.[0] !== menu || edge.to === next.node.id) return []
        const state = leave(edge, item.state, [], 'strict')
        return state ? [{ edge, state }] : []
      })
      if (!options.length) return
      const free: string[] = []
      const rejoins: string[] = []
      const traps: string[] = []
      // A flavor option can rejoin the recommended continuation without
      // another player choice or an extra condition.
      const continuation = new Map<string, State>()
      for (let follow = next.next; follow && !follow.node.pick; follow = follow.next) {
        if (follow.node.routeEffects) break
        continuation.set(follow.node.id, follow.state)
        if (follow.edge?.basis) break
      }
      let unresolvedAlternatives = false
      for (const { edge: option, state } of options) {
        if (option.unresolved) {
          unresolvedAlternatives = true
          continue
        }
        const attempt = solve(option.to, state, 12000)
        if (attempt.limited) {
          unresolvedAlternatives = true
          continue
        }
        const alternative = attempt.result
        if (!alternative) {
          // A resume can lack an answer needed only on the other branch.
          // Unknown history is not evidence that the branch loses.
          if (!knownStart) {
            const retry = withHistory(option.to, state, 12000)
            if (retry.result || retry.limited) {
              unresolvedAlternatives = true
              continue
            }
          }
          traps.push(option.to)
          continue
        }
        if (alternative.next && alternative.next.node === next.next?.node && !alternative.next.node.hidden) {
          rejoins.push(option.to + '--' + alternative.next.node.id)
        }
        // An alternative can bypass a later decision without contributing
        // any of its own menus to the displayed path.
        const suffix = new Set<string>()
        for (let visit: Visit | undefined = alternative; visit; visit = visit.next) suffix.add(visit.node.id)
        for (let visit = next.next; visit && !suffix.has(visit.node.id); visit = visit.next) {
          if (visit.node.menu) bypassed.add(visit.node.id)
        }
        if (alternative.node.returnsToReducedMenu || next.node.returnsToReducedMenu) continue
        const allow = () => {
          if (admits(item, option, alternative)) free.push(option.to)
        }
        if (after) {
          // Optional scenes can change the run state without changing the
          // remaining decisions. Keep a route diversion or a new trap visible.
          if (solve.sameCriticalChoices(alternative, next)) allow()
          continue
        }
        // A route badge can describe a different goal. If both arms rejoin
        // in the same live state, or finish without another menu, it is optional.
        const shared =
          next.next &&
          alternative.next?.node === next.next.node &&
          signature(next.next.node.id, next.next.state) === signature(next.next.node.id, alternative.next.state)
        if (shared || (!pathHasMenu(next) && !pathHasMenu(alternative))) {
          allow()
          continue
        }
        if (alternative.node.routeEffects !== next.node.routeEffects) {
          // Skipping an optional route introduction can remove whole menus.
          // The same checklist still works if no new decisions are needed.
          if (alternative.next?.node !== next.next?.node) continue
          const planned = new Set<string>()
          const checks = new Map<string, string>()
          for (let v = next.next; v; v = v.next) {
            if (v.node.pick) planned.add(v.node.id)
            if (v.edge?.basis) checks.set(v.node.id, v.edge.to)
          }
          let compatible = true
          for (let v = alternative.next; v; v = v.next) {
            if (v.node.pick && !planned.delete(v.node.id)) compatible = false
            if (v.edge?.basis && checks.get(v.node.id) !== v.edge.to) compatible = false
          }
          const exits = alternative.node.routeEffects?.split(',')
          const skipped = [...planned]
            .map((id) => nodes.get(id)!.routeEffects)
            .find(Boolean)
            ?.split(',')
          if (compatible && exits?.every((effect) => effect.startsWith('exit:') && skipped?.includes(effect))) {
            allow()
          }
          continue
        }
        for (let follow: Visit | undefined = alternative; follow; follow = follow.next) {
          if (follow !== alternative && follow.node.routeEffects) break
          const shared = continuation.get(follow.node.id)
          if (shared && signature(follow.node.id, shared) === signature(follow.node.id, follow.state)) {
            allow()
            break
          }
          if (follow.edge?.basis || follow.next?.node.pick) break
        }
      }
      const kind: ChoiceStep['kind'] =
        traps.length === options.length ? 'critical' : free.length === options.length ? 'free' : 'recommended'
      const step: ChoiceStep = {
        visit: path.length - 1,
        menu: node.id,
        choice: next.node.id,
        date,
        kind,
        free,
        traps,
        unresolvedAlternatives,
        conditional: false,
      }
      if (kind === 'free') {
        // Only the goal-specific search above can establish freedom. A shared
        // successor is useful for drawing a join but cannot establish it.
        overlay.free.add(step.choice)
        for (const other of free) {
          overlay.free.add(other)
          overlay.edges.add(node.id + '--' + other)
        }
        for (const edge of rejoins) overlay.edges.add(edge)
      } else {
        overlay.critical.add(step.choice)
        overlay.nodes.add(node.id)
        overlay.nodes.add(step.choice)
        overlay.edges.add(node.id + '--' + step.choice)
        for (const trap of traps) {
          overlay.traps.add(trap)
          overlay.trapEdges.add(node.id + '--' + trap)
        }
      }
      if (kind === 'critical' && !simulated) {
        step.variable = node.edges.some((e) => e.gates?.length)
        const approved = data.forks?.[step.choice]?.[targetId]
        if (approved) {
          const point = data.savePoints?.find((p) => p.menu === node.id)
          if (point) step.fork = recovery(point, step, item.state, approved)
          else step.fork = { target: targetId, alternatives: approved.filter((a) => traps.includes(a.choice)) }
        }
      }
      choices.push(step)
    }

    function recovery(point: SavePoint, step: ChoiceStep, checkpoint: State, approved: ForkAlternative[]) {
      const { answers, wins } = checkpointAnswers(
        nodes,
        path,
        step.visit,
        current,
        { ...checkpoint, school },
        point.tests,
        valueOf,
        (gate, state) => !!permits([gate], state, [], 'strict'),
      )
      const selected = point.arms.find((a) => a.choice === step.choice)?.paths[targetId]
      if (!selected || !wins[selected.root]) return
      const alternatives = point.arms.flatMap(({ choice, targets, paths }) => {
        if (!step.traps.includes(choice)) return []
        const live = targets.filter((id) => wins[paths[id].root])
        const conditional = approved.find((a) => a.choice === choice)?.conditional?.filter((id) => live.includes(id))
        return live.length ? [{ choice, targets: live, ...(conditional?.length && { conditional }) }] : []
      })
      return { target: targetId, alternatives, current: answers }
    }

    for (const step of choices.filter(isKeyChoice)) {
      if (unresolved) delete step.fork
      if (bypassed.has(step.menu)) {
        step.conditional = true
        continue
      }
      // Rule out structural bottlenecks before replaying guards with this menu removed.
      const reachable = new Set([start])
      for (const id of reachable) {
        if (id === step.menu || id === targetId) continue
        for (const edge of nodes.get(id)!.edges) if (relevant.has(edge.to)) reachable.add(edge.to)
      }
      if (reachable.has(targetId)) {
        const attempt = solver('strict', step.menu)(start, initial, hooks?.bypassProbeLimit ?? 500)
        step.conditional = attempt.limited ? (hooks?.limitedConditional ?? 'unknown') : Boolean(attempt.result)
      }
    }
    return {
      status: conditions.some((check) => !check.modeled) ? 'conditional' : 'reachable',
      missing: [],
      path,
      choices,
      conditions,
      checks,
      overlay,
    }
  }
  function needsWish(progress: readonly string[]) {
    const { spend } = data
    const target = data.clears[spend.flag]
    return (
      Boolean(target) &&
      !progress.includes(plannerClearKey(spend.flag)) &&
      spend.enables.some((flag) => !progress.includes(plannerClearKey(flag))) &&
      feasible(target, progress)
    )
  }
  // An answer can rule out the goal, but must still admit a single run
  // through the resume point, including the transferred School Life answers.
  function canRecordHistory(
    gate: HistoryGate,
    answer: string | null,
    start: string | undefined,
    progress: readonly string[],
    history: RunHistory = {},
    workspace?: Workspace,
    witness?: (visit: Visit) => void,
  ) {
    const school = gate.school ? { ...history.school, [gate.key]: answer } : history.school
    const current = gate.school ? history.current : { ...history.current, [gate.key]: answer }
    const after = start && sectionOf(start) === sectionOf(data.roots.after)
    if (gate.school && !after) return schoolRun(school!, {})
    if (!start) return false
    return (
      search(start, progress, { school }, false, {
        forbidden: absences(current),
        workspace,
        witness,
        resumeRoutes: [recordedGates(current ?? {})],
        join: (entry) => !after || schoolRun(entry.school, entry.evidence),
      }).status === 'reachable'
    )
  }

  function recoveryQuestions(plan: Plan, id: string, progress: string[], history: RunHistory, replay = false) {
    const workspace: Workspace | undefined = hooks?.disableRecoveryWorkspace ? undefined : new Map()
    const witnesses = new Map<string, Set<string | null>>()
    function remember(first: Visit) {
      const answers = new Map<string, string>()
      const visited = new Set<string>()
      for (let visit: Visit | undefined = first; visit; visit = visit.next) {
        visited.add(visit.node.id)
        if (!visit.next) break
        for (const op of updates(visit.node)) if (op.kind !== 'award') answers.set(op.key, op.value)
      }
      for (const gate of historyOnly) {
        if (gate.school || (!answers.has(gate.key) && sitesOf(gate.key).some((site) => visited.has(site)))) continue
        const values = witnesses.get(gate.key) ?? new Set()
        values.add(answers.get(gate.key) ?? null)
        witnesses.set(gate.key, values)
      }
    }
    const historyOnly = plan.missing.filter((g) => g.kind === 'history')
    return historyOnly.length !== plan.missing.length
      ? []
      : historyOnly.map((gate) => {
          const { key, school, accepts } = gate
          const scope: 'school' | 'current' = school ? 'school' : 'current'
          function record(answer: string | null) {
            if (!school && witnesses.get(key)?.has(answer)) return true
            return canRecordHistory(
              gate,
              answer,
              history.start,
              progress,
              history,
              workspace,
              school || hooks?.disableWitnessCache ? undefined : remember,
            )
          }
          const options = (data.questions[key] ?? [key]).filter(record)
          const possible = (answer: string | null) => {
            const trial = search(
              id,
              progress,
              {
                ...history,
                [scope]: { ...history[scope], [key]: answer },
              },
              replay,
              { workspace, feasibilityOnly: true },
            )
            return trial.status !== 'unavailable' && trial.missing.every((g) => g.kind === 'history')
          }
          const skip = record(null)
          const filteredAccepts = accepts.filter(
            (answer) => (answer === null ? skip : options.includes(answer)) && possible(answer),
          )
          const required =
            filteredAccepts.length > 0 &&
            !options.some((id) => !accepts.includes(id) && possible(id)) &&
            (!skip || accepts.includes(null) || !possible(null))
          return {
            key,
            scope,
            options,
            skip,
            required,
            accepts: filteredAccepts,
          }
        })
  }

  function canSkipHistory(
    gate: HistoryGate,
    start: string | undefined,
    progress: readonly string[],
    history?: RunHistory,
  ) {
    return canRecordHistory(gate, null, start, progress, history)
  }

  // Keep the longest compatible prefix of the recorded run. Removing later
  // answers first also handles mutually exclusive paths through a guard.
  function rewind(target: string, progress: readonly string[], history: RunHistory, replay = false) {
    if (!replay && collected(targets.get(target), new Set(progress))) return
    const trial = { start: history.start, current: { ...history.current }, school: { ...history.school } }
    const prefix = ancestorsOf(history.start ?? target)
    for (const scope of ['current', 'school'] as const) {
      const keys = Object.keys(trial[scope]).filter((key) => order.has(key))
      const occurrences = new Map(keys.map((key) => [key, activeSites(key, prefix)]))
      const rank = (key: string) => Math.max(...occurrences.get(key)!.map((site) => order.get(site)!))
      const ancestors = new Map<string, Set<string>>()
      function precedes(a: string, b: string) {
        return occurrences.get(b)!.some((site) => {
          if (!ancestors.has(site)) ancestors.set(site, ancestorsOf(site))
          return occurrences.get(a)!.some((from) => ancestors.get(site)!.has(from))
        })
      }
      keys.sort((a, b) => rank(b) - rank(a))
      while (keys.length) {
        // Only move a concrete choice ahead of independent absences.
        const index = keys.findIndex(
          (key, i) =>
            trial[scope][key] !== null &&
            keys.slice(0, i).every((other) => !precedes(key, other) && !precedes(other, key)),
        )
        const [key] = keys.splice(Math.max(index, 0), 1)
        delete trial[scope][key]
        if (!feasible(target, progress, trial, replay)) continue
        const accepts = [...(data.questions[key] ?? [key]), null].filter((answer) =>
          feasible(target, progress, { ...trial, [scope]: { ...trial[scope], [key]: answer } }, replay),
        )
        if (!accepts.length) continue
        hooks?.onRewind?.({ key, accepts, retained: { ...trial.current } })
        const conflict: HistoryGate & { before?: string[] } = {
          kind: 'history' as const,
          key,
          school: scope === 'school',
          accepts,
        }
        if (history[scope]?.[key] !== null || !data.questions[key] || accepts.includes(null)) return conflict

        // Walk back to a fork the player actually encountered. Both arms
        // may reach the resume point, but only one leads to the missed menu.
        const stop = scope === 'school' ? data.clears[data.schoolClear] : history.start
        if (!stop) return conflict
        const root = sectionOf(stop) === sectionOf(data.roots.after) ? data.roots.after : data.roots.school
        const upstream = ancestorsOf(activeSite(key, stop))
        for (const site of upstream) {
          const node = nodes.get(site)!
          const paths: [string, string][] = []
          if (site === key || !node.edges.some((edge) => !upstream.has(edge.to))) continue
          if (node.menu) {
            if (!dominates(root, site, stop)) continue
            for (const pair of aliases.get(site) ?? []) if (upstream.has(pair[1])) paths.push(pair)
          } else {
            // A later condition can test a choice whose arms already rejoined.
            for (const edge of node.edges) {
              if (!upstream.has(edge.to)) continue
              for (const gate of branchHistory(edge)) {
                if (gate.school || gate.accepts.includes(null) || !data.questions[gate.key]) continue
                const menu = activeSite(gate.key, site)
                for (const value of gate.accepts) if (value !== null) paths.push([value, siteChoice(menu, value)])
              }
            }
          }
          const enabled = paths.filter(([value, choice]) => {
            const parent = nodes.get(choice)!.pick![0]
            return accepts.every((answer) =>
              feasible(
                target,
                progress,
                { ...trial, [scope]: { ...trial[scope], [parent]: value, [key]: answer } },
                replay,
              ),
            )
          })
          if (enabled.length) return { ...conflict, before: enabled.map(([, choice]) => choice) }
        }
        return conflict
      }
    }
  }
  function routeLandmarks({ path, checks, choices }: Plan) {
    const target = path.at(-1)
    if (!target) return { observations: [], choice: undefined }
    const required = (id: string) => dominates(path[0], id, target)
    const observations = (checks ?? []).flatMap(({ at, gate }) => {
      if (gate.school || gate.accepts.length !== 1 || gate.accepts[0] !== gate.key) return []
      // A forced destination can still have multiple incoming guards. A single
      // witness for an aggregate condition cannot establish a required event.
      const branch = path[at + 1]
      if (reverse.get(branch)?.length !== 1 || !required(branch) || !path.includes(gate.key)) return []
      return [{ event: gate.key, condition: path[at] }]
    })
    const choice = choices
      .slice()
      .reverse()
      .find((step) => step.kind === 'critical' && sectionOf(step.menu) === sectionOf(target) && required(step.choice))
    return { observations, choice }
  }

  function observationParent(id: string) {
    const node = nodes.get(id)
    if (!node?.seen || node.menu || node.pick) return
    return reverse
      .get(id)
      ?.find((parent) => !nodes.get(parent)?.menu && !nodes.get(parent)?.pick && nodes.get(parent)!.edges.length > 1)
  }
  return {
    activeSite,
    siteChoice,
    plan,
    resume,
    feasible,
    recoveryQuestions,
    playOrder,
    dominates,
    routeLandmarks,
    requirements,
    canHaveHistory,
    observationParent,
    sectionOf,
    canRecordHistory,
    canSkipHistory,
    rewind,
    needsWish,
  }
}
