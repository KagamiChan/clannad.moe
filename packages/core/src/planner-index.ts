import { historyMasks } from './history-sets.ts'
import { guard, updates, type History, type State } from './planner-transition.ts'
import type { Ranking } from './planner-ranking.ts'
import type {
  BypassStatus,
  ForkAlternative,
  Gate,
  HistoryGate,
  PathOverlay,
  PlannerEdge,
  PlannerGraph,
  PlannerNode,
} from './planner-types.ts'

export type RunHistory = {
  start?: string
  current?: History
  school?: History
}

export type ChoiceStep = {
  variable?: boolean
  visit: number
  fork?: { target: string; alternatives: ForkAlternative[] }
  menu: string
  choice: string
  date?: string
  kind: 'critical' | 'recommended' | 'free'
  conditional: BypassStatus
  free: string[]
  unresolvedAlternatives: boolean
  traps: string[]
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

export type Visit = {
  node: PlannerNode
  state: State
  next?: Visit
  edge?: PlannerEdge
  missing: Gate[]
  allowed: number[]
}

export type Facts = Map<string, Set<string | null>>

export const orbKey = 'orbs'

export function isKeyChoice(step: ChoiceStep) {
  return step.kind !== 'free'
}

export function blank(status: Plan['status'], missing: Gate[] = []): Plan {
  return {
    status,
    missing,
    path: [],
    choices: [],
    conditions: [],
  }
}

export function restrict(facts: Facts, key: string, allowed: (string | null)[]) {
  const existing = facts.get(key)
  facts.set(key, new Set(existing ? allowed.filter((value) => existing.has(value)) : allowed))
}

export function mergeFacts(merged: Facts, branch: Facts) {
  for (const [key, values] of merged) {
    const other = branch.get(key)
    if (!other) merged.delete(key)
    else merged.set(key, new Set([...values, ...other]))
  }
}

export function addFact(facts: Facts, gate: Gate) {
  const { key, accepts } = guard(gate)
  restrict(facts, gate.kind === 'history' ? (gate.school ? 's:' : 'r:') + key : key, accepts)
}

export function compareValue(a: string | null, b: string | null) {
  return a === b ? 0 : a === null ? -1 : b === null ? 1 : a < b ? -1 : 1
}

export function canonicalValues(values: readonly (string | null)[]) {
  return [...new Set(values)].sort(compareValue)
}

export function canonicalEvidence(evidence: State['evidence']) {
  return Object.keys(evidence)
    .sort()
    .map((name) => [name, canonicalValues(evidence[name])] as const)
}

function buildReverseGraph(data: PlannerGraph) {
  const reverse = new Map<string, string[]>()
  for (const node of data.nodes)
    for (const edge of node.edges) {
      const parents = reverse.get(edge.to) ?? []
      parents.push(node.id)
      reverse.set(edge.to, parents)
    }
  return reverse
}

function buildSiteAliases(data: PlannerGraph, nodes: Map<string, PlannerNode>, reverse: Map<string, string[]>) {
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
  return { sites, aliases }
}

// Kosaraju's two passes order the graph of strongly connected components.
// Inside a retry loop there is no strict order without a concrete visit.
function indexComponents(nodes: Map<string, PlannerNode>, reverse: Map<string, string[]>) {
  const cycleFacts = new Map<string, Set<string>>()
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
  return { order, cycleFacts }
}

function buildWriteMasks(data: PlannerGraph, cycleFacts: Map<string, Set<string>>, bit: (key: string) => bigint) {
  let retryMask = 0n
  const writes = new Map<string, bigint>()
  for (const node of data.nodes) {
    let mask = 0n
    for (const op of updates(node))
      if (op.kind !== 'award') {
        mask |= bit(op.key)
        if (cycleFacts.has(node.id)) retryMask |= bit(op.key)
      }
    writes.set(node.id, mask)
  }
  return { retryMask, writes }
}

export type PlannerIndex = ReturnType<typeof buildPlannerIndex>

export function buildPlannerIndex(data: PlannerGraph, ranking: Ranking = 'normal') {
  const nodes = new Map(data.nodes.map((node) => [node.id, node]))
  const reverse = buildReverseGraph(data)
  const { sites, aliases } = buildSiteAliases(data, nodes, reverse)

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

  const { order, cycleFacts } = indexComponents(nodes, reverse)
  const playOrder = () => new Map(order)

  // A skipped menu is meaningful only where the script models a fallback.
  function branchHistory(edge: PlannerEdge) {
    return [...(edge.gates ?? []), ...(nodes.get(edge.to)?.gates ?? [])].filter(
      (gate): gate is HistoryGate => gate.kind === 'history',
    )
  }

  const { bits, written: writtenAt, canHaveHistory } = historyMasks(data)
  const names = new Map([...bits].map(([key, value]) => [value, key]))
  function bit(key: string) {
    if (!bits.has(key)) {
      bits.set(key, 1n << BigInt(bits.size))
      names.set(bits.get(key)!, key)
    }
    return bits.get(key)!
  }

  const { retryMask, writes } = buildWriteMasks(data, cycleFacts, bit)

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

  function observationParent(id: string) {
    const node = nodes.get(id)
    if (!node?.seen || node.menu || node.pick) return
    return reverse
      .get(id)
      ?.find((parent) => !nodes.get(parent)?.menu && !nodes.get(parent)?.pick && nodes.get(parent)!.edges.length > 1)
  }

  return {
    data,
    ranking,
    nodes,
    reverse,
    sites,
    aliases,
    order,
    cycleFacts,
    writtenAt,
    canHaveHistory,
    writes,
    retryMask,
    targets,
    sitesOf,
    siteChoice,
    ancestorsOf,
    activeSites,
    activeSite,
    playOrder,
    branchHistory,
    bit,
    prefixMask,
    keysOf,
    gateMask,
    dominates,
    sectionOf,
    observationParent,
  }
}
