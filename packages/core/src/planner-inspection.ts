import type { History, State } from './planner-transition.ts'
import {
  isKeyChoice,
  type ChoiceStep,
  type Plan,
  type PlannerIndex,
  type RunHistory,
  type Visit,
} from './planner-index.ts'
import type { Gate, HistoryGate, PlannerEdge, PlannerGraph, PlannerNode } from './planner-types.ts'

export type SolverRunner = ((
  id: string,
  state: State,
  limit?: number,
) => { result: Visit | undefined; limited: boolean }) & {
  criticalChoices: (path: Visit) => string
}

// Keep the selected visit independent of the search workspace. Only readers
// of the fork result need to join the two arm identities. On a critical
// step the traps are exactly the other visible, resolved options.
export function choiceVisit(graph: PlannerGraph, target: string, node: PlannerNode, step: ChoiceStep): ChoiceStep {
  return {
    ...step,
    get variable() {
      return node.edges.some((e) => e.gates?.length)
    },
    get fork() {
      const approved = graph.forks?.[step.choice]?.[target]
      return approved && { target, alternatives: approved.filter((arm) => step.traps.includes(arm.choice)) }
    },
  }
}

export function pathHasMenu(path: Visit) {
  for (let visit = path.next; visit; visit = visit.next) if (visit.node.menu) return true
  return false
}

function isCompatibleRouteEffectsExit(nodes: Map<string, PlannerNode>, next: Visit, alternative: Visit) {
  if (alternative.next?.node !== next.next?.node) return false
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
  return Boolean(compatible && exits?.every((effect) => effect.startsWith('exit:') && skipped?.includes(effect)))
}

export type InspectionContext = {
  index: PlannerIndex
  targetId: string
  start: string
  initial: State
  knownStart: boolean
  after: boolean
  replay: boolean
  simulated: boolean
  keys: Set<string>
  history: RunHistory
  school: History
  relevant: Map<string, bigint>
  solve: SolverRunner
  withHistory: SolverRunner
  createSolver: (mode: 'strict' | 'history' | 'all', skip?: string) => SolverRunner
  signature: (id: string, state: State) => string
  leave: (edge: PlannerEdge, state: State, missing: Gate[], mode: 'strict' | 'history' | 'all') => State | undefined
  valueOf: (gate: HistoryGate, state: State) => string | null | undefined
}

type MutableOverlay = {
  nodes: Set<string>
  edges: Set<string>
  critical: Set<string>
  traps: Set<string>
  trapEdges: Set<string>
}

function inspectMenu(
  ctx: InspectionContext,
  item: Visit,
  date: string | undefined,
  visitIndex: number,
  bypassed: Set<string>,
  choices: ChoiceStep[],
  overlay: MutableOverlay,
) {
  const { index, targetId, knownStart, after, simulated, solve, withHistory, signature, leave } = ctx
  const { data, nodes } = index
  const { node, next } = item
  if (!next) return
  if (!next.node.pick) {
    // An uncarded exit links to the menu itself, never to the next day.
    choices.push({
      visit: visitIndex,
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
    // An alternative can bypass a later decision without contributing
    // any of its own menus to the displayed path.
    const suffix = new Set<string>()
    for (let visit: Visit | undefined = alternative; visit; visit = visit.next) suffix.add(visit.node.id)
    for (let visit = next.next; visit && !suffix.has(visit.node.id); visit = visit.next) {
      if (visit.node.menu) bypassed.add(visit.node.id)
    }
    if (alternative.node.returnsToReducedMenu || next.node.returnsToReducedMenu) continue
    if (after) {
      // Optional scenes can change the run state without changing the
      // remaining decisions. Keep a route diversion or a new trap visible.
      if (solve.criticalChoices(alternative) === solve.criticalChoices(next)) free.push(option.to)
      continue
    }
    // A route badge can describe a different goal. If both arms rejoin
    // in the same live state, or finish without another menu, it is optional.
    const shared =
      next.next &&
      alternative.next?.node === next.next.node &&
      signature(next.next.node.id, next.next.state) === signature(next.next.node.id, alternative.next.state)
    if (shared || (!pathHasMenu(next) && !pathHasMenu(alternative))) {
      free.push(option.to)
      continue
    }
    if (alternative.node.routeEffects !== next.node.routeEffects) {
      // Skipping an optional route introduction can remove whole menus.
      // The same checklist still works if no new decisions are needed.
      if (isCompatibleRouteEffectsExit(nodes, next, alternative)) free.push(option.to)
      continue
    }
    for (let follow: Visit | undefined = alternative; follow; follow = follow.next) {
      if (follow !== alternative && follow.node.routeEffects) break
      const rejoined = continuation.get(follow.node.id)
      if (rejoined && signature(follow.node.id, rejoined) === signature(follow.node.id, follow.state)) {
        free.push(option.to)
        break
      }
      if (follow.edge?.basis || follow.next?.node.pick) break
    }
  }
  const kind: ChoiceStep['kind'] =
    traps.length === options.length ? 'critical' : free.length === options.length ? 'free' : 'recommended'
  const step: ChoiceStep = {
    visit: visitIndex,
    menu: node.id,
    choice: next.node.id,
    date,
    kind,
    free,
    traps,
    unresolvedAlternatives,
    conditional: false,
  }
  if (isKeyChoice(step)) {
    overlay.critical.add(step.choice)
    overlay.nodes.add(node.id)
    overlay.nodes.add(step.choice)
    overlay.edges.add(node.id + '--' + step.choice)
    for (const trap of traps) {
      overlay.traps.add(trap)
      overlay.trapEdges.add(node.id + '--' + trap)
    }
  }
  choices.push(kind === 'critical' && !simulated ? choiceVisit(data, targetId, node, step) : step)
}

export function inspectPlan(ctx: InspectionContext, first: Visit): Plan {
  const { index, targetId, start, initial, after, replay, keys, history, school, relevant, createSolver, valueOf } = ctx
  const { nodes, targets, branchHistory, sectionOf } = index
  const bypassed = new Set<string>()
  const checks: NonNullable<Plan['checks']> = []
  const path: string[] = []
  const choices: ChoiceStep[] = []
  const conditions: Plan['conditions'] = []
  const overlay = {
    nodes: new Set<string>(),
    edges: new Set<string>(),
    critical: new Set<string>(),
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
    if (node.menu) inspectMenu(ctx, item, date, path.length - 1, bypassed, choices, overlay)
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
      const attempt = createSolver('strict', step.menu)(start, initial, 500)
      step.conditional = attempt.limited ? 'unknown' : Boolean(attempt.result)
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
