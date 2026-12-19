import { countOrbs, MAX_ORBS, plannerClearKey } from './save.ts'
import type {
  Gate, HistoryGate, PathOverlay, PersistentGate, PlannerGraph, PlannerEdge, PlannerNode,
} from './planner-types.ts'

type History = Readonly<Record<string, string | null>>
export type RunHistory = {
  start?: string
  current?: History
  school?: History
}

export type ChoiceStep = {
  menu: string
  choice: string
  date?: string
  kind: 'critical' | 'recommended' | 'free'
  conditional: boolean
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

type State = {
  current: History
  school: History
  orbs: number
  clears: bigint
  checked: bigint
  orbOptions: number[]
}
type Visit = { node: PlannerNode; state: State; next?: Visit; edge?: PlannerEdge; missing: Gate[]; allowed: number[] }
type Facts = Map<string, Set<string | null>>
const orbKey = 'orbs'
const allCounts = Array.from({ length: MAX_ORBS + 1 }, (_, count) => count)

function restrict(facts: Facts, key: string, allowed: (string | null)[]) {
  const existing = facts.get(key)
  facts.set(key, new Set(existing ? allowed.filter(value => existing.has(value)) : allowed))
}

function mergeFacts(merged: Facts, branch: Facts) {
  for (const [key, values] of merged) {
    const other = branch.get(key)
    if (!other) merged.delete(key)
    else merged.set(key, new Set([...values, ...other]))
  }
}

function addFact(facts: Facts, gate: Gate) {
  if (gate.kind === 'history') restrict(facts, (gate.school ? 's:' : 'r:') + gate.key, gate.accepts)
  else if (gate.kind === 'clear') restrict(facts, 'c:' + gate.flag, [String(gate.matches)])
  else if (gate.requirement.kind === 'event') restrict(facts, 'e:' + gate.requirement.key, [String(gate.matches)])
  else restrict(facts, orbKey, allCounts.filter(count => orbMatches(gate, count)).map(String))
}

const flagBit = (flag: number) => 1n << BigInt(flag)
const orbMatches = (gate: Extract<PersistentGate, { kind: 'progress' }>, orbs: number) => {
  const r = gate.requirement
  return r.kind === 'orbs' && ('exact' in r ? orbs === r.exact : 'maximum' in r ? orbs <= r.maximum : orbs >= r.minimum) === gate.matches
}

export function createPathPlanner(data: PlannerGraph) {
  const nodes = new Map(data.nodes.map(node => [node.id, node]))
  const reverse = new Map<string, string[]>()
  for (const node of data.nodes) for (const edge of node.edges) {
    if (edge.unresolved) continue
    const parents = reverse.get(edge.to) ?? []
    parents.push(node.id)
    reverse.set(edge.to, parents)
  }

  // A skipped menu is meaningful only where the script models a fallback.
  function branchHistory(edge: PlannerEdge) {
    return [...(edge.gates ?? []), ...(nodes.get(edge.to)?.gates ?? [])]
      .filter((gate): gate is HistoryGate => gate.kind === 'history')
  }
  // A required answer cannot be supplied on a path that bypasses its menu.
  // Cache where each history key can already have been written.
  const written = new Map<string, Set<string>>()
  function canHaveHistory(key: string, id: string) {
    let reached = written.get(key)
    if (!reached) {
      reached = new Set<string>()
      for (const node of data.nodes) {
        if (node.pick?.[0] === key || (node.seen && node.id === key)) reached.add(node.id)
      }
      for (const from of reached) {
        for (const edge of nodes.get(from)!.edges) reached.add(edge.to)
      }
      written.set(key, reached)
    }
    return reached.has(id)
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
  const targets = new Map(data.targets.map(target => [target.id, target]))
  const sectionOf = (id: string) => data.sections[nodes.get(id)?.section ?? -1]
  const blank = (status: Plan['status'], missing: Gate[] = []): Plan => ({
    status, missing, path: [], choices: [], conditions: [],
  })

  function plan(targetId: string, progress: readonly string[], history: RunHistory = {}, replay = false): Plan {
    return search(targetId, progress, history, replay)
  }

  // Save points only need feasibility and missing gates, not the cost of
  // classifying every subsequent menu for a checklist and chart overlay.
  function resume(target: string, progress: string[], history: RunHistory): Pick<Plan, 'status' | 'missing'> {
    return search(target, progress, history, false, { feasibilityOnly: true })
  }

  function search(
    targetId: string, progress: readonly string[], history: RunHistory, replay: boolean,
    { forbidden, resumeRoutes, feasibilityOnly }: {
      forbidden?: ReadonlySet<string>; resumeRoutes?: Gate[][]; feasibilityOnly?: boolean
    } = {},
  ): Plan {
    const target = forbidden ? undefined : targets.get(targetId)
    if (!forbidden && !target && !nodes.get(targetId)?.sideTarget) return blank('unavailable')
    const orbs = countOrbs(progress)
    const keys = new Set(progress)
    if (replay) {
      // Some first endings can only be entered through their award card.
      // Simulate just that first award, retaining repeat-route flags such as 43.
      const parents = reverse.get(targetId)
      const node = nodes.get(targetId)
      const awardNode = node?.award ? node : parents?.length === 1 ? nodes.get(parents[0]) : undefined
      const flag = awardNode?.award?.flag
      if (flag !== undefined && awardNode?.gates?.some(gate =>
        gate.kind === 'clear' && gate.flag === flag && !gate.matches)) {
        keys.delete(plannerClearKey(flag))
      }
    }
    if (!replay && target?.eventKey && keys.has(target.eventKey)) return blank('collected')
    const clears = Object.keys(data.clears).reduce((bits, flag) =>
      keys.has(plannerClearKey(Number(flag))) ? bits | flagBit(Number(flag)) : bits, 0n)
    if (!replay && target?.kind === 'orb' && target.flag !== undefined && (clears & flagBit(target.flag))) {
      return blank('collected')
    }
    const after = sectionOf(targetId) === sectionOf(data.roots.after)
    const start = history.start ?? (after ? data.roots.after : data.roots.school)
    if (after) {
      const unlock = nodes.get(data.roots.after)?.gates?.filter(gate =>
        gate.kind === 'clear' && gate.matches && !(clears & flagBit(gate.flag))) ?? []
      if (unlock.length) return blank('blocked', unlock)
    }

    // Composite goals constrain only the requested outcome. Other paths
    // through its chart card retain the ordinary script continuations.
    const routes = resumeRoutes ?? target?.routes
    const goalKeys = new Set<string>()
    let goalFacts: Facts | undefined
    for (const route of routes ?? []) {
      const facts: Facts = new Map()
      for (const gate of route) addFact(facts, gate)
      for (const key of facts.keys()) if (key.startsWith('r:') || key.startsWith('s:')) goalKeys.add(key)
      if (!goalFacts) goalFacts = facts
      else mergeFacts(goalFacts, facts)
    }

    // A required visit to a retry option survives the panel's final answer.
    const visits = [...goalKeys].map(key => key.slice(2)).filter(id => nodes.get(id)?.seen && nodes.get(id)?.pick)

    // Project history onto the guards still ahead on a path to the target.
    // This merges histories after reconvergence once the old choices stop mattering.
    const relevant = new Map<string, Set<string>>([[targetId, goalKeys]])
    // Process children before parents so joins usually propagate only once.
    const pending: string[] = []
    function collect(id: string) {
      for (const parent of reverse.get(id) ?? []) {
        if (relevant.has(parent)) continue
        relevant.set(parent, new Set())
        collect(parent)
      }
      pending.push(id)
    }
    collect(targetId)
    pending.reverse()
    const order = new Map(pending.map((id, i) => [id, i]))
    const queued = new Set(pending)
    const neutral = new Set<string>()
    for (let i = 0; i < pending.length; i++) {
      const id = pending[i]
      queued.delete(id)
      const node = nodes.get(id)!
      for (const edge of node.edges) {
        // Keep visibility facts even for arms that cannot reach this goal.
        // Checklist recovery needs the full live menu at the solved visit.
        if (node.menu) for (const gate of edge.gates ?? []) {
          if (gate.kind === 'history') relevant.get(id)!.add((gate.school ? 's:' : 'r:') + gate.key)
        }
        if (!edge.basis || edge.basis === 'counter' || !relevant.has(edge.to)) continue
        for (const gate of edge.gates ?? []) {
          if (gate.kind === 'history' && !gate.school && gate.accepts.includes(null)) {
            for (const answer of gate.accepts) if (answer) neutral.add(answer)
          }
        }
      }
      for (const parent of reverse.get(id) ?? []) {
        if (parent === targetId) continue
        const keys = relevant.get(parent)!
        const oldSize = keys.size
        const edgeGates = nodes.get(parent)!.edges.filter(edge => edge.to === id).flatMap(edge => edge.gates ?? [])
        for (const gate of [...(node.gates ?? []), ...edgeGates]) {
          if (gate.kind === 'history') keys.add((gate.school ? 's:' : 'r:') + gate.key)
        }
        for (const key of relevant.get(id)!) {
          if (key !== 'r:' + node.pick?.[0] && !(node.seen && key === 'r:' + id)) keys.add(key)
        }
        if (keys.size !== oldSize && !queued.has(parent)) {
          queued.add(parent)
          pending.push(parent)
        }
      }
    }

    // Prefer answers equivalent to skipping a menu in later automatic checks.
    const preferred = new Map<string, PlannerEdge[]>()
    for (const id of relevant.keys()) {
      const node = nodes.get(id)!
      if (after) continue
      // A side story has no writes visible beyond its exit. Keep its full
      // graph only for targets inside it, including individual game overs.
      if (node.sideExit && relevant.has(node.sideExit)) {
        preferred.set(id, [{ to: node.sideExit }])
        continue
      }
      if (!node.menu) continue
      if (node.edges.some(e => neutral.has(e.to))) {
        preferred.set(id, [...node.edges].sort((a, b) => Number(neutral.has(b.to)) - Number(neutral.has(a.to))))
      } else if (node.edges.every(edge => {
        const option = nodes.get(edge.to)!
        return !option.routeEffects && option.edges.length === 1 && nodes.get(option.edges[0].to)?.menu
      })) {
        // Among nested menus, prefer a direct jump to the later decision.
        const rank = (edge: PlannerEdge) => order.get(nodes.get(edge.to)!.edges[0].to) ?? Infinity
        preferred.set(id, [...node.edges].sort((a, b) => rank(a) - rank(b)))
      }
    }
    // Break ties between viable routes. Keep the club and Kyou decisions
    // explicit, skip side stories and take the direct third-floor recruit.
    for (const choice of [
      'apr14_0040', 'apr15_0160', 'apr18_0320', 'apr20_0340', 'apr22_0620', 'apr23_1120',
      'kotomi_0270', 'nagisa_0310', 'nagisa_0360', 'nagisa_1140', 'fujibayashi_0420',
    ]) {
      const menu = nodes.get(choice)?.pick?.[0]
      if (!menu || !relevant.has(menu)) continue
      const edges = nodes.get(menu)!.edges
      preferred.set(menu, [...edges].sort((a, b) => Number(b.to === choice) - Number(a.to === choice)))
    }
    const knownStart = start === data.roots.school || start === data.roots.after
    const projected = new Map([...relevant].map(([id, keys]) => [id, [...keys].map(key =>
      ({ school: key.startsWith('s:'), key: key.slice(2) }))
      .filter(({ school, key }) => school || !knownStart || canHaveHistory(key, id))]))
    // Backward necessary conditions let the forward search reject an
    // incompatible choice before replaying days of otherwise identical flow.
    // Each join takes the union, so correlations still need exact replay.
    const factCache = new Map<string, Facts | undefined>()
    const computing = new Set<string>()
    const backEdges = new Set<string>()
    function futureFacts(id: string): Facts | undefined {
      if (forbidden?.has(id)) return
      if (id === targetId) return goalFacts ?? new Map()
      if (factCache.has(id)) return factCache.get(id)
      if (computing.has(id)) {
        backEdges.add(id)
        return
      }
      computing.add(id)
      let merged: Facts | undefined
      for (const edge of nodes.get(id)!.edges) {
        if (edge.unresolved || !relevant.has(edge.to)) continue
        const next = futureFacts(edge.to)
        if (!next) continue
        const child = nodes.get(edge.to)!
        const before = new Map(next)
        if (child.pick) {
          const key = 'r:' + child.pick[0]
          const accepts = before.get(key)
          if (accepts && !accepts.has(child.pick[1])) continue
          before.delete(key)
        }
        // A back edge cut by this pass may visit a required option before
        // the menu's final answer. The forward search checks the actual visit.
        if (child.menu) for (const v of visits) {
          if (canHaveHistory(v, child.id) && canHaveHistory(child.id, v)) before.delete('r:' + v)
        }
        if (child.seen) before.delete('r:' + child.id)
        if (child.award) {
          const key = 'c:' + child.award.flag
          const clear = before.get(key)
          if (clear && !clear.has('true')) continue
          before.delete(key)
          const need = before.get(orbKey)
          const shift = child.award.orbs
          if (need) before.set(orbKey, new Set(allCounts.filter(count =>
            need.has(String(Math.min(MAX_ORBS, count + shift)))).map(String)))
        }
        for (const gate of [...(edge.gates ?? []), ...(child.gates ?? [])]) addFact(before, gate)
        if ([...before.values()].some(set => !set.size)) continue
        if ([...before].some(([key, values]) =>
          key.startsWith('r:') && !values.has(null) && !canHaveHistory(key.slice(2), id))) continue
        if (!merged) merged = before
        else mergeFacts(merged, before)
      }
      computing.delete(id)
      backEdges.delete(id)
      // A menu return cut during recursion cannot constrain later visits.
      if (!backEdges.size) factCache.set(id, merged)
      return merged
    }

    function valueOf(gate: HistoryGate, state: State) {
      const recorded = (gate.school ? state.school : state.current)[gate.key]
      return recorded === undefined && !gate.school && (knownStart || !canHaveHistory(gate.key, start)) ? null : recorded
    }

    function compatible(id: string, state: State, mode: 'strict' | 'history' | 'all') {
      const facts = futureFacts(id)
      if (!facts) return false
      for (const [key, values] of facts) {
        if (key.startsWith('r:') || key.startsWith('s:')) {
          const school = key.startsWith('s:')
          const value = valueOf({ key: key.slice(2), kind: 'history', accepts: [], school }, state)
          if (value === undefined && (school || mode !== 'strict')) continue
          if (value === undefined || !values.has(value)) return false
        } else if (mode !== 'all') {
          const value = key === orbKey ? String(state.orbs)
            : key.startsWith('c:') ? String(Boolean(state.clears & flagBit(Number(key.slice(2)))))
            : String(keys.has(key.slice(2)))
          if (!values.has(value)) return false
        }
      }
      return true
    }

    function permits(
      gates: readonly Gate[] | undefined,
      previous: State,
      missing: Gate[],
      mode: 'strict' | 'history' | 'all',
    ): State | undefined {
      let state = previous
      for (const gate of gates ?? []) {
        if (gate.kind === 'history') {
          const value = valueOf(gate, state)
          if (value !== undefined && gate.accepts.includes(value)) continue
          if (value !== undefined || mode === 'strict' || !gate.accepts.length) return
          const field = gate.school ? 'school' : 'current'
          const accepted = gate.accepts[0]
          state = { ...state, [field]: { ...state[field], [gate.key]: accepted } }
          missing.push(gate)
          continue
        }
        if (gate.kind === 'clear') {
          const bit = flagBit(gate.flag)
          const met = Boolean(state.clears & bit) === gate.matches
          if (!met && (mode !== 'all' || state.checked & bit)) return
          if (!met) missing.push(gate)
          const next = gate.matches ? state.clears | bit : state.clears & ~bit
          state = { ...state, clears: next, checked: state.checked | bit }
        } else if (gate.requirement.kind === 'event') {
          if (keys.has(gate.requirement.key) !== gate.matches) {
            if (mode !== 'all') return
            missing.push(gate)
          }
        } else {
          if (mode !== 'all' && !orbMatches(gate, state.orbs)) return
          if (mode === 'all') {
            const orbOptions = state.orbOptions.map(count => count !== -1 && orbMatches(gate, count) ? count : -1)
            if (orbOptions.every(count => count === -1)) return
            state = { ...state, orbOptions }
          }
        }
      }
      return state
    }

    function enter(node: PlannerNode, previous: State, missing: Gate[], mode: 'strict' | 'history' | 'all'): State | undefined {
      let state = permits(node.gates, previous, missing, mode)
      if (!state) return
      if (node.id === targetId && routes) {
        let best: { state: State; missing: Gate[] } | undefined
        for (const route of routes) {
          const needs: Gate[] = []
          const result = permits(route, state, needs, mode)
          if (result && (!best || needs.length < best.missing.length)) best = { state: result, missing: needs }
          if (best?.missing.length === 0) break
        }
        if (!best) return
        state = best.state
        missing.push(...best.missing)
      }
      if (node.pick && relevant.get(node.id)!.has('r:' + node.pick[0])) {
        const [key, option] = node.pick
        state = { ...state, current: { ...state.current, [key]: option } }
      }
      if (node.seen && relevant.get(node.id)!.has('r:' + node.id)) state = { ...state, current: { ...state.current, [node.id]: node.id } }
      if (node.award) {
        const bit = flagBit(node.award.flag)
        const n = node.award.orbs
        state = {
          ...state, clears: state.clears | bit, checked: state.checked | bit,
          orbs: Math.min(MAX_ORBS, state.orbs + n),
          orbOptions: state.orbOptions.map(count => count === -1 ? -1 : Math.min(MAX_ORBS, count + n)),
        }
      }
      return state
    }

    const signature = (id: string, state: State) => {
      let result = id + '|' + state.orbs + '|' + state.clears + '|' + state.checked
      if (state.orbOptions !== allCounts) result += ':' + state.orbOptions.join(',')
      for (const { school, key } of projected.get(id)!) {
        const value = (school ? state.school : state.current)[key]
        result += '|' + (value === undefined && (school || !knownStart) ? '?' : value ?? '')
      }
      return result
    }

    function cost(visit: Visit) {
      return visit.missing.length + Number(!visit.allowed.includes(orbs))
    }
    function prepend(visit: Visit, state: State, missing: Gate[]) {
      if (visit.state === state && !missing.length) return visit
      return { ...visit, state, missing: [...missing, ...visit.missing] }
    }

    function solver(mode: 'strict' | 'history' | 'all', skip?: string) {
      const memo = new Map<string, Visit | null>()
      const inStack = new Set<string>()
      let budget = Infinity
      const cycleRoots = new Set<string>()
      const successful = new Map<string, PlannerEdge[]>()
      // Compare only decisions that can actually prevent the target. Optional
      // menus on one arm need not exist on the other arm.
      function criticalChoices(path: Visit) {
        const choices: string[] = []
        for (let item: Visit | undefined = path; item; item = item.next) {
          if (!item.node.menu || !item.next?.node.pick) continue
          for (const edge of item.node.edges) {
            if (edge === item.edge) continue
            const state = permits(edge.gates, item.state, [], mode)
            if (edge.unresolved || !state || !solve(edge.to, state)) choices.push(edge.to)
          }
        }
        return choices.join('|')
      }
      function solve(id: string, previous: State): Visit | undefined {
        if (--budget < 0 || id === skip || forbidden?.has(id) || !relevant.has(id)) return
        const missing: Gate[] = []
        const node = nodes.get(id)!
        const state = enter(node, previous, missing, mode)
        if (!state || (node.pick || id === start || mode !== 'strict') && !compatible(id, state, mode)) return
        if (id === targetId) return { node, state, missing, allowed: mode === 'all' ? allCounts.filter(n => state.orbOptions[n] !== -1) : allCounts }

        const key = (reverse.get(id)?.length ?? 0) > 1 ? signature(id, state) : undefined
        // A first visit (such as searching a room) can change the next
        // menu pass. Changing the last answer alone is not progress.
        let frame = id
        for (const { school, key } of projected.get(id)!) {
          if (!school && state.current[key] === key) frame += '|' + key
        }
        if (inStack.has(frame)) {
          cycleRoots.add(frame)
          return
        }
        if (key && memo.has(key)) {
          const cached = memo.get(key)
          return cached ? prepend(cached, state, missing) : undefined
        }
        inStack.add(frame)
        let result: Visit | undefined
        const question = after && node.edges.flatMap(branchHistory).find(g => g.school && state.school[g.key] === undefined)
        const branches: Visit[] = []
        const edges = node.sideExit || mode === 'strict' && node.menu && !after
          ? (budget === Infinity ? undefined : successful.get(id)) ?? preferred.get(id) ?? node.edges : node.edges
        for (const edge of edges) {
          if (edge.unresolved || !relevant.has(edge.to)) continue
          const edgeMissing: Gate[] = []
          const gate = question && branchHistory(edge).find(g => g.school && g.key === question.key)
          const before = gate ? { ...state, school: { ...state.school, [gate.key]: gate.accepts[0] } } : state
          const nextState = permits(edge.gates, before, edgeMissing, mode)
          if (!nextState) continue
          const next = solve(edge.to, nextState)
          if (!next) continue
          const branch = { node, state, next, edge, missing: edgeMissing.length ? [...edgeMissing, ...next.missing] : next.missing, allowed: next.allowed }
          // Reuse a successful detour when the first option failed, but always
          // replay its gates against the new history.
          if (mode === 'strict' && !after && node.menu && edge !== edges[0]) {
            successful.set(id, [edge, ...node.edges.filter(other => other !== edge)])
          }
          if (question) branches.push(branch)
          if (!result || cost(branch) < cost(result) ||
              (cost(branch) === cost(result) && branch.missing.length < result.missing.length)) {
            result = branch
          } else if (!question && mode === 'all' && JSON.stringify(result.missing) === JSON.stringify(branch.missing)) {
            // Different counter arms can jointly cover an entire interval.
            result.allowed = [...new Set([...result.allowed, ...branch.allowed])].sort((a, b) => a - b)
          }
          if (!question && (!cost(result) || mode === 'history')) break
          // Stop once the solution meets the necessary conditions' lower
          // bound and covers every initial count that can still succeed.
          if (!question && mode === 'all') {
            const facts = futureFacts(id)!
            const counts = facts.get(orbKey)
            const possible = allCounts.filter(n => state.orbOptions[n] !== -1 &&
              (!counts || counts.has(String(state.orbOptions[n]))))
            let bound = Number(!possible.includes(orbs))
            for (const [key, values] of facts) {
              if (key.startsWith('c:') && !values.has(String(Boolean(state.clears & flagBit(Number(key.slice(2))))))) bound++
            }
            if (cost(result) === bound && possible.every(n => result!.allowed.includes(n))) break
          }
        }
        if (question && result) {
          const common = result.allowed.filter(n => branches.every(branch => branch.allowed.includes(n)))
          const equivalent = common.length > 0 && branches.length === node.edges.length &&
            branches.every(branch => JSON.stringify(branch.missing) === JSON.stringify(result!.missing) &&
              branch.allowed.includes(orbs) === result!.allowed.includes(orbs)) &&
            new Set(branches.map(criticalChoices)).size === 1
          if (equivalent) {
            result.allowed = common
          } else {
            if (mode === 'strict') result = undefined
            else {
              const gate = branchHistory(result.edge!).find(g => g.school && g.key === question.key)!
              result = prepend(result, state, [gate])
            }
          }
        }
        inStack.delete(frame)
        cycleRoots.delete(frame)
        // A failed branch that hit an ancestor may work from a fresh
        // menu entry. Its failure is local to this recursion stack.
        if (key && budget >= 0 && (result || !cycleRoots.size)) memo.set(key, result ?? null)
        return result ? prepend(result, state, missing) : undefined
      }
      return (id: string, state: State, limit = Infinity) => {
        budget = limit
        const result = solve(id, state)
        return { result, limited: budget < 0 }
      }
    }
    const school = history.school ?? {}
    const current = knownStart ? {} : { ...history.current }
    if (!knownStart) for (const { school, key } of projected.get(start) ?? []) {
      if (!school && nodes.get(key)?.seen && dominates(after ? data.roots.after : data.roots.school, key, start)) {
        current[key] = key
      }
    }
    const initial = {
      current, school, orbs, clears,
      checked: 0n, orbOptions: allCounts,
    }
    const solve = solver('strict')
    const withHistory = solver('history')
    const first = solve(start, initial).result
    if (forbidden) return blank(first ? 'reachable' : 'unavailable')
    if (first && feasibilityOnly) return blank('reachable')
    if (!first) {
      const candidate = withHistory(start, initial).result ?? solver('all')(start, initial).result
      if (!candidate) return blank('unavailable')
      const blockers = [...new Map(candidate.missing.map(gate => [JSON.stringify(gate), gate])).values()]
      const allowed = candidate.allowed
      if (!allowed.includes(orbs)) {
        const minimum = allowed[0]
        const nearest = allowed.reduce((best, count) => Math.abs(count - orbs) < Math.abs(best - orbs) ? count : best)
        const maximum = allowed[allowed.length - 1]
        const requirement = allowed.length === MAX_ORBS - minimum + 1 ? { minimum }
          : minimum === 0 && allowed.length === maximum + 1 ? { maximum } : { exact: nearest }
        blockers.unshift({ kind: 'progress', matches: true, requirement: { kind: 'orbs', ...requirement } })
      }
      return blank('blocked', blockers)
    }

    const bypassed = new Set<string>()
    const checks: NonNullable<Plan['checks']> = []
    const path: string[] = []
    const choices: ChoiceStep[] = []
    const conditions: Plan['conditions'] = []
    const overlay = {
      nodes: new Set<string>(), edges: new Set<string>(), critical: new Set<string>(),
      traps: new Set<string>(), trapEdges: new Set<string>(),
    }
    let date: string | undefined
    let lastVisible: string | undefined
    for (let item: Visit | undefined = first; item; item = item.next) {
      const { node, edge } = item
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
        const transferred = after && branchHistory(edge).some(gate => gate.school && history.school?.[gate.key] !== undefined &&
          history.school[gate.key] === school[gate.key])
        if (edge.basis || transferred) {
          const prior = transferred || node.id === 'after_story_1540' ||
            edge.gates?.some(gate => gate.kind === 'clear')
          const skipped = branchHistory(edge).filter(gate =>
            !gate.school && gate.accepts.length > 1 && valueOf(gate, item.state) === null)
          conditions.push({
            skipped: skipped.map(gate => gate.key),
            node: node.id, branch: edge.to, basis: edge.basis ?? 'sourceGuard',
            modeled: transferred ? true : edge.modeled, prior, date,
          })
        }
      }
      const eventKey = targets.get(node.id)?.eventKey
      if (eventKey && (!keys.has(eventKey) || replay && node.id === targetId)) {
        conditions.push({ node: node.id, branch: node.id, basis: 'eventOutcome', date })
      }
      if (node.menu) inspect(item, date)
    }

    function inspect(item: Visit, date: string | undefined) {
      const { node, next } = item
      if (!next) return
      if (!next.node.pick) {
        // An uncarded exit links to the menu itself, never to the next day.
        choices.push({ menu: node.id, choice: node.id, date, kind: 'recommended', free: [], traps: [],
          unresolvedAlternatives: false, conditional: false })
        return
      }
      const [menu] = next.node.pick
      // Conditional menus omit unavailable destinations entirely.
      const options = node.edges.flatMap(edge => {
        if (nodes.get(edge.to)?.pick?.[0] !== menu || edge.to === next.node.id) return []
        const state = permits(edge.gates, item.state, [], 'strict')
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
          const skipped = [...planned].map(id => nodes.get(id)!.routeEffects).find(Boolean)?.split(',')
          if (compatible && exits?.every(effect => effect.startsWith('exit:') && skipped?.includes(effect))) {
            free.push(option.to)
          }
          continue
        }
        for (let follow: Visit | undefined = alternative; follow; follow = follow.next) {
          if (follow !== alternative && follow.node.routeEffects) break
          const shared = continuation.get(follow.node.id)
          if (shared && signature(follow.node.id, shared) === signature(follow.node.id, follow.state)) {
            free.push(option.to)
            break
          }
          if (follow.edge?.basis || follow.next?.node.pick) break
        }
      }
      const kind: ChoiceStep['kind'] = traps.length === options.length ? 'critical' : free.length === options.length ? 'free' : 'recommended'
      const step = { menu: node.id, choice: next.node.id, date, kind, free, traps, unresolvedAlternatives, conditional: false }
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
      choices.push(step)
    }

    for (const step of choices.filter(isKeyChoice)) {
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
        const attempt = solver('strict', step.menu)(start, initial, 500)
        step.conditional = !attempt.limited && Boolean(attempt.result)
      }
    }
    return { status: conditions.some(check => !check.modeled) ? 'conditional' : 'reachable', missing: [], path, choices, conditions, checks, overlay }
  }
  function wishForFuko(progress: readonly string[]) {
    if (progress.includes(plannerClearKey(32))) return
    if ([33, 10].some(flag => !progress.includes(plannerClearKey(flag)))) return targets.get(data.clears[32])
  }
  // Test the prefix independently of whether the requested ending survives.
  // Transferred answers belong to the run that cleared Nagisa.
  function canSkipHistory(gate: HistoryGate, start: string | undefined, progress: readonly string[]) {
    const end = gate.school ? data.clears[1] : start
    if (!end || dominates(sectionOf(end) === sectionOf(data.roots.after) ? data.roots.after : data.roots.school, gate.key, end)) return false
    if (search(end, progress, {}, true, { forbidden: new Set([gate.key]) }).status === 'reachable') return true

    // A result can follow a menu answer or an alternate history that bypasses
    // the whole scene. Test the same predicate at the merge only for menus
    // it checks. Ordinary plans still skip the scene.
    const node = nodes.get(end)!
    if (gate.school || node.pick || node.seen || node.award || node.gates || node.edges.length !== 1) return false
    const [exit] = node.edges
    if (exit.gates || exit.unresolved || (reverse.get(exit.to)?.length ?? 0) < 2) return false
    const parents = reverse.get(end)
    if (!parents || new Set(parents).size !== 1) return false
    const routes = nodes.get(parents[0])!.edges.flatMap(edge =>
      edge.to === end && edge.modeled && edge.basis === 'aggregate' && edge.gates ? [edge.gates] : [])
    return routes.some(route => route.some(g => g.kind === 'history' && g.key === gate.key)) &&
      search(exit.to, progress, {}, true, { forbidden: new Set([gate.key]), resumeRoutes: routes }).status === 'reachable'
  }

  // Keep the longest compatible prefix of the recorded run. Removing later
  // answers first also handles mutually exclusive paths through a guard.
  function rewind(target: string, progress: readonly string[], history: RunHistory, replay = false) {
    const trial = { start: history.start, current: { ...history.current }, school: { ...history.school } }
    for (const scope of ['current', 'school'] as const) {
      for (let i = data.nodes.length - 1; i >= 0; i--) {
        const key = data.nodes[i].id
        if (trial[scope][key] === undefined) continue
        delete trial[scope][key]
        const result = plan(target, progress, trial, replay)
        if (result.status === 'unavailable') continue
        return result.missing.find((g): g is HistoryGate =>
          g.kind === 'history' && Boolean(g.school) === (scope === 'school') && g.key === key)
      }
    }
  }
  function observationParent(id: string) {
    if (!nodes.get(id)?.seen) return
    return reverse.get(id)?.find(parent => !nodes.get(parent)?.menu && nodes.get(parent)!.edges.length > 1)
  }
  return { plan, resume, canHaveHistory, observationParent, sectionOf, canSkipHistory, rewind, wishForFuko }
}
