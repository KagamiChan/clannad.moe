import { historyDiagram, historyWrites, unknownAnswer } from './history-sets.ts'
import { allCounts, flagBit, forward, guard, initialState, updates, type State, type History } from './planner-transition.ts'
import { rankChoices, type Ranking } from './planner-ranking.ts'
import { countOrbs, MAX_ORBS, plannerClearKey, schoolClear, spend } from './save.ts'
import type {
  Gate, HistoryGate, PathOverlay, PlannerGraph, PlannerEdge, PlannerNode,
} from './planner-types.ts'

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

type Visit = { node: PlannerNode; state: State; next?: Visit; edge?: PlannerEdge; missing: Gate[]; allowed: number[] }
type Facts = Map<string, Set<string | null>>
const orbKey = 'orbs'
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
  const { key, accepts } = guard(gate)
  restrict(facts, gate.kind === 'history' ? (gate.school ? 's:' : 'r:') + key : key, accepts)
}

export function createPathPlanner(data: PlannerGraph, ranking: Ranking = 'normal') {
  const nodes = new Map(data.nodes.map(node => [node.id, node]))
  const reverse = new Map<string, string[]>()
  for (const node of data.nodes) for (const edge of node.edges) {
    const parents = reverse.get(edge.to) ?? []
    parents.push(node.id)
    reverse.set(edge.to, parents)
  }

  // A skipped menu is meaningful only where the script models a fallback.
  function branchHistory(edge: PlannerEdge) {
    return [...(edge.gates ?? []), ...(nodes.get(edge.to)?.gates ?? [])]
      .filter((gate): gate is HistoryGate => gate.kind === 'history')
  }
  const writes = historyWrites(data)
  const { writers, canHaveHistory } = writes
  const future = new Map<string, Set<string>>()
  function canWriteFrom(key: string, id: string) {
    if (!future.has(key)) {
      const reached = new Set(writers.get(key))
      for (const to of reached) for (const parent of reverse.get(to) ?? []) reached.add(parent)
      future.set(key, reached)
    }
    return future.get(key)!.has(id)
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

  // Feasibility queries omit checklist and overlay construction.
  function resume(target: string, progress: string[], history: RunHistory): Pick<Plan, 'status' | 'missing'> {
    return search(target, progress, history, false, { feasibilityOnly: true })
  }

  let sets: ReturnType<typeof historyDiagram> | undefined
  // At a mandatory cut after the last possible write, the recorded answers
  // already have their values at the save menu. Intersect them with the
  // winning suffix before checking the entire prefix as one run.
  function saveArm(target: string, progress: string[], option: string, recorded: History, history: RunHistory, prefix?: [string, number][]) {
    const choice = nodes.get(option)!
    const [key, value] = choice.pick!
    if (prefix && data.saveDiagram) {
      const goal = targets.get(target)!
      if (goal.eventKey && progress.includes(goal.eventKey) ||
          goal.kind === 'orb' && goal.flag !== undefined && progress.includes(plannerClearKey(goal.flag))) {
        return blank('collected')
      }
      if (!sets) {
        sets = historyDiagram(data, true, writes)
        sets.load(data.saveDiagram)
      }
      const answers = Object.keys(recorded)
      const start = history.start ?? data.roots.school
      const [end, success] = prefix.find(([id]) => id === key ||
        answers.every(k => !canWriteFrom(k, id)) && !dominates(data.roots.school, id, start))!
      let condition = success
      for (const [k, answer] of Object.entries(recorded)) condition = sets.and(condition, sets.equals(k, answer))
      const suffix = sets.backward(end, condition, start, true)
      let set = suffix.get(start) ?? 0
      if (start !== data.roots.school && set) {
        // Evaluate the strict suffix with only the answers known at resume.
        // Leave persistent gates symbolic until the same prefix supplies
        // both those gates and every answer the player recorded.
        const current = history.current ?? {}
        for (const k of writers.keys()) {
          if (!canHaveHistory(k, start)) continue
          const inferred = k !== start && nodes.get(k)?.seen && dominates(data.roots.school, k, start)
          const answer = current[k] === undefined ? (inferred ? k : unknownAnswer) : current[k]
          if (!sets.domains.get(k)!.includes(answer)) return blank('unavailable')
          set = sets.before(set, k, answer)
        }
        for (const [k, answer] of Object.entries(current)) {
          if (writers.has(k)) set = sets.and(set, sets.equals(k, answer))
          else if (answer !== null) return blank('unavailable')
        }
        set = sets.backward(start, set, undefined, true, true).get(data.roots.school) ?? 0
      }
      return blank(sets.matches(set, progress) ? 'reachable' : 'unavailable')
    }
    const routes = (targets.get(target)?.routes ?? [[]]).map(route =>
      [...route, { kind: 'history' as const, key, accepts: [value] }])
    return search(target, progress, history, false, {
      feasibilityOnly: true, resumeRoutes: routes, arm: choice, recorded: recordedGates(recorded),
    })
  }
  const transfers = new Map<string, boolean>()
  function recordedGates(history: History): HistoryGate[] {
    return Object.entries(history).map(([key, value]) => ({ kind: 'history', key, accepts: [value] }))
  }
  function schoolRun(answers: History, evidence: State['evidence']) {
    const index = data.transfers
    if (index && Object.keys(answers).every(key => index.keys.includes(key))) {
      return index.runs.some(run => run.every(({ key, accepts }) => {
        const answer = answers[key]
        const required = evidence['s:' + key]
        return answer === undefined ? !required || required.some(v => accepts.includes(v))
          : accepts.includes(answer) && (!required || required.includes(answer))
      }))
    }
    const end = data.clears[schoolClear]
    if (!end) return false
    const gates = recordedGates(answers)
    for (const [name, accepts] of Object.entries(evidence)) {
      if (name.startsWith('s:')) gates.push({ kind: 'history', key: name.slice(2), accepts })
    }
    const key = JSON.stringify(gates)
    if (!transfers.has(key)) transfers.set(key, search(end, [], {}, false, {
      forbidden: new Set(), resumeRoutes: [gates],
    }).status === 'reachable')
    return transfers.get(key)!
  }

  function search(
    targetId: string, progress: readonly string[], history: RunHistory, replay: boolean,
    { forbidden, resumeRoutes, feasibilityOnly, join, arm, recorded = [] }: {
      arm?: PlannerNode; recorded?: HistoryGate[]
      join?: (state: State) => boolean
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
    const entryGates = (node: PlannerNode) => node === arm ? [...(node.gates ?? []), ...recorded] : node.gates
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

    // For save hints only, collapse detours that must rejoin
    // without changing a future guard or crossing the requested answer.
    const bypass = new Map<string, string>()
    if (arm && after && data.transfers) {
      const runs = data.transfers.runs
      const live = new Set([...goalKeys, ...recorded.map(g => 'r:' + g.key)])
      let schoolLive = [...goalKeys].some(k => k.startsWith('s:'))
      // Over-approximate the rows reaching each fork by ignoring progress
      // and current choices. A skipped school menu may be impossible only
      // in combination with another transferred answer on this path.
      function possible(at: string, run: HistoryGate[]): boolean {
        const pending = new Set([at])
        for (const id of pending) {
          if (id === start) return true
          for (const parent of reverse.get(id) ?? []) {
            if (nodes.get(parent)!.edges.some(edge => edge.to === id && branchHistory(edge).every(g =>
              !g.school || run.every(r => r.key !== g.key || r.accepts.some(v => g.accepts.includes(v)))))) pending.add(parent)
          }
        }
        return false
      }
      function total(id: string, gates: Gate[][]) {
        if (gates.every(g => !g.length)) return true
        const test = gates[0][0]
        if (test?.kind !== 'history' || gates.some(([g, ...rest]) => rest.length || g?.kind !== 'history' ||
          g.school !== test.school || g.key !== test.key)) return false
        if (test.school ? schoolLive : canHaveHistory(test.key, start)) return false
        const values = data.questions[test.key] ?? [test.key]
        const covers = (v: string | null) => gates.some(([g]) => g.kind === 'history' && g.accepts.includes(v))
        if (!values.every(covers)) return false
        if (covers(null)) return true
        if (!test.school) return data.questions[test.key] && dominates(start, test.key, id)
        return runs.every(run => run.some(g => g.key === test.key && !g.accepts.includes(null)) ||
          !possible(id, run))
      }
      const suffix = new Map<string, string>()
      function simplify(id: string): string {
        if (suffix.has(id)) return suffix.get(id)!
        suffix.set(id, id)
        const node = nodes.get(id)!
        if (id === targetId || node === arm || !node.edges.length) return id
        const children = node.edges.map(e => simplify(e.to))
        const gates = node.edges.map(e => [...(e.gates ?? []), ...(nodes.get(e.to)!.gates ?? [])])
        const [next] = children
        if (children.every(c => c === next) && !node.edges.some(e => e.unresolved) &&
            !entryGates(nodes.get(next)!)?.length && total(id, gates)) {
          bypass.set(id, next)
          if (!updates(node).some(op => op.kind === 'award' || live.has('r:' + op.key))) {
            suffix.set(id, next)
          }
        } else for (const g of gates.flat()) if (g.kind === 'history') {
          if (g.school) schoolLive = true
          else live.add('r:' + g.key)
        }
        return suffix.get(id)!
      }
      simplify(start)
    }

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
      }
      for (const parent of reverse.get(id) ?? []) {
        if (parent === targetId) continue
        const keys = relevant.get(parent)!
        const direct = bypass.get(parent)
        if (direct) {
          for (const k of relevant.get(direct)!) keys.add(k)
          continue
        }
        const oldSize = keys.size
        const edgeGates = nodes.get(parent)!.edges.filter(edge => edge.to === id).flatMap(edge => edge.gates ?? [])
        for (const gate of [...(entryGates(node) ?? []), ...edgeGates]) {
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

    const preferred = rankChoices(nodes, order, after, ranking)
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
      branches: for (const edge of nodes.get(id)!.edges) {
        if (!relevant.has(edge.to) || edge.unresolved && (forbidden || arm)) continue
        const next = futureFacts(edge.to)
        if (!next) continue
        const child = nodes.get(edge.to)!
        const before = new Map(next)
        if (!join || child.id !== targetId) for (const op of [...updates(child)].reverse()) {
          const key = op.kind === 'award' ? op.key : 'r:' + op.key
          const accepts = before.get(key)
          if (accepts && !accepts.has(op.value)) continue branches
          before.delete(key)
          const need = before.get(orbKey)
          if (op.kind === 'award' && need) before.set(orbKey, new Set(allCounts.filter(count =>
            need.has(String(count)) || need.has(String(op.counts[count]))).map(String)))
        }
        // A back edge cut by this pass may visit a required option before
        // the menu's final answer. The forward search checks the actual visit.
        if (child.menu) for (const v of visits) {
          if (canHaveHistory(v, child.id) && canHaveHistory(child.id, v)) before.delete('r:' + v)
        }
        for (const gate of [...(edge.gates ?? []), ...(entryGates(child) ?? [])]) addFact(before, gate)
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
            : key.startsWith('clear:') ? state.clears & flagBit(Number(key.slice(6))) ? 'yes' : null
            : keys.has(key) ? 'yes' : null
          if (!values.has(value)) return false
        }
      }
      return true
    }

    const { enter, leave, permits } = forward(keys, valueOf)

    const signature = (id: string, state: State) => {
      let result = id + '|' + state.orbs + '|' + state.clears + '|' + state.checked
      if (!knownStart) result += '|' + initial.orbs + '|' + initial.clears
      if (!knownStart || after) result += JSON.stringify(state.evidence)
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
            const state = leave(edge, item.state, [], mode)
            if (edge.unresolved || !state || !solve(edge.to, state)) choices.push(edge.to)
          }
        }
        return choices.join('|')
      }
      function solve(id: string, previous: State): Visit | undefined {
        if (--budget < 0 || id === skip || forbidden?.has(id) || !relevant.has(id)) return
        const missing: Gate[] = []
        const node = nodes.get(id)!
        if (id === targetId && join) {
          if (!permits(routes![0], previous, [], 'strict') || !join(previous)) return
          return { node, state: previous, missing, allowed: allCounts }
        }
        if (node === arm && !permits(recorded, previous, [], 'strict')) return
        let state = enter(node, previous, missing, mode, relevant.get(id))
        if (state && id === targetId && routes) {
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
        if (!state || (node.pick || id === start || mode !== 'strict') && !compatible(id, state, mode)) return
        if ((id === targetId || !knownStart && !after && missing.length) && !connected(state)) return
        if (id === targetId) return { node, state, missing, allowed: mode === 'all' ? allCounts.filter(n => state.orbOptions[n] !== -1) : allCounts }

        const direct = bypass.get(id)
        if (direct) {
          const next = solve(direct, state)
          return next && { node, state, next, missing: [...missing, ...next.missing], allowed: next.allowed }
        }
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
        const question = after && node.edges.flatMap(branchHistory).find(g =>
          g.school && state.school[g.key] === undefined && !state.evidence['s:' + g.key])
        const branches: Visit[] = []
        const edges = mode === 'strict' && node.menu
          ? (budget === Infinity ? undefined : successful.get(id)) ?? preferred.get(id) ?? node.edges : node.edges
        for (const edge of edges) {
          if (!relevant.has(edge.to) || edge.unresolved && (forbidden || arm)) continue
          const edgeMissing: Gate[] = []
          const gate = question && branchHistory(edge).find(g => g.school && g.key === question.key)
          const before = gate ? { ...state, evidence: { ...state.evidence, ['s:' + gate.key]: gate.accepts } } : state
          const nextState = leave(edge, before, edgeMissing, mode)
          if (!nextState || !knownStart && !after && edgeMissing.length && !connected(nextState)) continue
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
          if (join || !question && (!cost(result) || mode === 'history')) break
          // Stop once the solution meets the necessary conditions' lower
          // bound and covers every initial count that can still succeed.
          if (!question && mode === 'all' && edges.length > 1 && edge !== edges.at(-1)) {
            const facts = futureFacts(id)!
            const counts = facts.get(orbKey)
            const possible = allCounts.filter(n => state.orbOptions[n] !== -1 &&
              (!counts || counts.has(String(state.orbOptions[n]))))
            let bound = Number(!possible.includes(orbs))
            for (const [key, values] of facts) {
              if (key.startsWith('clear:') && !values.has(state.clears & flagBit(Number(key.slice(6))) ? 'yes' : null)) bound++
            }
            if (cost(result) === bound && possible.every(n => result!.allowed.includes(n))) break
          }
        }
        if (question && result && !join) {
          const common = result.allowed.filter(n => branches.every(branch => branch.allowed.includes(n)))
          const covered = node.edges.every(edge => {
            if (branches.some(b => b.edge === edge)) return true
            const gate = branchHistory(edge).find(g => g.school && g.key === question.key)
            return gate && !schoolRun(state.school, { ...state.evidence, ['s:' + gate.key]: gate.accepts })
          })
          const equivalent = common.length > 0 && covered &&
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
    const current = knownStart ? {} : Object.fromEntries(Object.entries(history.current ?? {})
      .filter(([key]) => !after || sectionOf(key) === sectionOf(start)))
    if (!knownStart) for (const { school, key } of projected.get(start) ?? []) {
      if (!school && key !== start && current[key] === undefined && nodes.get(key)?.seen && dominates(after ? data.roots.after : data.roots.school, key, start)) {
        current[key] = key
      }
    }
    let initial = initialState(orbs, clears, current, school)
    // Validate the whole conjunction, including facts no longer live in
    // the suffix. The join is immediately before the resume node's entry.
    const joins = new Map<string, boolean>()
    // Suffix evidence is already checked above the join. Only a prefix
    // with school gates can further constrain the transferred answers.
    let prefixSchool = false
    if (after && !knownStart) {
      const ancestors = new Set([start])
      for (const id of ancestors) for (const parent of reverse.get(id) ?? []) {
        ancestors.add(parent)
        for (const edge of nodes.get(parent)!.edges) {
          if (edge.to === id) for (const g of branchHistory(edge)) if (g.school) prefixSchool = true
        }
      }
    }
    function connected(state: State) {
      if (after && !schoolRun(state.school, state.evidence)) return false
      if (knownStart) return true
      const required = recordedGates(current)
      for (const [key, values] of futureFacts(start) ?? []) {
        if (key.startsWith('r:') && !updates(nodes.get(start)!).some(op => 'r:' + op.key === key)) {
          required.push({ kind: 'history', key: key.slice(2), accepts: [...values] })
        }
      }
      for (const [name, accepts] of Object.entries(state.evidence)) {
        if (name.startsWith('r:')) required.push({ kind: 'history', key: name.slice(2), accepts })
      }
      const key = JSON.stringify([required, prefixSchool ? state.evidence : null, initial.orbs, String(initial.clears)])
      if (!joins.has(key)) {
        const prefix = search(start, [...keys], { school: state.school }, false, {
          forbidden: new Set(), resumeRoutes: [required],
          join(entry) {
            if (entry.orbs !== initial.orbs || entry.clears !== initial.clears) return false
            if (!after) return true
            const evidence = { ...entry.evidence }
            for (const [key, values] of Object.entries(state.evidence)) {
              evidence[key] = evidence[key]?.filter(value => values.includes(value)) ?? values
            }
            return schoolRun(state.school, evidence)
          },
        })
        joins.set(key, prefix.status === 'reachable')
      }
      return joins.get(key)!
    }

    // Propagate persistent progress through the prefix without branching on
    // answers. This is a candidate set only. connected checks the exact run.
    function entries() {
      if (knownStart || !relevant.has(start)) return [initial]
      const ancestors = new Set(reverse.get(start))
      for (const id of ancestors) for (const parent of reverse.get(id) ?? []) ancestors.add(parent)
      if (![...ancestors].some(id => nodes.get(id)?.award)) return [initial]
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
        const next = enter({ ...node, gates: node.gates?.filter(persistent) }, state, [], 'strict', new Set())
        if (!next) continue
        for (const edge of node.edges) {
          if ((edge.to === start || ancestors.has(edge.to)) && permits(edge.gates?.filter(persistent), next, [], 'strict')) {
            pending.push([edge.to, next])
          }
        }
      }
      return result
    }
    const candidates = entries()
    function run(mode: 'strict' | 'history' | 'all') {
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
    if (forbidden) return blank(first ? 'reachable' : 'unavailable')
    if (!first && arm && !after) return blank('unavailable')
    if (first && feasibilityOnly) {
      for (let visit: Visit | undefined = first; visit; visit = visit.next) {
        if (visit.edge?.unresolved) return blank('conditional')
      }
      return blank('reachable')
    }
    if (!first) {
      if (!knownStart && !candidates.some(entry => {
        initial = entry
        return connected(entry)
      })) return blank('unavailable')
      const candidate = run('history') ?? run('all')
      if (!candidate) return blank('unavailable')
      const blockers = [...new Map(candidate.missing.map(gate =>
        [gate.kind === 'history' ? (gate.school ? 's:' : 'r:') + gate.key : JSON.stringify(gate), gate])).values()]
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
        if (edge.unresolved || edge.basis || transferred) {
          const prior = transferred || edge.prior ||
            edge.gates?.some(gate => gate.kind === 'clear')
          const skipped = branchHistory(edge).filter(gate =>
            !gate.school && gate.accepts.length > 1 && valueOf(gate, item.state) === null)
          conditions.push({
            skipped: skipped.map(gate => gate.key),
            node: node.id, branch: edge.to, basis: edge.basis ?? 'sourceGuard',
            modeled: edge.unresolved ? undefined : transferred ? true : edge.modeled, prior, date,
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
    if (progress.includes(plannerClearKey(spend.flag))) return
    if (spend.enables!.some(flag => !progress.includes(plannerClearKey(flag)))) return targets.get(data.clears[spend.flag])
  }
  // A player may report a real skip even if it rules out this ending.
  function canSkipHistory(gate: HistoryGate, start: string | undefined, progress: readonly string[], history: RunHistory = {}) {
    const end = gate.school ? data.clears[schoolClear] : start
    if (!end) return false
    const recorded = gate.school ? history.school : history.current
    return search(end, gate.school ? [] : progress, gate.school ? {} : { school: history.school }, false, {
      forbidden: new Set([gate.key]), resumeRoutes: [recordedGates({ ...recorded, [gate.key]: null })],
      join: entry => gate.school || sectionOf(end) !== sectionOf(data.roots.after) ||
        schoolRun(entry.school, entry.evidence),
    }).status === 'reachable'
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
  return { plan, resume, dominates, saveArm, canHaveHistory, observationParent, sectionOf, canSkipHistory, rewind, wishForFuko }
}
