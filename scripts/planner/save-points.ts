import { createPathPlanner, matchesSavePrefix } from '@clannad/core/path-planner'
import { MAX_ORBS, plannerClearKey, setOrbCount } from '@clannad/core/progress-keys'
import type {
  ForkAlternative,
  Gate,
  PlannerData,
  PlannerGraph,
  PlannerNode,
  SavePath,
  SavePoint,
} from '@clannad/core/planner-types'
import { historySets, type HistorySets } from './history-sets.ts'

type PathPlanner = ReturnType<typeof createPathPlanner>
type RunEntry = { progress: string[]; plan: ReturnType<PathPlanner['plan']> }
type TargetAnalysis = ReturnType<HistorySets['analyze']>

function selectStablePreferences(graph: PlannerGraph, nodes: Map<string, PlannerNode>): string[] {
  // Use stable witnesses for candidate splits, independent of editorial ranking.
  // Avoid committing to a route at multi-way or transferred decisions. Keep
  // graph order for shared route introductions instead of skipping them.
  const preferred: string[] = []
  for (const menu of graph.nodes) {
    if (!menu.menu) continue
    const arms = [...new Set(menu.edges.map((e) => nodes.get(e.to)!))]
    if (!arms.every((n) => n.routeEffects)) continue
    if (arms.length > 2 || graph.transfers?.keys.includes(menu.id)) {
      const skip = arms.find((n) => !n.routeEffects!.includes('enter:'))
      if (skip) preferred.push(skip.id)
    } else if (arms.some((n) => n.routeEffects!.split(',').filter((e) => e.startsWith('enter:')).length > 1)) {
      preferred.push(arms[0].id)
    }
  }
  return preferred
}

function computeSaveDates(graph: PlannerGraph, nodes: Map<string, PlannerNode>): Record<string, string> {
  const saveDates: Record<string, string> = {}
  // Branch subgraphs can be stored after later dates in the source array.
  for (const date of graph.nodes.filter((n) => n.date)) {
    const pending = new Set([date.id])
    for (const id of pending) {
      const node = nodes.get(id)!
      if (node.pick || node.menu || node.seen) saveDates[id] = date.id
      for (const edge of node.edges) {
        const next = nodes.get(edge.to)!
        if (!next.date && next.section === date.section) pending.add(next.id)
      }
    }
  }
  return saveDates
}

function discoverSplits(graph: PlannerGraph, planner: PathPlanner, unlocked: string[]) {
  const saveRequirements: PlannerData['saveRequirements'] = {}
  const runs = new Map<string, RunEntry>()
  const splits = new Map<string, Map<string, Record<string, SavePath>>>()
  for (const target of [...graph.targets].sort((a, b) => a.id.localeCompare(b.id))) {
    const section = planner.sectionOf(target.id)
    // Untracked scene variants do not justify a separate route replay.
    if (
      target.kind === 'bad' ||
      target.kind === 'achievement' ||
      section.startsWith('public/') ||
      (target.kind === 'event' && !target.eventKey && section !== 'after-story')
    )
      continue
    const starts =
      section === 'after-story'
        ? [unlocked, setOrbCount([...unlocked, plannerClearKey(graph.replayClear)], MAX_ORBS)]
        : [[]]
    for (let progress of starts) {
      let plan = planner.plan(target.id, progress)
      if (plan.status === 'blocked') {
        if (!saveRequirements[target.id]) saveRequirements[target.id] = plan.missing
        // Supply the planner's own prior-run prerequisites for gated awards.
        const school: Record<string, string | null> = {}
        for (const gate of plan.missing) {
          if (gate.kind === 'history' && gate.school) school[gate.key] = gate.accepts[0]
          if (gate.kind === 'clear' && gate.matches) progress = [...progress, plannerClearKey(gate.flag)]
          if (gate.kind === 'progress' && 'minimum' in gate.requirement) {
            progress = setOrbCount(progress, gate.requirement.minimum)
          }
        }
        plan = planner.plan(target.id, progress, { school })
      }
      if (!plan.path.length) throw Error('Missing save-point path for ' + target.id)
      runs.set(target.id, { progress, plan })
      const steps = plan.choices.filter((step) => step.kind === 'critical')
      for (const [index, step] of steps.entries()) {
        const choices = splits.get(step.menu) ?? new Map<string, Record<string, SavePath>>()
        const paths = choices.get(step.choice) ?? {}
        paths[target.id] = {
          section,
          individual:
            target.kind === 'event' ||
            (target.kind === 'orb' &&
              graph.targets.some((t) => t.kind === 'orb' && t.id !== target.id && planner.sectionOf(t.id) === section)),
          prior: [],
          alternatives: [],
          outcome: [],
          implied: [],
          followUp: index < steps.length - 1,
        }
        choices.set(step.choice, paths)
        splits.set(step.menu, choices)
      }
    }
  }

  const points = new Map<string, SavePoint>()
  for (const [menu, choices] of splits) {
    if (choices.size < 2) continue
    const section = planner.sectionOf(menu)
    const arms = graph.questions[menu]
      .filter((choice) => choices.has(choice))
      .map((choice) => ({ choice, targets: Object.keys(choices.get(choice)!).sort(), paths: choices.get(choice)! }))
    const routes = new Set(arms.flatMap((arm) => arm.targets.map(planner.sectionOf)))
    const scope = routes.size > 1 ? 'cross-route' : 'in-route'
    // Identical partitions share a target path, so retaining the first
    // critical menu in traversal order preserves the earliest mandatory split.
    const key = JSON.stringify([section, arms.map((arm) => arm.targets).sort()])
    if (!points.has(key)) points.set(key, { menu, section, scope, arms })
  }
  return { savePoints: [...points.values()], saveRequirements, runs }
}

function coverAlternatives(
  point: SavePoint,
  id: string,
  path: SavePath,
  prefix: string[],
  candidates: string[],
  checked: Set<string>,
  analysis: TargetAnalysis,
  nodes: Map<string, PlannerNode>,
  sets: HistorySets,
) {
  const { success, possible, witness } = analysis
  const { picked, invert, and } = sets
  // A choice common to every successful run matters only if some run
  // can reach this very menu without it. Keep implied answers
  // for the selected walkthrough’s earlier-choice check.
  const missing = (c: string) => invert(picked(c))
  for (const c of candidates) {
    if (possible(and(success, missing(c)))) continue
    if (possible(missing(c))) path.prior.push(c)
    else path.implied.push(c)
  }
  if (point.section.startsWith('public/')) path.outcome = path.prior.filter((c) => checked.has(nodes.get(c)!.pick![0]))
  const clause = (choices: string[]) => choices.map(picked).reduce(and, 1)
  const required = clause(path.prior)
  const failure = and(required, invert(success))
  if (!possible(failure)) return
  // Cover the remaining successful histories one witness at a time.
  // A conjunction is safe only when no failing prefix satisfies it.
  let remaining = success
  let run = prefix
  while (run.length) {
    let example = run.filter((c) => !path.prior.includes(c) && !path.implied.includes(c))
    const priority = (c: string) => {
      const key = nodes.get(c)!.pick![0]
      if (checked.has(key)) return 2
      return sets.depends(success, key) || nodes.get(c)!.edges.some((e) => sets.depends(success, e.to)) ? 1 : 0
    }
    const direct = example.filter(priority)
    if (!possible(and(failure, clause(direct)))) example = direct
    else if (possible(and(failure, clause(example)))) throw Error('Insufficient prefix for ' + id + ' at ' + point.menu)
    // Drop unrelated blocks first, preserving direct guard inputs over
    // incidental choices that happen to imply the same history.
    function minimize(block: string[]) {
      const trial = example.filter((x) => !block.includes(x))
      if (!possible(and(failure, clause(trial)))) example = trial
      else if (block.length > 1) {
        const mid = block.length >> 1
        minimize(block.slice(0, mid))
        minimize(block.slice(mid))
      }
    }
    minimize([...example].sort((a, b) => priority(a) - priority(b)))
    path.alternatives.push(example)
    remaining = and(remaining, invert(clause(example)))
    run = witness(remaining).map((visit) => visit.choice)
  }
  if (path.alternatives.every((group) => group.length === 1)) path.alternatives.sort()
  if (
    point.section.startsWith('public/') &&
    path.alternatives.every((group) =>
      group.every((c) => checked.has(nodes.get(c)!.pick![0]) || sets.depends(success, nodes.get(c)!.pick![0])),
    )
  ) {
    path.outcome.push(...path.alternatives.flat())
  }
}

function minimizeAlternatives(
  graph: PlannerGraph,
  planner: PathPlanner,
  nodes: Map<string, PlannerNode>,
  sets: HistorySets,
  runs: Map<string, RunEntry>,
  savePoints: SavePoint[],
) {
  const analyses = new Map<string, TargetAnalysis>()
  for (const point of savePoints) {
    if (point.section === 'after-story') continue
    const entries: {
      arm: SavePoint['arms'][number]
      id: string
      path: SavePath
      prefix: string[]
      candidates: string[]
      checked: Set<string>
      analysis: TargetAnalysis
    }[] = []
    const menuKeys = new Set<string>()
    for (const arm of point.arms)
      for (const [id, path] of Object.entries(arm.paths)) {
        const { progress, plan } = runs.get(id)!
        const at = plan.choices.find((step) => step.menu === point.menu && step.choice === arm.choice)!.visit
        const prefix = plan.path.slice(0, at).filter((c) => nodes.get(c)!.pick)
        const checked = new Set(
          plan.checks
            ?.filter((check) => check.at >= at && planner.sectionOf(plan.path[check.at]) === planner.sectionOf(id))
            .map((check) => check.gate.key),
        )
        for (const route of graph.targets.find((t) => t.id === id)?.routes ?? []) {
          for (const gate of route) if (gate.kind === 'history') checked.add(gate.key)
        }
        const analysis = sets.analyze(point.menu, arm.choice, id, progress)
        analyses.set(point.menu + '\0' + arm.choice + '\0' + id, analysis)
        // Any choice absent from a reverse-order winning witness is already
        // proven optional for this target, shrinking the projected key set.
        const rev = new Set(analysis.witness(analysis.success, true).map((visit) => visit.choice))
        const candidates = prefix.filter((c) => rev.has(nodes.get(c)!.pick![1]))
        sets.collectKeys(analysis.success, menuKeys)
        sets.collectKeys(analysis.visible, menuKeys)
        for (const c of candidates) menuKeys.add(nodes.get(c)!.pick![0])
        for (const c of prefix) {
          const key = nodes.get(c)!.pick![0]
          if (checked.has(key) || nodes.get(c)!.edges.some((e) => sets.depends(analysis.success, e.to))) {
            menuKeys.add(key)
          }
        }
        entries.push({ arm, id, path, prefix, candidates, checked, analysis })
      }
    sets.project(point.menu, menuKeys)
    for (const { id, path, prefix, candidates, checked, analysis } of entries) {
      coverAlternatives(point, id, path, prefix, candidates, checked, analysis, nodes, sets)
    }
  }
  return analyses
}

function closeDisplayedExamples(
  sets: HistorySets,
  runs: Map<string, RunEntry>,
  analyses: Map<string, TargetAnalysis>,
  savePoints: SavePoint[],
) {
  // A minimal winning condition at the save can omit the choices that
  // expose its own inputs. Close each displayed example over one real run.
  const access = new Map<string, Map<string, number>>()
  for (const point of savePoints)
    for (const arm of point.arms)
      for (const [id, path] of Object.entries(arm.paths)) {
        if (!path.prior.length && !path.alternatives.length) continue
        const { progress } = runs.get(id)!
        const { witness } =
          analyses.get(point.menu + '\0' + arm.choice + '\0' + id) ?? sets.analyze(point.menu, arm.choice, id, progress)
        const canonical = (group: string[]) => [...group].sort().join(',')
        const groups = [...path.alternatives].sort(
          (a, b) => a.length - b.length || canonical(a).localeCompare(canonical(b)),
        )
        const group = groups[0] ?? []
        function example(reverse: boolean) {
          const needed = new Set([...path.prior, ...group])
          const run = witness([...needed].map(sets.picked).reduce(sets.and, 1), reverse)
          for (const choice of needed) {
            if (!access.has(choice)) access.set(choice, sets.backward(choice, 1, undefined, true))
            const wins = access.get(choice)!
            for (const { choice: earlier, menu, matches } of run) {
              if (earlier === choice) break
              if (menu.edges.some((edge) => matches(sets.guards(edge.gates)) && !matches(wins.get(edge.to) ?? 0)))
                needed.add(earlier)
            }
          }
          return run.map((visit) => visit.choice).filter((c) => needed.has(c))
        }
        // Different menu orders can avoid optional encounters entirely.
        const first = example(false),
          last = example(true)
        path.example = first.length <= last.length ? first : last
      }
}

function probeReplayForks(
  graph: PlannerGraph,
  planner: PathPlanner,
  unlocked: string[],
  savePoints: SavePoint[],
  saveRequirements: PlannerData['saveRequirements'],
) {
  const fullOrbRequirements: Record<string, Gate[]> = {}
  // A repeat-only menu can require a prior clear even when its endings
  // are reachable by other paths. Probe the menu separately from its arms.
  const menus = savePoints.filter((point) => point.section === 'after-story')
  const menuPlanner = createPathPlanner({
    ...graph,
    targets: menus.map(({ menu }) => ({ id: menu, kind: 'event' })),
  })
  for (const point of menus) {
    const { menu } = point
    const gates = menuPlanner.plan(menu, unlocked).missing.filter((g) => g.kind !== 'history')
    if (!gates.length) continue
    saveRequirements[menu] = gates
    point.replay =
      gates.some((g) => g.kind === 'clear' && g.matches) &&
      gates.some((g) => g.kind === 'progress' && 'minimum' in g.requirement && g.requirement.minimum === MAX_ORBS)
    if (!point.replay) continue
    // At the full-orb replay fork only ending variants remain to replay.
    const repeat = setOrbCount(
      [
        ...unlocked,
        ...gates.flatMap((g) => (g.kind === 'clear' && g.matches ? [plannerClearKey(g.flag)] : [])),
        ...graph.targets.flatMap((t) => (t.kind === 'orb' && t.flag !== undefined ? [plannerClearKey(t.flag)] : [])),
      ],
      MAX_ORBS,
    )
    for (const arm of point.arms) {
      arm.targets = arm.targets.filter((id) => planner.plan(id, repeat, { start: arm.choice }).path.length > 0)
      arm.paths = Object.fromEntries(arm.targets.map((id) => [id, arm.paths[id]]))
      // A first full-orb run can force an ending before the replay menu.
      // Probe from the root so paths that bypass this fork remain available.
      for (const id of arm.targets) {
        const first = planner.resume(id, setOrbCount(unlocked, MAX_ORBS), {})
        fullOrbRequirements[id] = first.missing
      }
    }
  }
  return fullOrbRequirements
}

function collectSaveChoices(
  planner: PathPlanner,
  nodes: Map<string, PlannerNode>,
  savePoints: SavePoint[],
): PlannerData['saveChoices'] {
  const order = planner.playOrder()
  const saveChoices: PlannerData['saveChoices'] = {}
  for (const point of savePoints)
    for (const arm of point.arms)
      for (const path of Object.values(arm.paths)) {
        for (const id of [...path.prior, ...path.alternatives.flat(), ...(path.example ?? []), ...path.implied]) {
          saveChoices[id] = { pick: nodes.get(id)!.pick!, order: order.get(id)! }
        }
      }
  return saveChoices
}

export function deriveSavePoints(graph: PlannerGraph) {
  const nodes = new Map(graph.nodes.map((n) => [n.id, n]))
  const preferred = selectStablePreferences(graph, nodes)
  const planner = createPathPlanner({ ...graph, preferences: { preferred } })
  const unlocked =
    nodes.get(graph.roots.after)!.gates?.flatMap((g) => (g.kind === 'clear' ? [plannerClearKey(g.flag)] : [])) ?? []
  const saveDates = computeSaveDates(graph, nodes)
  const { savePoints, saveRequirements, runs } = discoverSplits(graph, planner, unlocked)
  const sets = historySets(graph)
  const analyses = minimizeAlternatives(graph, planner, nodes, sets, runs, savePoints)
  closeDisplayedExamples(sets, runs, analyses, savePoints)
  const fullOrbRequirements = probeReplayForks(graph, planner, unlocked, savePoints, saveRequirements)
  const saveChoices = collectSaveChoices(planner, nodes, savePoints)
  const forks = verifyForks(graph, savePoints, sets, runs)
  return { savePoints, saveRequirements, fullOrbRequirements, saveDates, saveChoices, forks }
}

// A strict plan witnesses the selected arm. Quantify over *all* states
// admitting that continuation and the other visible option, before either
// write. Conditional alternatives also require the displayed prefix. The
// canonical run checks applicability, never the implication itself.
export function verifyForks(
  graph: PlannerGraph,
  points: SavePoint[],
  sets = historySets(graph),
  runs?: ReadonlyMap<string, { plan: { path: string[] } }>,
) {
  const { analyze, and, invert, collectKeys, project } = sets
  const forks: NonNullable<PlannerGraph['forks']> = {}
  const nodes = new Map(graph.nodes.map((node) => [node.id, node]))
  for (const { menu, arms, scope: kind } of points) {
    // A catalog binding has no round number. Never promote a cyclic menu.
    const later = new Set(nodes.get(menu)!.edges.map((e) => e.to))
    for (const id of later) for (const edge of nodes.get(id)!.edges) later.add(edge.to)
    if (later.has(menu)) continue
    const candidates = arms.flatMap(({ choice, targets }) =>
      targets.map((target) => ({ choice, target, ...analyze(menu, choice, target, []) })),
    )
    const forkKeys = new Set<string>()
    for (const c of candidates) {
      collectKeys(c.success, forkKeys)
      collectKeys(c.visible, forkKeys)
    }
    for (const arm of arms)
      for (const path of Object.values(arm.paths))
        for (const id of [...path.prior, ...path.alternatives.flat()]) forkKeys.add(nodes.get(id)!.pick![0])
    const projected = project(menu, forkKeys)
    const results = new Map<number, boolean>()
    function possible(set: number) {
      if (!results.has(set)) results.set(set, projected.reachable(set))
      return results.get(set)!
    }
    for (const a of candidates) {
      const approved: ForkAlternative[] = []
      const goals = (forks[a.choice] ??= {})
      goals[a.target] = approved
      for (const arm of arms) {
        if (arm.choice === a.choice) continue
        const conditional: string[] = []
        const targets = candidates
          .filter((b) => {
            if (b.choice !== arm.choice || b.target === a.target) return false
            const scope = and(a.success, b.visible)
            if (!possible(scope)) return false
            const failure = invert(b.success)
            if (!possible(and(scope, failure))) return true
            // A route may need earlier choices that the selected goal leaves
            // open. Prove the implication under its displayed save conditions.
            const path = arm.paths[b.target]
            if (kind !== 'cross-route' || path.individual) return false
            const run = runs?.get(a.target)?.plan.path
            if (!run) return false
            const index = run.indexOf(menu)
            if (index < 0 || !matchesSavePrefix(path, new Set(run.slice(0, index)))) return false
            const groups = path.alternatives.length ? path.alternatives : [[]]
            const prefix = groups
              .map((group) => [...path.prior, ...group].map(sets.picked).reduce(and, 1))
              .reduce(sets.or, 0)
            const shared = and(scope, prefix)
            if (!possible(shared) || possible(and(shared, failure))) return false
            conditional.push(b.target)
            return true
          })
          .map((b) => b.target)
        if (targets.length) approved.push({ choice: arm.choice, targets, ...(conditional.length && { conditional }) })
      }
    }
  }
  return forks
}
