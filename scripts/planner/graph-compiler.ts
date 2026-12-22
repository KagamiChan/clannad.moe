import { liveQuestions, loadGuide } from './guide-loader.ts'
import type { ChoiceRef, ConditionFormula } from '@clannad/core/types'
import type {
  Gate,
  HistoryGate,
  PersistentGate,
  PlannerData,
  PlannerEdge,
  PlannerNode,
  PlannerTarget,
} from '@clannad/core/planner-types'
import type { StoredSection } from '@clannad/core/node-schema'

type Guide = ReturnType<typeof loadGuide>
type SourceNode = StoredSection['nodes'][number]
type Predicate = (matches: boolean) => HistoryGate[][]

function clear(flag: number, matches = true): PersistentGate {
  return { kind: 'clear', flag, matches }
}

function indexMenus(guide: Guide) {
  const choices = new Map<string, [string, string]>()
  const questions: PlannerData['questions'] = {}
  const seenKeys = new Set<string>()
  const exits = new Map<string, string | null>()
  const menuByParent = new Map<string, string>()
  const live = liveQuestions(guide.menuTable)
  for (const { menu, first } of live) {
    menuByParent.set(menu.parentId, first.parentId)
    const options = (questions[first.parentId] ??= [])
    for (const choice of menu.choices) {
      if (choice.outcome?.kind === 'exit') exits.set(menu.parentId, choice.nodeId)
      // A visit is the default answer for an uncarded exit. Entering
      // any carded option overwrites it, including on a retry.
      if (!choice.nodeId && choice.outcome?.kind === 'exit') {
        options.push(first.parentId)
        seenKeys.add(menu.parentId)
      }
      if (!choice.nodeId || choice.extra) continue
      const option = first.choiceNodes[choice.index] ?? choice.nodeId
      if (!options.includes(option)) options.push(option)
      choices.set(choice.nodeId, [first.parentId, option])
    }
  }
  return { choices, questions, seenKeys, exits, menuByParent }
}

function indexClearBindings(guide: Guide, source: StoredSection[]) {
  const { clears: bindings } = guide.saves
  const unlock = bindings.flatMap((c) => ('unlock' in c && c.unlock ? [clear(c.flag)] : []))
  const replayClear = bindings.find((c) => c.kind === 'clear' && c.replay)!.flag
  const spend = bindings.find((c) => c.kind === 'spend')!
  const awards = new Map(source.flatMap((section) => (section.clearAwards ?? []).map((award) => [award.cardId, award])))
  const clears: Record<number, string> = {}
  const earned = new Map<string, number>()
  for (const c of bindings) {
    if (c.kind === 'clear') {
      for (const id of c.endings) earned.set(id, c.flag)
      clears[c.flag] = c.endings[0]
    } else if (c.kind === 'counter') clears[c.flag] = c.guard
    else
      clears[c.flag] = [...awards.values()]
        .filter((a) => a.flag === c.flag)
        .map((a) => a.cardId)
        .sort()[0]
  }
  return { unlock, replayClear, spend, awards, clears, earned }
}

function indexEdges(source: StoredSection[], sourceNodes: Map<string, SourceNode>, menuByParent: Map<string, string>) {
  const links = new Map<string, string[]>()
  const retries = new Map<string, string>()
  const dayReturns = new Set<string>()
  for (const section of source) {
    for (const edge of section.edges) {
      // Variant wires describe the same menu outcomes, not automatic exits.
      if (edge.source === 'variant' && menuByParent.has(edge.from)) continue
      if (edge.source === 'retry') {
        retries.set(edge.from, edge.to)
        continue
      }
      // A menu return's wire to the day exit only reconnects the chart.
      // Keep ordinary continuations when a menu return is optional.
      if (
        sourceNodes.get(edge.to)?.dateRole === 'exit' &&
        sourceNodes.get(edge.from)?.jumps.some((jump) => jump.kind === 'menuReturn')
      ) {
        dayReturns.add(edge.from)
        continue
      }
      const list = links.get(edge.from) ?? []
      if (!list.includes(edge.to)) list.push(edge.to)
      links.set(edge.from, list)
    }
  }
  // Wire order carries no ranking. Prefer broader route introductions,
  // then a continuation without a further route split.
  const breadth = (id: string) => sourceNodes.get(id)!.routeBadges.filter((b) => b.effect === 'enter').length
  const nested = (id: string) =>
    breadth(id) > 0 &&
    links.get(id)?.some((to) => menuByParent.has(to) && links.get(to)?.every((option) => !breadth(option)))
  for (const list of links.values())
    list.sort((a, b) => breadth(b) - breadth(a) || Number(!!nested(b)) - Number(!!nested(a)) || a.localeCompare(b))
  return { links, retries, dayReturns }
}

function createPredicateCompiler(
  sections: string[],
  sourceNodes: Map<string, SourceNode>,
  sectionOf: Map<string, number>,
  choices: Map<string, [string, string]>,
  questions: PlannerData['questions'],
  seenKeys: Set<string>,
) {
  function school(test: SourceNode, ref: string): boolean {
    return sections[sectionOf.get(test.id)!] === 'after-story' && sections[sectionOf.get(ref)!] !== 'after-story'
  }
  function refId(ref: ChoiceRef): string {
    const index = sectionOf.get(ref.nodeId)
    if (index === undefined || sections[index] !== ref.sectionId) throw Error('Invalid planner reference ' + ref.nodeId)
    return ref.nodeId
  }
  function history(test: SourceNode, ref: string, skip: boolean): HistoryGate {
    const choice = choices.get(ref)
    if (!choice) throw Error('Planner cannot resolve choice ' + ref + ' at ' + test.id)
    return {
      kind: 'history',
      key: choice[0],
      accepts: skip ? [choice[1], null] : [choice[1]],
      school: school(test, ref) || undefined,
    }
  }
  function observation(test: SourceNode, ref: string, matches: boolean): HistoryGate {
    seenKeys.add(ref)
    return { kind: 'history', key: ref, accepts: [matches ? ref : null], school: school(test, ref) || undefined }
  }
  // Compile script predicates to parallel edges (OR) of history gates (AND).
  // A flag written by one option stays clear if its menu was skipped.
  function picked(id: string): Predicate {
    const gate = history(sourceNodes.get(id)!, id, false)
    return (matches) => [
      [
        matches
          ? gate
          : {
              ...gate,
              accepts: [...questions[gate.key].filter((option) => !gate.accepts.includes(option)), null],
            },
      ],
    ]
  }
  const not =
    (test: Predicate): Predicate =>
    (matches) =>
      test(!matches)
  const all =
    (...tests: Predicate[]): Predicate =>
    (matches) =>
      matches
        ? tests.reduce<HistoryGate[][]>(
            (paths, test) => paths.flatMap((path) => test(true).map((gates) => [...path, ...gates])),
            [[]],
          )
        : tests.flatMap((test) => test(false))
  const any = (...tests: Predicate[]) => not(all(...tests.map(not)))

  function compileFormula(node: SourceNode, formula: ConditionFormula): Predicate {
    switch (formula.kind) {
      case 'picked':
        return picked(refId(formula.ref))
      case 'observed':
        return (matches) => [[observation(node, refId(formula.ref), matches)]]
      case 'not':
        return not(compileFormula(node, formula.expr))
      case 'all':
        return all(...formula.items.map((item) => compileFormula(node, item)))
      case 'any':
        return any(...formula.items.map((item) => compileFormula(node, item)))
    }
  }

  const observed =
    (id: string): Predicate =>
    (matches) => [[observation(sourceNodes.get(id)!, id, matches)]]
  function condition(node: SourceNode): Predicate | undefined {
    if (node.repeatObservation) return observed(node.repeatObservation)
    if (node.conditionFormula) return compileFormula(node, node.conditionFormula)
    const stage = node.stageRule
    if (stage?.kind === 'reuse') return compileFormula(node, sourceNodes.get(stage.condition)!.conditionFormula!)
    if (stage?.kind === 'anyObserved') return any(...stage.nodes.map(observed))
    if (node.threshold) {
      const points = node.threshold.points.map((group) => any(...group.map(picked)))
      if (node.threshold.minimum !== points.length - 1) throw Error('Expected all but one point')
      return (matches) =>
        matches
          ? points.flatMap((_, i) => all(...points.filter((_, j) => j !== i))(true))
          : points.flatMap((a, i) => points.slice(i + 1).flatMap((b) => all(not(a), not(b))(true)))
    }
  }

  return { school, refId, history, observation, picked, not, all, any, compileFormula, observed, condition }
}

type PredicateCompiler = ReturnType<typeof createPredicateCompiler>

function compileTargetRules(
  targets: PlannerTarget[],
  sourceNodes: Map<string, SourceNode>,
  predicates: PredicateCompiler,
) {
  const { history, picked, not, all, any } = predicates
  // seen1001..1006, 1008 and 1009. Columns are F100, F101, F103 and F104.
  const maxed = new Map<string, Predicate>()
  for (const target of targets) {
    const rule = sourceNodes.get(target.id)!.targetRule
    if (!rule) continue
    if (rule.kind === 'choices') {
      const tests = rule.groups.map((group) => any(...group.map(picked)))
      if (rule.exactlyOne) {
        const [a, b] = rule.exactlyOne.map(picked)
        tests.push(any(all(a, not(b)), all(not(a), b)))
      }
      for (const id of rule.exclude ?? []) tests.push(not(picked(id)))
      const flag = rule.clear
      target.routes = all(...tests)(true).map((path) => (flag ? [clear(flag), ...path] : path))
      continue
    }
    const pranks = rule.rounds
    // Earlier panels record the option that advanced the day. A third
    // attempt at the same skill returns to the panel without raising it.
    for (const [day, row] of pranks.entries()) {
      for (const [column, choice] of row.entries()) {
        if (!choice) continue
        const earlier = pranks.slice(0, day).flatMap((row) => (row[column] ? [picked(row[column])] : []))
        if (earlier.length < 2) continue
        // At most one hit means every other day must have missed.
        maxed.set(choice, (matches) =>
          matches
            ? earlier.flatMap((a, i) => earlier.slice(i + 1).flatMap((b) => all(a, b)(true)))
            : earlier.flatMap((_, i) => all(...earlier.filter((_, j) => i !== j).map(not))(true)),
        )
      }
    }
    function schedules(levels: number[], day = 0): HistoryGate[][] {
      if (day === pranks.length) return [[]]
      return pranks[day].flatMap((choice, index) => {
        if (!choice || levels[index] === 2) return []
        const next = [...levels]
        next[index]++
        const gate = history(sourceNodes.get(choice)!, choice, false)
        return schedules(next, day + 1).map((rest) => [gate, ...rest])
      })
    }
    const required = rule.required.map((id) => history(sourceNodes.get(id)!, id, false))
    target.routes = schedules([0, 0, 0, 0]).map((schedule) => [...required, ...schedule])
  }
  return maxed
}

type AssemblyContext = {
  guide: Guide
  source: StoredSection[]
  sourceNodes: Map<string, SourceNode>
  sectionOf: Map<string, number>
  roots: { school: string; after: string }
  menus: ReturnType<typeof indexMenus>
  bindings: ReturnType<typeof indexClearBindings>
  graphEdges: ReturnType<typeof indexEdges>
  predicates: PredicateCompiler
  maxed: Map<string, Predicate>
}

function buildNodeGates(
  node: SourceNode,
  out: PlannerNode,
  ctx: AssemblyContext,
  spends: Map<number, PersistentGate[]>,
) {
  const { roots, menus, bindings, predicates } = ctx
  const gates: Gate[] = []
  if (node.id === roots.after) gates.push(...bindings.unlock)
  if (node.progressRequirement?.kind === 'orbs' && node.kind !== 'condition') {
    gates.push({ kind: 'progress', requirement: node.progressRequirement, matches: true })
  }
  if (node.choiceRef) gates.push(predicates.history(node, predicates.refId(node.choiceRef), !!node.includesSkipped))
  const exclusions = Array.isArray(node.unlessChoice) ? node.unlessChoice : node.unlessChoice ? [node.unlessChoice] : []
  for (const ref of exclusions) {
    const gate = predicates.history(node, predicates.refId(ref), false)
    gate.accepts = [...menus.questions[gate.key].filter((option) => !gate.accepts.includes(option)), null]
    // These exclusions are in the current run even on a loaded branch.
    delete gate.school
    gates.push(gate)
  }
  const award = bindings.awards.get(node.id)
  if (award) {
    const cost = award.flag === bindings.spend.flag
    if (cost) gates.push(...spends.get(award.flag)!)
    else gates.push(clear(award.flag, false))
    out.award = { flag: award.flag, orbs: cost ? -1 : 1 }
  }
  const flag = bindings.earned.get(node.id)
  if (flag) out.award = { flag, orbs: 0 }
  if (gates.length) out.gates = gates
}

function assembleNodes(ctx: AssemblyContext): PlannerNode[] {
  const { guide, source, sourceNodes, sectionOf, menus, graphEdges, predicates, maxed } = ctx
  const { choices, seenKeys, exits, menuByParent } = menus
  const { links, retries, dayReturns } = graphEdges
  const { school, refId, history, observation, picked, not, all, compileFormula, observed, condition } = predicates

  const searchReturns = new Map<string, string>()
  for (const node of sourceNodes.values())
    for (const jump of node.jumps)
      if (jump.kind === 'menuReturn' && sourceNodes.get(jump.target.nodeId)?.searchRooms)
        searchReturns.set(node.id, jump.target.nodeId)

  const spends = new Map<number, PersistentGate[]>()
  for (const node of sourceNodes.values()) {
    const guard = node.persistentGuard
    if (guard?.kind === 'spend')
      spends.set(guard.spent, [
        clear(guard.requires),
        clear(guard.spent, false),
        { kind: 'progress', requirement: { kind: 'orbs', minimum: 1 }, matches: true },
      ])
  }

  function persistent(node: SourceNode): PersistentGate[] | undefined {
    if (node.progressRequirement && node.kind === 'condition')
      return [{ kind: 'progress', requirement: node.progressRequirement, matches: true }]
    const guard = node.persistentGuard
    if (guard?.kind === 'flag') return [clear(guard.flag, !guard.absent)]
    if (guard?.kind === 'same') return persistent(sourceNodes.get(guard.condition)!)
    if (guard?.kind === 'spend') return spends.get(guard.spent)
  }

  function applyCondition(parent: SourceNode, child: SourceNode, edge: PlannerEdge) {
    const add = (gate: Gate) => (edge.gates ??= []).push(gate)
    if (!parent.conditionRef) {
      if (parent.conditionBasis) edge.basis = parent.conditionBasis
      return
    }
    // Visiting the father gates the follow-up menu. Its own answer is
    // checked separately by the child's choiceRef.
    if (parent.requiresVisit) {
      add(picked(parent.requiresVisit)(!child.skippedOnly)[0][0])
      return
    }
    if (child.choiceRef) return
    const ref = refId(parent.conditionRef)
    const question = menuByParent.get(ref)
    if (child.skippedOnly && question) {
      add({ kind: 'history', key: question, accepts: [null], school: school(child, ref) || undefined })
    } else if (guide.branches.has(child.id)) {
      const matches = guide.branches.get(child.id)!
      add(choices.has(ref) ? picked(ref)(matches)[0][0] : observation(child, ref, matches))
    } else edge.unresolved = true
  }

  const nodes: PlannerNode[] = []
  for (const section of source) {
    for (const node of section.nodes) {
      const endsRun = node.endingKind || node.terminal
      const successors = endsRun
        ? []
        : [
            ...(links.get(node.id) ?? []),
            ...node.jumps
              .filter(
                (jump) =>
                  jump.kind === 'transition' ||
                  (jump.kind === 'menuReturn' && !links.has(node.id) && !dayReturns.has(node.id)),
              )
              .map((jump) => jump.target.nodeId),
          ]
      const retry = retries.get(node.id)
      const search = searchReturns.get(node.id)
      const back = search ?? retry
      if (back) successors.push(back)
      // The same guard ran this morning (seen0421:22,196). A resumed run
      // can supply that single result instead of reconstructing both days.
      const check = condition(node)
      const guards = persistent(node)
      const edges = [...new Set(successors)].flatMap((to): PlannerEdge[] => {
        const child = sourceNodes.get(to)
        if (!child) throw Error('Unknown planner successor ' + to)
        if (back) {
          // seen6428:2882 bypasses the old building submenu only after both rooms.
          const test = search
            ? not(all(...sourceNodes.get(search)!.searchRooms!.map(observed)))
            : node.retryAfter
              ? all(...node.retryAfter.map(observed))
              : maxed.get(choices.get(node.id)![1])
          if (!test) {
            if (links.has(node.id)) throw Error('Missing retry predicate at ' + node.id)
            return [{ to }]
          }
          return test(to === back).map((gates) => ({ to, gates }))
        }
        if (guards) {
          const paths = guide.branches.get(to) ? [guards] : guards.map((gate) => [{ ...gate, matches: !gate.matches }])
          return paths.map((gates) => ({ to, gates, basis: node.conditionBasis ?? 'sourceGuard', modeled: true }))
        }
        const predicate =
          check ?? (child.requiresClause && compileFormula(node, guide.clauses.get(child.requiresClause)!))
        if (predicate) {
          const branch = check ? guide.branches.get(to) : true
          if (branch === undefined) throw Error('Missing script branch at ' + to)
          const paths = predicate(branch)
          if (child.skippedOnly && node.conditionFormula) {
            const context = node.conditionFormula.kind === 'any' && node.conditionFormula.contextChoice
            if (!context) throw Error('Missing formula menu at ' + node.id)
            const absent = { ...history(child, context, false), accepts: [null] }
            return paths.map((gates) => ({ to, gates: [...gates, absent], basis: node.conditionBasis, modeled: true }))
          }
          return paths.map((gates) => ({ to, gates, basis: node.conditionBasis, modeled: true }))
        }
        const edge: PlannerEdge = { to }
        if (node.kind === 'condition') applyCondition(node, child, edge)
        return [edge]
      })
      // The first prank menu has an uncarded exit wired directly to the next day.
      if (exits.has(node.id)) {
        const exit = exits.get(node.id)
        const edge = edges.find((e) => (exit ? e.to === exit : !choices.has(e.to)))
        if (!edge) throw Error('Missing menu exit at ' + node.id)
        edges.splice(edges.indexOf(edge), 1)
        edges.unshift(edge)
      }
      const out: PlannerNode = { id: node.id, section: sectionOf.get(node.id)!, edges }
      if (node.returnsToReducedMenu) out.returnsToReducedMenu = true
      if (node.priorRun) for (const edge of edges) edge.prior = true
      // Direct scene requests do not add endings to the public catalog.
      if (dayReturns.has(node.id) || node.sideTarget) out.sideTarget = true
      if (node.dateRole && node.dateRole !== 'exit') out.date = true
      if (node.visibility === 'hidden') out.hidden = true
      if (retry || (choices.has(node.id) && successors.some((to) => searchReturns.has(to)))) out.seen = true
      if (choices.has(node.id)) out.pick = choices.get(node.id)
      if (menuByParent.has(node.id)) out.menu = true
      const effects = node.routeBadges
        .filter((badge) => badge.effect === 'enter' || badge.effect === 'exit')
        .map((badge) => badge.effect + ':' + badge.key)
        .sort()
      if (effects.length) out.routeEffects = effects.join(',')
      buildNodeGates(node, out, ctx, spends)
      nodes.push(out)
    }
  }
  for (const node of nodes) if (seenKeys.has(node.id)) node.seen = true
  return nodes
}

function wireFirstClearRejoins(nodes: PlannerNode[]) {
  // Some routes go straight from an unrelated choice or condition to a
  // first-clear award. The VM still tests the flag immediately before the
  // write. Rejoin after the award unless the chart already splits on it.
  const byId = new Map(nodes.map((n) => [n.id, n]))
  const tested = new Set(
    nodes.flatMap((n) =>
      n.edges.flatMap((e) =>
        (e.gates ?? []).flatMap((g) => (g.kind === 'clear' && !g.matches ? [e.to + ':' + g.flag] : [])),
      ),
    ),
  )
  for (const node of nodes) {
    if (node.edges.length !== 1) continue
    const next = byId.get(node.edges[0].to)!
    if (next.award?.orbs !== 1 || tested.has(node.id + ':' + next.award.flag)) continue
    const flag = next.award.flag
    node.edges.push(...next.edges.map((e) => ({ ...e, gates: [clear(flag), ...(e.gates ?? [])] })))
  }
  return byId
}

export function generateGraph(guide = loadGuide()) {
  const sections = [...guide.sections.keys()]
  const source = [...guide.sections.values()]
  const sourceNodes = new Map(source.flatMap((section) => section.nodes.map((node) => [node.id, node])))
  const sectionOf = new Map(source.flatMap((section, index) => section.nodes.map((node) => [node.id, index])))
  const menus = indexMenus(guide)
  const bindings = indexClearBindings(guide, source)
  const roots = {
    school: source[0].nodes.find((node) => node.dateRole === 'entry')!.id,
    after: source
      .find((section) => section.sectionId === 'after-story')!
      .nodes.find((node) => node.dateRole === 'entry')!.id,
  }
  const targets: PlannerTarget[] = guide.targets.map((target) => ({ ...target }))
  const graphEdges = indexEdges(source, sourceNodes, menus.menuByParent)
  const predicates = createPredicateCompiler(
    sections,
    sourceNodes,
    sectionOf,
    menus.choices,
    menus.questions,
    menus.seenKeys,
  )
  for (const a of guide.achievements)
    if (a.kind === 'target' && a.independent) targets.push({ id: a.targetId, kind: 'achievement' })
  const maxed = compileTargetRules(targets, sourceNodes, predicates)
  const nodes = assembleNodes({
    guide,
    source,
    sourceNodes,
    sectionOf,
    roots,
    menus,
    bindings,
    graphEdges,
    predicates,
    maxed,
  })
  const byId = wireFirstClearRejoins(nodes)
  const { replayClear, spend, clears } = bindings
  const graph = {
    sections,
    roots,
    nodes,
    targets,
    questions: menus.questions,
    clears,
    schoolClear: guide.saves.school.requires,
    replayClear,
    spend,
  }
  void byId
  return { graph, source }
}
