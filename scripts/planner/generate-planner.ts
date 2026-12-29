import { historyDiagram } from './history-diagram.ts'
import { projectEndingSummaries } from '@clannad/core/ending-projection'
import { resolveConditionBasis } from '@clannad/core/condition-formula'
import { flagBit, forward, initialState, updates, type State, type Value } from '@clannad/core/planner-transition'
import { createPathPlanner, matchesSavePrefix } from '@clannad/core/path-planner'
import { liveQuestions, loadGuide, type SaveBindings } from './guide-loader.ts'
import { achievementKey, countOrbs, MAX_ORBS, plannerClearKey, setOrbCount } from '@clannad/core/progress-keys'
import type { ChoiceRef, ConditionFormula } from '@clannad/core/types'
import type {
  ForkAlternative,
  Gate,
  HistoryGate,
  PersistentGate,
  SavePath,
  PlannerData,
  PlannerGraph,
  SavePoint,
  PlannerEdge,
  PlannerNode,
} from '@clannad/core/planner-types'

import type { StoredSection } from '@clannad/core/node-schema'

type SourceNode = StoredSection['nodes'][number]

function clear(flag: number, matches = true): PersistentGate {
  return { kind: 'clear', flag, matches }
}

// Only an unconditional first-clear award can stand in for a Good Ending.
// A separate ending clear takes precedence over an accompanying orb.
export function deriveClearEndings(summaries: PlannerData['endingSummaries'], saves: SaveBindings) {
  const endings = new Map<number, string[]>()
  const explicit = new Set<string>()
  for (const c of saves.clears) {
    if (c.kind !== 'clear') continue
    endings.set(c.flag, c.endings)
    for (const id of c.endings) explicit.add(id)
  }
  for (const summary of summaries) {
    if (summary.endingKind !== 'good' || explicit.has(summary.id)) continue
    const awards = summary.awards.filter((a) => a.firstClearOnly)
    if (!awards.length) continue
    const flag = awards[0].flag
    if (awards.length !== 1 || endings.has(flag)) throw Error('Ambiguous orb ending ' + summary.id)
    endings.set(flag, [summary.id])
  }
  return endings
}

export function deriveCompletionKeys(
  graph: Pick<PlannerData, 'targets' | 'endingSummaries'>,
  guide = loadGuide(),
): PlannerData['completionKeys'] {
  const { marks } = deriveProgressBindings(graph, guide)
  return Object.fromEntries(graph.targets.map(({ id }) => [id, [marks[id] ?? id]]))
}

export function deriveProgressBindings(
  graph: Pick<PlannerData, 'targets' | 'endingSummaries'>,
  guide: ReturnType<typeof loadGuide>,
) {
  const endings = deriveClearEndings(graph.endingSummaries, guide.saves)
  const marks: Record<string, string> = {}
  for (const target of graph.targets) {
    if (target.eventKey) marks[target.id] = target.eventKey
    if (target.kind === 'orb' && target.flag !== undefined) marks[target.id] = plannerClearKey(target.flag)
  }
  for (const [flag, ids] of endings) {
    // A shared clear cannot identify which ending was played.
    if (ids.length === 1) marks[ids[0]] = plannerClearKey(flag)
  }
  // The replay menu opens before the True End achievement is awarded.
  const replay = guide.saves.clears.find((c) => c.kind === 'clear' && c.replay)
  for (const a of guide.achievements) {
    if (a.kind === 'target' && (a.independent || (replay?.kind === 'clear' && replay.endings.includes(a.targetId))))
      marks[a.targetId] = achievementKey(a.id)
  }
  const wishes = graph.endingSummaries.filter((s) => s.endingKind === 'wish').map((s) => s.id)
  return { marks, wishes }
}

export function generatePlanner(guide = loadGuide()): PlannerData {
  const { graph } = generateGraph(guide)
  const compiled = { ...graph, transfers: historySets(graph).schoolTransfers() }
  const completionKeys = deriveCompletionKeys(graph, guide)
  const { schoolOrder, afterOrbOrder, ...preferences } = guide.preferences
  const trueEnd = graph.clears[graph.replayClear]
  const campaignPolicy = {
    schoolOrder,
    afterOrbOrder,
    refresh: graph.clears[graph.schoolClear],
    wish: graph.clears[graph.spend.flag],
    trueEnd,
    completionKey: completionKeys[trueEnd][0],
  }
  return { ...compiled, ...deriveSavePoints(compiled), completionKeys, preferences, campaignPolicy }
}

export function generateGraph(guide = loadGuide()) {
  const sections = [...guide.sections.keys()]
  const source = [...guide.sections.values()]
  const sourceNodes = new Map(source.flatMap((section) => section.nodes.map((node) => [node.id, node])))
  const sectionOf = new Map(source.flatMap((section, index) => section.nodes.map((node) => [node.id, index])))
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
  const { clears: bindings } = guide.saves
  const counterFlags = new Set(bindings.filter((c) => c.kind === 'counter').map((c) => c.flag))
  const basisOf = (node: SourceNode) => resolveConditionBasis(node, counterFlags)
  const unlock = bindings.flatMap((c) => ('unlock' in c && c.unlock ? [clear(c.flag)] : []))
  const replayClear = bindings.find((c) => c.kind === 'clear' && c.replay)!.flag
  const spend = bindings.find((c) => c.kind === 'spend')!
  const awards = new Map(source.flatMap((section) => (section.clearAwards ?? []).map((award) => [award.cardId, award])))
  const clears: Record<number, string> = {}
  const clearTargets: Record<number, string[]> = {}
  const earned = new Map<string, number>()
  for (const c of bindings) {
    if (c.kind === 'clear') {
      for (const id of c.endings) earned.set(id, c.flag)
      clears[c.flag] = c.endings[0]
      if (c.endings.length > 1) clearTargets[c.flag] = [...c.endings]
    } else if (c.kind === 'counter') clears[c.flag] = c.guard
    else
      clears[c.flag] = [...awards.values()]
        .filter((a) => a.flag === c.flag)
        .map((a) => a.cardId)
        .sort()[0]
  }

  const roots = {
    school: source[0].nodes.find((node) => node.dateRole === 'entry')!.id,
    after: source
      .find((section) => section.sectionId === 'after-story')!
      .nodes.find((node) => node.dateRole === 'entry')!.id,
  }
  const targets = guide.targets.map((target) => ({ ...target }))
  const nodes: PlannerNode[] = []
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
  // Compile script predicates to parallel edges (OR) of gates (AND).
  // A flag written by one option stays clear if its menu was skipped.
  type Predicate = (matches: boolean) => Gate[][]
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
  function mergeGates(left: Gate[], right: Gate[]): Gate[] | null {
    const out = [...left]
    for (const gate of right) {
      if (gate.kind !== 'history') {
        out.push(gate)
        continue
      }
      const i = out.findIndex((g) => g.kind === 'history' && g.key === gate.key && !!g.school === !!gate.school)
      const previous = out[i]
      if (!previous || previous.kind !== 'history') {
        out.push(gate)
        continue
      }
      const accepts = previous.accepts.filter((v) => gate.accepts.includes(v))
      if (!accepts.length) return null
      out[i] = { ...previous, accepts }
    }
    return out
  }
  function combinations<T>(items: T[], k: number, start = 0): T[][] {
    if (k === 0) return [[]]
    const out: T[][] = []
    for (let i = start; i <= items.length - k; i++) {
      for (const rest of combinations(items, k - 1, i + 1)) out.push([items[i], ...rest])
    }
    return out
  }
  const all =
    (...tests: Predicate[]): Predicate =>
    (matches) =>
      matches
        ? tests.reduce<Gate[][]>(
            (paths, test) =>
              paths.flatMap((path) =>
                test(true).flatMap((gates) => {
                  const merged = mergeGates(path, gates)
                  return merged ? [merged] : []
                }),
              ),
            [[]],
          )
        : tests.flatMap((test) => test(false))
  const any = (...tests: Predicate[]) => not(all(...tests.map(not)))
  const atLeast =
    (minimum: number, ...tests: Predicate[]): Predicate =>
    (matches) =>
      matches
        ? combinations(tests, minimum).flatMap((subset) => all(...subset)(true))
        : combinations(tests.map(not), tests.length - minimum + 1).flatMap((subset) => all(...subset)(true))

  function compileFormula(node: SourceNode, formula: ConditionFormula): Predicate {
    switch (formula.kind) {
      case 'picked':
        return picked(refId(formula.ref))
      case 'observed':
        return (matches) => [[observation(node, refId(formula.ref), matches)]]
      case 'flag':
        return (matches) => [[clear(formula.flag, matches)]]
      case 'orbs':
        return (matches) => [[{ kind: 'progress', requirement: formula, matches }]]
      case 'not':
        return not(compileFormula(node, formula.expr))
      case 'all':
        return all(...formula.items.map((item) => compileFormula(node, item)))
      case 'any':
        return any(...formula.items.map((item) => compileFormula(node, item)))
      case 'atLeast':
        return atLeast(formula.minimum, ...formula.items.map((item) => compileFormula(node, item)))
    }
  }

  const observed =
    (id: string): Predicate =>
    (matches) => [[observation(sourceNodes.get(id)!, id, matches)]]
  function condition(node: SourceNode): Predicate | undefined {
    if (node.repeatObservation) return observed(node.repeatObservation)
    if (node.conditionFormula) return compileFormula(node, node.conditionFormula)
  }

  for (const a of guide.achievements)
    if (a.kind === 'target' && a.independent) targets.push({ id: a.targetId, kind: 'achievement' })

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
    const formula = sourceNodes.get(rule.condition)!.conditionFormula!
    if (formula.kind !== 'all') throw Error('Expected all formula at ' + rule.condition)
    const groups = formula.items.filter(
      (item): item is Extract<ConditionFormula, { kind: 'atLeast' }> => item.kind === 'atLeast',
    )
    const columns = groups.map((group) =>
      group.items.map((item) => {
        if (item.kind !== 'picked') throw Error('Expected picked skill choice at ' + rule.condition)
        return refId(item.ref)
      }),
    )
    const roundKeys: string[] = []
    for (const column of columns) {
      for (const id of column) {
        const key = choices.get(id)![0]
        if (!roundKeys.includes(key)) roundKeys.push(key)
      }
    }
    const pranks: (string | null)[][] = roundKeys.map((key) =>
      columns.map((column) => column.find((id) => choices.get(id)![0] === key) ?? null),
    )
    // Earlier panels record the option that advanced the day. A third
    // attempt at the same skill returns to the panel without raising it.
    for (const [day, row] of pranks.entries()) {
      for (const [column, choice] of row.entries()) {
        if (!choice) continue
        const earlier = pranks.slice(0, day).flatMap((row) => (row[column] ? [picked(row[column])] : []))
        if (earlier.length < groups[column].minimum) continue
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
        if (!choice || levels[index] === groups[index].minimum) return []
        const next = [...levels]
        next[index]++
        const gate = history(sourceNodes.get(choice)!, choice, false)
        return schedules(next, day + 1).map((rest) => [gate, ...rest])
      })
    }
    const required = formula.items
      .filter((item): item is Extract<ConditionFormula, { kind: 'picked' }> => item.kind === 'picked')
      .map((item) => {
        const id = refId(item.ref)
        return history(sourceNodes.get(id)!, id, false)
      })
    const excluded = (rule.exclude ?? []).flatMap((id) => not(picked(id))(true)[0])
    target.routes = schedules(groups.map(() => 0)).map((schedule) => [...required, ...schedule, ...excluded])
  }

  const searchReturns = new Map<string, string>()
  for (const node of sourceNodes.values())
    for (const jump of node.jumps)
      if (jump.kind === 'menuReturn' && sourceNodes.get(jump.target.nodeId)?.searchRooms)
        searchReturns.set(node.id, jump.target.nodeId)

  const spendGates: PersistentGate[] = [
    clear(spend.requires),
    clear(spend.flag, false),
    { kind: 'progress', requirement: { kind: 'orbs', minimum: 1 }, matches: true },
  ]

  function persistent(node: SourceNode): PersistentGate[] | undefined {
    const guard = node.persistentGuard
    if (guard?.kind === 'flag') return [clear(guard.flag, !guard.absent)]
  }

  function applyCondition(parent: SourceNode, child: SourceNode, edge: PlannerEdge) {
    const add = (gate: Gate) => (edge.gates ??= []).push(gate)
    if (!parent.conditionRef) {
      const basis = basisOf(parent)
      if (basis) edge.basis = basis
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

  const eventTargetIds = new Set(guide.saves.events.map((e) => e.target))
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
          return paths.map((gates) => ({ to, gates, basis: basisOf(node) ?? 'sourceGuard', modeled: true }))
        }
        const predicate =
          check ?? (child.requiresClause && compileFormula(node, guide.clauses.get(child.requiresClause)!))
        if (predicate) {
          const branch = check ? guide.branches.get(to) : true
          if (branch === undefined) throw Error('Missing script branch at ' + to)
          const paths = predicate(branch)
          if (child.skippedOnly && node.conditionFormula) {
            const context =
              node.conditionFormula.kind === 'any'
                ? node.conditionFormula.contextChoice
                : node.conditionFormula.kind === 'picked'
                  ? node.conditionFormula.ref.nodeId
                  : undefined
            if (!context) throw Error('Missing formula menu at ' + node.id)
            const absent = { ...history(child, context, false), accepts: [null] }
            return paths.map((gates) => ({ to, gates: [...gates, absent], basis: basisOf(node), modeled: true }))
          }
          return paths.map((gates) => ({ to, gates, basis: basisOf(node), modeled: true }))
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
      const gates: Gate[] = []
      if (node.id === roots.after) gates.push(...unlock)
      if (
        node.progressRequirement &&
        node.kind !== 'condition' &&
        !(node.progressRequirement.kind === 'event' && eventTargetIds.has(node.id))
      ) {
        gates.push({ kind: 'progress', requirement: node.progressRequirement, matches: true })
      }
      if (node.choiceRef) gates.push(history(node, refId(node.choiceRef), !!node.includesSkipped))
      const exclusions = Array.isArray(node.unlessChoice)
        ? node.unlessChoice
        : node.unlessChoice
          ? [node.unlessChoice]
          : []
      for (const ref of exclusions) {
        const gate = history(node, refId(ref), false)
        gate.accepts = [...questions[gate.key].filter((option) => !gate.accepts.includes(option)), null]
        // These exclusions are in the current run even on a loaded branch.
        delete gate.school
        gates.push(gate)
      }
      const award = awards.get(node.id)
      if (award) {
        const cost = award.flag === spend.flag
        if (cost) gates.push(...spendGates)
        else gates.push(clear(award.flag, false))
        out.award = { flag: award.flag, orbs: cost ? -1 : 1 }
      }
      const flag = earned.get(node.id)
      if (flag) out.award = { flag, orbs: 0 }
      if (gates.length) out.gates = gates
      nodes.push(out)
    }
  }
  for (const node of nodes) if (seenKeys.has(node.id)) node.seen = true
  const graph = {
    sections,
    roots,
    nodes,
    targets,
    questions,
    clears,
    ...(Object.keys(clearTargets).length ? { clearTargets } : {}),
    schoolClear: guide.saves.school.requires,
    replayClear,
    spend,
  }
  return { graph: { ...graph, endingSummaries: projectEndingSummaries(graph, source) }, source }
}

// Every earlier occurrence has already written. Only this occurrence
// differs between a strict prefix and the entered search state.
export function checkSaveTiming(menu: PlannerNode, tests: SavePoint['tests']) {
  for (const op of updates(menu))
    if (op.kind !== 'award' && tests.some(({ gate }) => gate.kind === 'history' && !gate.school && gate.key === op.key))
      throw Error('Save test reads its own menu write at ' + menu.id)
}

function deriveSavePoints(graph: PlannerGraph) {
  const saveRequirements: PlannerData['saveRequirements'] = {}
  const fullOrbRequirements: Record<string, Gate[]> = {}
  const nodes = new Map(graph.nodes.map((n) => [n.id, n]))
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
  const planner = createPathPlanner({ ...graph, preferences: { preferred } })
  const unlocked =
    nodes.get(graph.roots.after)!.gates?.flatMap((g) => (g.kind === 'clear' ? [plannerClearKey(g.flag)] : [])) ?? []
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
  const runs = new Map<string, { progress: string[]; plan: ReturnType<typeof planner.plan> }>()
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
          root: 0,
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
    if (!points.has(key)) points.set(key, { menu, section, scope, arms, tests: [] })
  }
  const savePoints = [...points.values()]
  const sets = historySets(graph)
  const analyses = new Map<string, ReturnType<typeof sets.analyze>>()
  for (const point of savePoints) {
    if (point.section === 'after-story') continue
    const entries: {
      arm: SavePoint['arms'][number]
      id: string
      path: SavePath
      prefix: string[]
      candidates: string[]
      checked: Set<string>
      analysis: ReturnType<typeof sets.analyze>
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
      if (point.section.startsWith('public/'))
        path.outcome = path.prior.filter((c) => checked.has(nodes.get(c)!.pick![0]))
      const clause = (choices: string[]) => choices.map(picked).reduce(and, 1)
      const required = clause(path.prior)
      const failure = and(required, invert(success))
      if (!possible(failure)) continue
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
        else if (possible(and(failure, clause(example))))
          throw Error('Insufficient prefix for ' + id + ' at ' + point.menu)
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
  }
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
  const order = planner.playOrder()
  const saveChoices: PlannerData['saveChoices'] = {}
  for (const point of savePoints)
    for (const arm of point.arms)
      for (const path of Object.values(arm.paths)) {
        for (const id of [...path.prior, ...path.alternatives.flat(), ...(path.example ?? []), ...path.implied]) {
          saveChoices[id] = { pick: nodes.get(id)!.pick!, order: order.get(id)! }
        }
      }
  // Fork rows supply joint VM replay witnesses. They cannot decide what
  // another playthrough can recover. Retain the exact continuation sets.
  for (const point of savePoints) {
    const { tests } = point
    const roots = new Map<number, number>()
    function emit(id: number): number {
      if (id < 2) return id
      if (roots.has(id)) return roots.get(id)!
      const { key, children } = sets.table[id - 2]
      const values = sets.domains.get(key)!
      let result = emit(children[0])
      for (const child of new Set(children.slice(1))) {
        if (child === children[0]) continue
        const yes = emit(child)
        const accepts = values.filter((_, i) => children[i] === child)
        const push = (gate: Gate) => {
          result = tests.push({ gate, yes, no: result }) + 1
        }
        if (key === 'orbs') {
          for (const value of accepts)
            push({ kind: 'progress', matches: true, requirement: { kind: 'orbs', exact: Number(value) } })
        } else if (key.startsWith('clear:')) push(clear(Number(key.slice(6))))
        else {
          const school = point.section === 'after-story' && planner.sectionOf(key) !== point.section
          push({ kind: 'history', key, accepts, ...(school && { school }) })
        }
      }
      roots.set(id, result)
      return result
    }
    for (const arm of point.arms)
      for (const id of arm.targets) arm.paths[id].root = emit(sets.analyze(point.menu, arm.choice, id, []).success)
    checkSaveTiming(nodes.get(point.menu)!, tests)
  }
  const forks = verifyForks(graph, savePoints, sets, runs)
  return { savePoints, saveRequirements, fullOrbRequirements, saveDates, saveChoices, forks }
}

// A strict plan witnesses the selected arm. Quantify over *all* states
// admitting that continuation and the other visible option, before either
// write. Conditional alternatives also require the displayed prefix. The
// canonical run checks applicability, never the implication itself.
export function verifyForks(
  graph: PlannerGraph,
  points: Omit<SavePoint, 'tests'>[],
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

// A reduced decision diagram represents sets of run histories. Each question
// has one branch per answer plus the unset branch. Sharing equal suffixes
// keeps independent menus from multiplying the number of runs.
export function historySets(graph: PlannerGraph) {
  const planner = createPathPlanner(graph)
  const {
    table,
    domains,
    keys,
    branch,
    nodes,
    equals,
    invert,
    before,
    contains,
    matches,
    guards,
    backward,
    and,
    or,
    collectKeys,
    supportedBy,
    project: projectRaw,
    restrictShadow,
    quantifyShadow,
    stats,
  } = historyDiagram(graph)
  const picked = (id: string) => equals(...nodes.get(id)!.pick!)
  const reach = new Map<string, number>()
  const analyzedWins = new Map<string, Map<string, number>>()
  const analyzedTargets = new Map<string, { visible: number; success: number }>()
  type Projection = {
    keys: ReadonlySet<string>
    failed(): boolean
    reachable(condition: number): boolean
    possible(condition: number, progress: string[], school?: Record<string, Value>): boolean
    reachableSet(): number | undefined
  }
  const projections = new Map<string, Projection[]>()
  let schoolEndReachable: boolean | undefined
  let schoolTransferKeyList: string[] | undefined
  function getSchoolTransferKeys(): string[] {
    if (schoolTransferKeyList) return schoolTransferKeyList
    if (graph.transfers?.keys.length) return (schoolTransferKeyList = [...graph.transfers.keys])
    const found = new Set<string>()
    function collect(g: Gate) {
      if (g.kind === 'history' && g.school) found.add(g.key)
    }
    for (const node of graph.nodes) {
      node.gates?.forEach(collect)
      for (const edge of node.edges) edge.gates?.forEach(collect)
    }
    for (const target of graph.targets) target.routes?.flat().forEach(collect)
    return (schoolTransferKeyList = [...found])
  }

  function project(
    end: string,
    queryKeys: Iterable<string>,
    limits?: { maxKeys?: number; maxNodes?: number },
  ): Projection {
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
      const base = ensureRaw()
      if (base === undefined) return undefined
      if (base === 0) return (cachedReachable = 0)
      if (!after) {
        cachedReachable = quantifyShadow(
          base,
          (key) => (nodes.has(key) && planner.sectionOf(key) !== 'after-story' ? 'null' : 'any'),
          true,
        )
        return cachedReachable
      }
      // Persistent state can change between runs. Retain school history and @-keys.
      const transferred = quantifyShadow(
        base,
        (key) => (nodes.has(key) ? (planner.sectionOf(key) === 'after-story' ? 'null' : 'keep') : 'any'),
        false,
      )
      if (transferred === 0) return (cachedReachable = 0)
      const schoolKeys = new Set<string>()
      collectKeys(transferred, schoolKeys, (key) => !key.startsWith('@'))
      const schoolEnd = graph.clears[graph.schoolClear]
      if (!schoolKeys.size) {
        if (schoolEndReachable === undefined) schoolEndReachable = reachable(schoolEnd, 1)
        cachedReachable = schoolEndReachable ? quantifyShadow(transferred, () => 'any', true) : 0
        return cachedReachable
      }
      // Project schoolEnd once onto all school-transfer keys when covered, or
      // onto just `schoolKeys` if an extra key (e.g. an observed bypass) appears.
      const transferKeyList = getSchoolTransferKeys()
      const coveredByTransfers = [...schoolKeys].every((k) => transferKeyList.includes(k))
      const targetSchoolKeys = coveredByTransfers ? transferKeyList : schoolKeys
      const schoolLimits = limits ?? { maxKeys: Math.max(32, [...targetSchoolKeys].length), maxNodes: 100_000 }
      let schoolProj = projections
        .get(schoolEnd)
        ?.find((p) => !p.failed() && [...schoolKeys].every((k) => p.keys.has(k)))
      if (!schoolProj) {
        schoolProj = project(schoolEnd, targetSchoolKeys, schoolLimits)
        if (!limits) {
          const list = projections.get(schoolEnd) ?? []
          list.push(schoolProj)
          projections.set(schoolEnd, list)
        }
      }
      const schoolValid = schoolProj.reachableSet()
      if (schoolValid === undefined) return undefined
      cachedReachable = quantifyShadow(and(transferred, schoolValid), () => 'any', true)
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
        if (!supportedBy(condition, keySet)) return reachable(end, condition)
        const set = reachableSet()
        if (set === undefined) return reachable(end, condition)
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

  function analyze(
    menu: string,
    choice: string,
    target: string,
    progress: string[],
    school: Record<string, Value> = {},
  ) {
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
        const matches = (set: number) =>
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
          if (e.unresolved || !leave(e, state, [], 'strict') || !matches(prefix.get(e.to) ?? 0)) continue
          const pick = nodes.get(e.to)!.pick
          if (pick) choices.push({ choice: pick[1], menu: n, matches })
          const result = walk(e.to, state)
          if (result) return result
          if (pick) choices.pop()
        }
      }
      const result = walk(root, initialState(countOrbs(progress), clears, {}, school))
      if (!result) throw Error('No witness at ' + menu)
      return choices.filter(({ choice }) => result.current[nodes.get(choice)!.pick![0]] === choice)
    }
    return { visible, success, possible, witness }
  }
  function depends(set: number, key: string): boolean {
    const visited = new Set<number>()
    function walk(id: number): boolean {
      if (id < 2 || visited.has(id)) return false
      visited.add(id)
      const n = table[id - 2]
      return n.key === key || n.children.some(walk)
    }
    return walk(set)
  }
  // Start with empty run history, allowing any consistent persistent progress.
  // AFTER STORY inherits school choices from a run that cleared Nagisa.
  function reachable(end: string, condition: number): boolean {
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
    return reachable(graph.clears[graph.schoolClear], transfer(set))
  }
  // Keep a copy of each transferred answer while substituting writes
  // backwards. This projects complete School Life runs onto exactly the
  // questions After Story can ask, preserving correlations between answers.
  function schoolTransfers() {
    const keys = new Set<string>()
    function collect(g: Gate) {
      if (g.kind === 'history' && g.school) keys.add(g.key)
    }
    for (const node of graph.nodes) {
      node.gates?.forEach(collect)
      for (const edge of node.edges) edge.gates?.forEach(collect)
    }
    for (const target of graph.targets) target.routes?.flat().forEach(collect)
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
          [...keys].map(
            (key) => gates.find((g) => g.key === key) ?? { kind: 'history', key, accepts: domains.get(key)! },
          ),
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
    return { keys: [...keys], runs }
  }
  // Fix one input at a time, retaining a jointly reachable assignment.
  function witness(end: string, condition: number, inputs: Iterable<string>) {
    const history: Record<string, Value> = {}
    for (const key of inputs) {
      for (const value of domains.get(key)!) {
        const next = and(condition, equals(key, value))
        if (!next || !reachable(end, next)) continue
        history[key] = value
        condition = next
        break
      }
    }
    return history
  }
  return {
    table,
    domains,
    schoolTransfers,
    reachable,
    witness,
    equals,
    analyze,
    picked,
    invert,
    and,
    or,
    backward,
    matches,
    guards,
    depends,
    collectKeys,
    supportedBy,
    project,
    stats,
  }
}
