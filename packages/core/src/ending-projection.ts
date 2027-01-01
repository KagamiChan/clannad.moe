import { localeSeparator, type LangKey } from './language.ts'
import { formatOrbBound } from './condition-formula.ts'
import { selectSegmentText } from './node-labels.ts'
import type { CommentSelectSegment, ConditionFormula } from './types.ts'
import type {
  EndingSummaryAward,
  EndingSummaryConditionCard,
  EndingSummaryGate,
  EndingSummaryKind,
  EndingSummaryProjection,
  Gate,
  PlannerEdge,
  PlannerGraph,
  PlannerNode,
} from './planner-types.ts'

export type EndingSectionMeta = {
  sectionId: string
  nodes: readonly {
    id: string
    kind: string
    endingKind?: 'good' | 'true' | 'bad' | 'ending'
    conditionFormula?: unknown
    conditionBasis?: 'counter' | 'aggregate' | 'routeState' | 'sourceGuard' | 'retired'
  }[]
  clearAwards?: readonly { cardId: string; flag: number }[]
  lightOutcomes?: readonly { cardId: string }[]
}

function gateKey(gate: EndingSummaryGate): string {
  switch (gate.kind) {
    case 'choice':
      return `choice:${gate.menuId}:${gate.school ? '1' : '0'}:${gate.choiceIds.map((c) => c ?? '').join(',')}`
    case 'observed':
      return `observed:${gate.nodeId}:${gate.present ? '1' : '0'}:${gate.school ? '1' : '0'}`
    case 'orbs':
      return `orbs:${gate.minimum ?? ''}:${gate.maximum ?? ''}:${gate.exact ?? ''}:${gate.matches ? '1' : '0'}`
    case 'clear':
      return `clear:${gate.flag}:${gate.matches ? '1' : '0'}:${gate.targetIds.join(',')}`
  }
}

function toSummaryGate(gate: Gate, graph: PlannerGraph, menuIds: ReadonlySet<string>): EndingSummaryGate | undefined {
  if (gate.kind === 'history') {
    if (menuIds.has(gate.key)) {
      const choiceIds = [...gate.accepts]
      return {
        kind: 'choice',
        menuId: gate.key,
        choiceIds,
        ...(gate.school ? { school: true } : {}),
      }
    }
    if (!gate.accepts.length || (gate.accepts.includes(null) && gate.accepts.some((v) => v !== null))) return undefined
    const present = !gate.accepts.includes(null)
    return {
      kind: 'observed',
      nodeId: gate.key,
      present,
      ...(gate.school ? { school: true } : {}),
    }
  }
  if (gate.kind === 'progress' && gate.requirement.kind === 'orbs') {
    const req = gate.requirement
    return {
      kind: 'orbs',
      ...('minimum' in req && req.minimum !== undefined ? { minimum: req.minimum } : {}),
      ...('maximum' in req && req.maximum !== undefined ? { maximum: req.maximum } : {}),
      ...('exact' in req && req.exact !== undefined ? { exact: req.exact } : {}),
      matches: gate.matches,
    }
  }
  if (gate.kind === 'clear') {
    const targets = graph.clearTargets?.[gate.flag]
    const primary = graph.clears[gate.flag]
    const targetIds = targets?.length ? [...targets] : primary ? [primary] : []
    if (!targetIds.length) return undefined
    return { kind: 'clear', flag: gate.flag, targetIds, matches: gate.matches }
  }
  return undefined
}

/**
 * Project summaries of terminal endings and non-terminal wishes from the
 * verified `PlannerGraph` and section persistent metadata.
 */
export function projectEndingSummaries(
  graph: PlannerGraph,
  sections: Iterable<EndingSectionMeta>,
): EndingSummaryProjection[] {
  const sectionList = [...sections]
  const nodeMap = new Map<string, PlannerNode>(graph.nodes.map((node) => [node.id, node]))
  const menuIds = new Set<string>(Object.keys(graph.questions))
  const rev = new Map<string, { from: string; edge: PlannerEdge }[]>()
  for (const node of graph.nodes) {
    for (const edge of node.edges) {
      let list = rev.get(edge.to)
      if (!list) {
        list = []
        rev.set(edge.to, list)
      }
      list.push({ from: node.id, edge })
    }
  }

  const lightOutcomeCards = new Set<string>()
  const clearAwardCards = new Map<string, number>()
  const abstractedNodes = new Set<string>()
  const endingTargets: { id: string; sectionId: string; endingKind: EndingSummaryKind }[] = []
  const quitSet = new Set<string>()

  for (const section of sectionList) {
    for (const award of section.clearAwards ?? []) clearAwardCards.set(award.cardId, award.flag)
    const sectionLightOutcomes = new Set((section.lightOutcomes ?? []).map((o) => o.cardId))
    for (const cardId of sectionLightOutcomes) lightOutcomeCards.add(cardId)
    for (const node of section.nodes) {
      if (node.conditionFormula || (node.conditionBasis && node.conditionBasis !== 'retired')) {
        abstractedNodes.add(node.id)
      }
      if (node.endingKind) {
        quitSet.add(node.id)
        endingTargets.push({ id: node.id, sectionId: section.sectionId, endingKind: node.endingKind })
      } else if (sectionLightOutcomes.has(node.id)) {
        endingTargets.push({ id: node.id, sectionId: section.sectionId, endingKind: 'wish' })
      }
    }
  }

  // Only an unshared clear flag identifies a particular earlier ending.
  const uniqueClears = [...quitSet].flatMap((ending) => {
    const award = nodeMap.get(ending)?.award
    if (!award || award.orbs !== 0 || graph.clearTargets?.[award.flag]?.length) return []
    return [{ ending, flag: award.flag }]
  })

  // For each section, compute which quit endings (or section escape) each node can reach.
  const reachableOutcomes = new Map<string, Set<string>>()
  const markOutcome = (startId: string, outcome: string) => {
    const startNode = nodeMap.get(startId)
    if (!startNode) return
    const secIdx = startNode.section
    const seen = new Set<string>([startId])
    const queue = [startId]
    while (queue.length) {
      const cur = queue.shift()!
      let outs = reachableOutcomes.get(cur)
      if (!outs) {
        outs = new Set<string>()
        reachableOutcomes.set(cur, outs)
      }
      outs.add(outcome)
      for (const { from } of rev.get(cur) ?? []) {
        const fn = nodeMap.get(from)
        if (fn && fn.section === secIdx && !seen.has(from)) {
          seen.add(from)
          queue.push(from)
        }
      }
    }
  }
  for (const id of quitSet) markOutcome(id, id)
  for (const node of graph.nodes) {
    if (node.edges.some((edge) => nodeMap.get(edge.to)?.section !== node.section)) {
      markOutcome(node.id, '__escape__')
    }
  }

  // Compute section entry nodes (nodes in section S with no in-section predecessor, or with an incoming edge from another section).
  const sectionEntries = new Map<number, string[]>()
  for (const node of graph.nodes) {
    const incoming = rev.get(node.id) ?? []
    const isEntry = incoming.length === 0 || incoming.some(({ from }) => nodeMap.get(from)?.section !== node.section)
    if (isEntry) {
      const list = sectionEntries.get(node.section) ?? []
      list.push(node.id)
      sectionEntries.set(node.section, list)
    }
  }

  // Find nodes in section S that can reach targetId, those on a path from section entries to targetId, and those that dominate targetId.
  function sectionReachAndDominators(
    targetId: string,
    secIdx: number,
  ): { canReachTarget: Set<string>; onPath: Set<string>; entries: string[]; doms: Set<string> } {
    const canReachTarget = new Set<string>([targetId])
    const revQ = [targetId]
    while (revQ.length) {
      const cur = revQ.shift()!
      for (const { from } of rev.get(cur) ?? []) {
        const fn = nodeMap.get(from)
        if (fn && fn.section === secIdx && !canReachTarget.has(from)) {
          canReachTarget.add(from)
          revQ.push(from)
        }
      }
    }
    const entries = (sectionEntries.get(secIdx) ?? []).filter((id) => canReachTarget.has(id))
    const onPath = new Set<string>()
    const fwdQ: string[] = []
    for (const entry of entries) {
      if (!onPath.has(entry)) {
        onPath.add(entry)
        fwdQ.push(entry)
      }
    }
    while (fwdQ.length) {
      const cur = fwdQ.shift()!
      for (const edge of nodeMap.get(cur)?.edges ?? []) {
        if (canReachTarget.has(edge.to) && !onPath.has(edge.to)) {
          onPath.add(edge.to)
          fwdQ.push(edge.to)
        }
      }
    }
    if (!entries.length) throw Error(`No section entry reaches ending ${targetId}`)
    const doms = new Set(
      [...onPath].filter((candidate) =>
        holdsOnEveryPath(
          targetId,
          canReachTarget,
          entries,
          (node) => node.id === candidate,
          () => false,
        ),
      ),
    )
    return { canReachTarget, onPath, entries, doms }
  }

  function holdsOnEveryPath(
    targetId: string,
    canReachTarget: ReadonlySet<string>,
    entries: readonly string[],
    matchNode: (pn: PlannerNode) => boolean,
    matchEdge: (from: PlannerNode, edge: PlannerEdge) => boolean,
  ): boolean {
    if (!entries.length) return false
    const seen = new Set<string>()
    const queue: string[] = []
    for (const entry of entries) {
      const pn = nodeMap.get(entry)
      if (!pn || matchNode(pn)) continue
      seen.add(entry)
      queue.push(entry)
    }
    while (queue.length) {
      const cur = queue.shift()!
      if (cur === targetId) return false
      const pn = nodeMap.get(cur)
      if (!pn) continue
      for (const edge of pn.edges) {
        if (!canReachTarget.has(edge.to) || seen.has(edge.to)) continue
        if (matchEdge(pn, edge)) continue
        const tn = nodeMap.get(edge.to)
        if (!tn || matchNode(tn)) continue
        seen.add(edge.to)
        queue.push(edge.to)
      }
    }
    return true
  }

  function gateMatcher(gate: EndingSummaryGate) {
    const matchPlannerGate = (pg: Gate): boolean => {
      if (gate.kind === 'choice') {
        return (
          pg.kind === 'history' &&
          pg.key === gate.menuId &&
          Boolean(pg.school) === Boolean(gate.school) &&
          pg.accepts.every((a) => gate.choiceIds.includes(a))
        )
      }
      if (gate.kind === 'observed') {
        return (
          pg.kind === 'history' &&
          pg.key === gate.nodeId &&
          Boolean(pg.school) === Boolean(gate.school) &&
          pg.accepts.length > 0 &&
          pg.accepts.every((v) => (v !== null) === gate.present)
        )
      }
      if (gate.kind === 'orbs') {
        return (
          pg.kind === 'progress' &&
          pg.matches === gate.matches &&
          pg.requirement.kind === 'orbs' &&
          ('minimum' in pg.requirement ? pg.requirement.minimum : undefined) === gate.minimum &&
          ('maximum' in pg.requirement ? pg.requirement.maximum : undefined) === gate.maximum &&
          ('exact' in pg.requirement ? pg.requirement.exact : undefined) === gate.exact
        )
      }
      return pg.kind === 'clear' && pg.flag === gate.flag && pg.matches === gate.matches
    }
    return {
      node: (pn: PlannerNode) =>
        (gate.kind === 'choice' &&
          !gate.school &&
          pn.pick?.[0] === gate.menuId &&
          gate.choiceIds.includes(pn.pick[1])) ||
        (pn.gates ?? []).some(matchPlannerGate),
      edge: (edge: PlannerEdge) => (edge.gates ?? []).some(matchPlannerGate),
    }
  }

  function summaryGateHoldsOnEveryPath(
    targetId: string,
    canReachTarget: ReadonlySet<string>,
    entries: readonly string[],
    gate: EndingSummaryGate,
  ): boolean {
    const match = gateMatcher(gate)
    return holdsOnEveryPath(targetId, canReachTarget, entries, match.node, (_, edge) => match.edge(edge))
  }

  const summaries: EndingSummaryProjection[] = []

  for (const { id, sectionId, endingKind } of endingTargets) {
    const targetNode = nodeMap.get(id)
    if (!targetNode) throw Error(`Missing planner node for ending target ${id}`)
    const secIdx = targetNode.section
    const entriesForSection = new Set(sectionEntries.get(secIdx) ?? [])
    const { canReachTarget, onPath, entries, doms } = sectionReachAndDominators(id, secIdx)

    // 1. Exclusive basin for quit endings; singleton for non-terminal wish options.
    const basin = new Set<string>([id])
    if (endingKind !== 'wish') {
      for (const [nid, outs] of reachableOutcomes) {
        if (nodeMap.get(nid)?.section === secIdx && outs.size === 1 && outs.has(id)) {
          basin.add(nid)
        }
      }
    }

    // 2. Boundary edges entering the basin.
    const boundary: { from: string; to: string; edge: PlannerEdge }[] = []
    for (const nid of basin) {
      for (const { from, edge } of rev.get(nid) ?? []) {
        if (!basin.has(from)) boundary.push({ from, to: nid, edge })
      }
    }
    boundary.sort((a, b) => a.from.localeCompare(b.from) || a.to.localeCompare(b.to))

    // 3. Awards in the basin (ending clear-flag, orb awards, or wish orb spend).
    //    An orb award is unconditional iff every path from section entries to `id`
    //    that does not take a repeat bypass (`clear(flag, true)`) visits `nid`.
    const awards: EndingSummaryAward[] = []
    const awardFlags = new Set<number>()
    const basinNodesSorted = [...basin].sort()
    for (const nid of basinNodesSorted) {
      const pn = nodeMap.get(nid)
      if (!pn?.award) continue
      const { flag, orbs } = pn.award
      const isSpend = lightOutcomeCards.has(nid) || orbs < 0
      const isOrbAward = orbs > 0 && clearAwardCards.has(nid) && !isSpend
      const isUnconditionalOrb =
        isOrbAward &&
        holdsOnEveryPath(
          id,
          canReachTarget,
          entries,
          (node) =>
            node.id === nid || (node.gates ?? []).some((g) => g.kind === 'clear' && g.flag === flag && g.matches),
          (_from, edge) => (edge.gates ?? []).some((g) => g.kind === 'clear' && g.flag === flag && g.matches),
        )
      // A conditional orb may be earned on a different route from the
      // ending that unlocks it. Check paths to the orb, not to the quit.
      const prerequisites =
        isOrbAward && !isUnconditionalOrb
          ? uniqueClears.filter(({ ending, flag }) => {
              if (nodeMap.get(ending)?.section === secIdx) return false
              const requiresClear = (g: Gate) => g.kind === 'clear' && g.flag === flag && g.matches
              return holdsOnEveryPath(
                nid,
                canReachTarget,
                entries,
                (node) => Boolean(node.gates?.some(requiresClear)),
                (_from, edge) => Boolean(edge.gates?.some(requiresClear)),
              )
            })
          : []
      // Keep decisions specific to this award. The prior ending and
      // the one-time collection guard already have their own labels.
      const prior = prerequisites.length === 1 ? prerequisites[0] : undefined
      const via: [string, string][] = []
      if (isOrbAward && !isUnconditionalOrb) {
        for (const from of basinNodesSorted) {
          const source = nodeMap.get(from)!
          if (source.edges.length < 2) continue
          for (const edge of source.edges) {
            if (edge.gates?.some((g) => g.kind === 'clear' && (g.flag === flag || g.flag === prior?.flag))) continue
            const uses = (target: string) =>
              holdsOnEveryPath(
                target,
                canReachTarget,
                entries,
                () => false,
                (n, e) => n.id === from && e.to === edge.to,
              )
            if (uses(nid) && !uses(id)) via.push([from, edge.to])
          }
        }
      }
      awardFlags.add(flag)
      awards.push({
        cardId: nid,
        flag,
        orbs,
        ...(isSpend ? { spend: true } : {}),
        ...(prior ? { requiredEnding: prior.ending } : {}),
        ...(via.length ? { via } : {}),
        ...(isOrbAward && isUnconditionalOrb ? { firstClearOnly: true } : {}),
        ...(isOrbAward && !isUnconditionalOrb ? { conditional: true } : {}),
      })
    }

    // A repeat ending requires a previous award from the same route on every path.
    const repeatFlags = [...clearAwardCards].flatMap(([card, flag]) => {
      if (nodeMap.get(card)?.section !== secIdx || lightOutcomeCards.has(card) || flag === graph.replayClear) return []
      const hasClear = (gate: Gate) => gate.kind === 'clear' && gate.flag === flag && gate.matches
      return holdsOnEveryPath(
        id,
        canReachTarget,
        entries,
        (node) => Boolean(node.gates?.some(hasClear)),
        (_from, edge) => Boolean(edge.gates?.some(hasClear)),
      )
        ? [flag]
        : []
    })
    const repeatOnlyFlag = repeatFlags.length === 1 ? repeatFlags[0] : undefined

    let replayBranchFlag: number | undefined
    const hasReplayClearGate = (gates: readonly Gate[] | undefined) =>
      gates?.some((g) => g.kind === 'clear' && g.flag === graph.replayClear) ?? false
    if (
      [...onPath].some((nid) => {
        const pn = nodeMap.get(nid)
        return (
          hasReplayClearGate(pn?.gates) ||
          (pn?.edges.some((e) => canReachTarget.has(e.to) && hasReplayClearGate(e.gates)) ?? false)
        )
      })
    ) {
      replayBranchFlag = graph.replayClear
    }

    // 5. Collect decisive gates and abstracted condition cards.
    const persistentGates: EndingSummaryGate[] = []
    const requiredHistory: EndingSummaryGate[] = []
    const seenGates = new Set<string>()
    const addGate = (gate: EndingSummaryGate | undefined, target: EndingSummaryGate[]) => {
      if (!gate) return
      const key = gateKey(gate)
      if (seenGates.has(key)) return
      seenGates.add(key)
      target.push(gate)
    }

    const shouldSkipClearGate = (flag: number, matches: boolean, keepReplay = false) => {
      if (flag === repeatOnlyFlag && matches) return true
      if (!keepReplay && flag === replayBranchFlag) return true
      if (awardFlags.has(flag) && !matches && !(keepReplay && flag === replayBranchFlag)) return true
      return false
    }

    // Include earlier mandatory history checks as well as persistent gates from dominating nodes and edges
    // and persistent gates shared by every entry into this ending’s region.
    for (const domId of [...doms].sort()) {
      const pn = nodeMap.get(domId)
      if (!pn) continue
      if (!entriesForSection.has(domId)) {
        for (const g of pn.gates ?? []) {
          if (g.kind === 'history') {
            addGate(toSummaryGate(g, graph, menuIds), requiredHistory)
            continue
          }
          if (g.kind === 'clear' && shouldSkipClearGate(g.flag, g.matches)) continue
          addGate(toSummaryGate(g, graph, menuIds), persistentGates)
        }
      }
      // If a dominating node has a single edge into canReachTarget, every path to targetId traverses that edge.
      const domEdges = pn.edges.filter((e) => canReachTarget.has(e.to))
      if (domEdges.length === 1) {
        for (const g of domEdges[0].gates ?? []) {
          if (g.kind === 'history') {
            addGate(toSummaryGate(g, graph, menuIds), requiredHistory)
            continue
          }
          if (g.kind === 'clear' && shouldSkipClearGate(g.flag, g.matches)) continue
          addGate(toSummaryGate(g, graph, menuIds), persistentGates)
        }
      }
    }
    if (boundary.length > 0) {
      const boundaryPersistentMaps = boundary.map((b) => {
        const map = new Map<string, EndingSummaryGate>()
        const fromGates = !entriesForSection.has(b.from) ? (nodeMap.get(b.from)?.gates ?? []) : []
        for (const g of [...fromGates, ...(b.edge.gates ?? []), ...(nodeMap.get(b.to)?.gates ?? [])]) {
          if (g.kind === 'history') continue
          if (g.kind === 'clear' && shouldSkipClearGate(g.flag, g.matches)) continue
          const sg = toSummaryGate(g, graph, menuIds)
          if (sg && summaryGateHoldsOnEveryPath(id, canReachTarget, entries, sg)) {
            map.set(gateKey(sg), sg)
          }
        }
        return map
      })
      for (const [key, gate] of boundaryPersistentMaps[0]) {
        if (boundaryPersistentMaps.every((gateMap) => gateMap.has(key))) {
          addGate(gate, persistentGates)
        }
      }
    }

    // A decisive condition is mandatory and only one of its arms can reach this ending.
    const isPureAwardGuard = (nodeId: string): boolean => {
      const pn = nodeMap.get(nodeId)
      if (!pn) return false
      return pn.edges.every((e) =>
        (e.gates ?? []).every(
          (g) =>
            g.kind === 'clear' && (awardFlags.has(g.flag) || g.flag === repeatOnlyFlag || g.flag === replayBranchFlag),
        ),
      )
    }
    const conditionCardSet = new Set([...onPath].filter((nid) => abstractedNodes.has(nid) && !isPureAwardGuard(nid)))
    const conditionCards: EndingSummaryConditionCard[] = [...conditionCardSet].sort().flatMap((cardId) => {
      if (!doms.has(cardId)) return []
      const pn = nodeMap.get(cardId)
      const allBranches = [...new Set((pn?.edges ?? []).map((e) => e.to))]
      const onPathBranches = allBranches.filter((branchId) => onPath.has(branchId))
      if (onPathBranches.length !== 1 || onPathBranches.length >= allBranches.length) return []
      return [{ cardId, branchId: onPathBranches[0] }]
    })

    // 5c. Minimal decisive choice / observation gates:
    //     - Unconditional gates (`gates`) MUST hold on EVERY in-section path to `id`.
    //     - Multi-path endings whose boundaries diverge into distinct branch conditions
    //       expose their alternative paths in `alternatives` instead of conflating them
    //       as unconditional requirements.
    const choicesByMenu = new Map<string, { school: boolean; choiceIds: Set<string | null> }>()
    const otherHistoryGates: EndingSummaryGate[] = []
    const isVacuousChoice = (menuId: string, choiceIds: readonly (string | null)[]): boolean => {
      const domain = graph.questions[menuId]
      return Boolean(domain && choiceIds.includes(null) && domain.every((opt) => choiceIds.includes(opt)))
    }
    const recordChoice = (menuId: string, accepts: (string | null)[], school = false) => {
      const key = `${menuId}:${school ? '1' : '0'}`
      let entry = choicesByMenu.get(key)
      if (!entry) {
        entry = { school, choiceIds: new Set() }
        choicesByMenu.set(key, entry)
      }
      for (const c of accepts) entry.choiceIds.add(c)
    }

    for (const domId of [...doms].sort()) {
      const pn = nodeMap.get(domId)
      if (pn?.pick) {
        recordChoice(pn.pick[0], [pn.pick[1]], false)
      }
    }

    // Collect boundary-level gates (including source-node picks/gates and condition transition gates).
    const boundaryBranches: EndingSummaryGate[][] = []
    for (const b of boundary) {
      const fromNode = nodeMap.get(b.from)
      const toNode = nodeMap.get(b.to)
      const branchMap = new Map<string, EndingSummaryGate>()
      const addBranchGate = (gate: EndingSummaryGate | undefined) => {
        if (!gate) return
        if (gate.kind === 'choice') {
          const sorted = [...gate.choiceIds].sort((x, y) => (x ?? '').localeCompare(y ?? ''))
          if (isVacuousChoice(gate.menuId, sorted)) return
          const normalized: EndingSummaryGate = { ...gate, choiceIds: sorted }
          branchMap.set(gateKey(normalized), normalized)
          return
        }
        branchMap.set(gateKey(gate), gate)
      }

      if (fromNode?.pick) {
        addBranchGate({ kind: 'choice', menuId: fromNode.pick[0], choiceIds: [fromNode.pick[1]] })
      }
      if (toNode?.pick) {
        addBranchGate({ kind: 'choice', menuId: toNode.pick[0], choiceIds: [toNode.pick[1]] })
      }

      const isAbstractedConditionEdge = Boolean(b.edge.basis && conditionCardSet.has(b.from))
      if (!entriesForSection.has(b.from) && !isAbstractedConditionEdge) {
        for (const g of fromNode?.gates ?? []) {
          if (g.kind === 'clear' && shouldSkipClearGate(g.flag, g.matches, true)) continue
          addBranchGate(toSummaryGate(g, graph, menuIds))
        }
      }
      for (const g of b.edge.gates ?? []) {
        // For abstracted condition cards (e.g. aggregate DNF), skip history dumps but keep
        // selecting persistent transition gates (e.g. `orbs != 13`, `clear(43, false)`).
        if (isAbstractedConditionEdge && g.kind === 'history') continue
        if (g.kind === 'clear' && shouldSkipClearGate(g.flag, g.matches, true)) continue
        addBranchGate(toSummaryGate(g, graph, menuIds))
      }
      for (const g of toNode?.gates ?? []) {
        if (g.kind === 'clear' && shouldSkipClearGate(g.flag, g.matches, true)) continue
        addBranchGate(toSummaryGate(g, graph, menuIds))
      }

      boundaryBranches.push([...branchMap.values()])
    }

    for (const gate of [...requiredHistory, ...(boundary.length === 1 ? (boundaryBranches[0] ?? []) : [])]) {
      if (gate.kind === 'choice') {
        if (summaryGateHoldsOnEveryPath(id, canReachTarget, entries, gate)) {
          recordChoice(gate.menuId, gate.choiceIds, Boolean(gate.school))
        }
      } else if (gate.kind === 'observed') {
        if (summaryGateHoldsOnEveryPath(id, canReachTarget, entries, gate)) {
          if (!otherHistoryGates.some((g) => gateKey(g) === gateKey(gate))) otherHistoryGates.push(gate)
        }
      }
    }

    const choiceGates: EndingSummaryGate[] = []
    const sortedChoices = [...choicesByMenu.entries()].sort(([a], [b]) => a.localeCompare(b))
    for (const [key, entry] of sortedChoices) {
      const menuId = key.slice(0, key.lastIndexOf(':'))
      const choiceIds = [...entry.choiceIds].sort((a, b) => (a ?? '').localeCompare(b ?? ''))
      if (isVacuousChoice(menuId, choiceIds)) continue
      const candidate: EndingSummaryGate = {
        kind: 'choice',
        menuId,
        choiceIds,
        ...(entry.school ? { school: true } : {}),
      }
      if (summaryGateHoldsOnEveryPath(id, canReachTarget, entries, candidate)) {
        choiceGates.push(candidate)
      }
    }

    const gates: EndingSummaryGate[] = [...persistentGates, ...choiceGates, ...otherHistoryGates]
    const universalKeys = new Set(gates.map(gateKey))

    // Build alternative branch paths for multi-boundary endings.
    let alternatives: EndingSummaryGate[][] | undefined
    if (boundaryBranches.length > 1) {
      const remaining = boundaryBranches.map((branch) =>
        branch
          .filter(
            (gate) =>
              !universalKeys.has(gateKey(gate)) && !summaryGateHoldsOnEveryPath(id, canReachTarget, entries, gate),
          )
          .sort((a, b) => gateKey(a).localeCompare(gateKey(b))),
      )
      if (remaining.every((branch) => branch.length > 0)) {
        // A shorter boundary can skip an entire menu. Preserve the earlier
        // choice that made the skip possible before removing supersets.
        function historyAt(i: number) {
          const { doms } = sectionReachAndDominators(boundary[i].from, secIdx)
          return [...doms].flatMap((nodeId) =>
            (nodeMap.get(nodeId)?.gates ?? [])
              .map((gate) => toSummaryGate(gate, graph, menuIds))
              .filter((gate) => gate?.kind === 'choice'),
          )
        }
        const keys = remaining.map((branch) => new Set(branch.map(gateKey)))
        for (const [i, branch] of remaining.entries()) {
          const longer = keys.flatMap((set, j) =>
            keys[i].size < set.size && [...keys[i]].every((key) => set.has(key)) ? [historyAt(j)] : [],
          )
          if (!longer.length) continue
          const context = historyAt(i).find((gate) =>
            longer.every((history) =>
              history.some(
                (other) =>
                  other.menuId === gate.menuId &&
                  other.school === gate.school &&
                  !other.choiceIds.some((choice) => gate.choiceIds.includes(choice)),
              ),
            ),
          )
          if (context) branch.push(context)
        }

        // A ∨ (¬A ∧ B) is A ∨ B. Include the skipped-menu case in the
        // domain. Each new singleton can simplify a later alternative.
        const singles = remaining.filter((branch) => branch.length === 1)
        for (const [single] of singles) {
          if (single.kind !== 'choice') continue
          for (const [i, branch] of remaining.entries()) {
            if (branch.length < 2) continue
            const reduced = branch.filter(
              (gate) =>
                gate.kind !== 'choice' ||
                gate.menuId !== single.menuId ||
                gate.school !== single.school ||
                !isVacuousChoice(gate.menuId, [...gate.choiceIds, ...single.choiceIds]),
            )
            if (reduced.length === 1) singles.push(reduced)
            if (reduced.length) remaining[i] = reduced
          }
        }

        // Merge single-choice branches that select different options of the same menu.
        const mergedSingleChoices = new Map<string, { school: boolean; choiceIds: Set<string | null> }>()
        const multiOrNonChoice: EndingSummaryGate[][] = []
        for (const branch of remaining) {
          if (branch.length === 1 && branch[0].kind === 'choice') {
            const g = branch[0]
            const key = `${g.menuId}:${g.school ? '1' : '0'}`
            let entry = mergedSingleChoices.get(key)
            if (!entry) {
              entry = { school: Boolean(g.school), choiceIds: new Set() }
              mergedSingleChoices.set(key, entry)
            }
            for (const c of g.choiceIds) entry.choiceIds.add(c)
          } else {
            multiOrNonChoice.push(branch)
          }
        }
        const combined: EndingSummaryGate[][] = [...multiOrNonChoice]
        for (const [key, entry] of mergedSingleChoices) {
          const menuId = key.slice(0, key.lastIndexOf(':'))
          const choiceIds = [...entry.choiceIds].sort((a, b) => (a ?? '').localeCompare(b ?? ''))
          if (!isVacuousChoice(menuId, choiceIds)) {
            combined.push([{ kind: 'choice', menuId, choiceIds, ...(entry.school ? { school: true } : {}) }])
          }
        }

        // Deduplicate identical branches and drop branches strictly subsumed by a simpler branch.
        const uniqueMap = new Map<string, EndingSummaryGate[]>()
        for (const branch of combined) {
          const sorted = [...branch].sort((a, b) => gateKey(a).localeCompare(gateKey(b)))
          const bKey = sorted.map(gateKey).join('&&')
          if (!uniqueMap.has(bKey)) uniqueMap.set(bKey, sorted)
        }
        const uniqueBranches = [...uniqueMap.values()]
        const branchKeySets = uniqueBranches.map((b) => new Set(b.map(gateKey)))
        const minimal = uniqueBranches.filter((_branch, i) => {
          const setI = branchKeySets[i]
          return !branchKeySets.some(
            (setJ, j) => i !== j && setJ.size < setI.size && [...setJ].every((k) => setI.has(k)),
          )
        })
        minimal.sort((a, b) => a.map(gateKey).join('&&').localeCompare(b.map(gateKey).join('&&')))

        if (minimal.length >= 2) {
          alternatives = minimal
        } else if (minimal.length === 1) {
          for (const gate of minimal[0]) {
            if (summaryGateHoldsOnEveryPath(id, canReachTarget, entries, gate) && !universalKeys.has(gateKey(gate))) {
              gates.push(gate)
              universalKeys.add(gateKey(gate))
            }
          }
        }
      }
    }

    // Some menus can be bypassed, but have only one way forward when
    // encountered. Include the skip explicitly, never as a required pick.
    const shownMenus = new Set(
      [...gates, ...(alternatives?.flat() ?? [])].flatMap((g) => (g.kind === 'choice' ? [g.menuId] : [])),
    )
    for (const menuId of [...onPath].sort()) {
      if (doms.has(menuId) || shownMenus.has(menuId)) continue
      const menu = nodeMap.get(menuId)
      if (!menu?.menu || !menu.edges.every((e) => nodeMap.get(e.to)?.pick?.[0] === menuId)) continue
      const viable = menu.edges.filter((e) => onPath.has(e.to))
      if (viable.length !== 1 || menu.edges.length < 2) continue
      const next = gates.findIndex((g) => g.kind === 'choice' && g.menuId > menuId)
      gates.splice(next < 0 ? gates.length : next, 0, { kind: 'choice', menuId, choiceIds: [null, viable[0].to] })
    }

    // A branch is decisive for an alternative if removing the transition
    // eliminates every path satisfying that conjunction, including bypasses.
    for (const [alternative, arm] of (alternatives ?? []).entries()) {
      const tests = arm.map(gateMatcher)
      const canAvoid = (card: string, branch: string) => {
        const queue = entries.map((at) => ({ at, pending: tests.map((_, i) => i) }))
        const seen = new Set<string>()
        for (const { at, pending } of queue) {
          const node = nodeMap.get(at)!
          const rest = pending.filter((i) => !tests[i].node(node))
          const key = JSON.stringify([at, rest])
          if (seen.has(key)) continue
          seen.add(key)
          if (at === id) {
            if (!rest.length) return true
            continue
          }
          for (const edge of node.edges) {
            if (!onPath.has(edge.to) || (at === card && edge.to === branch)) continue
            queue.push({ at: edge.to, pending: rest.filter((i) => !tests[i].edge(edge)) })
          }
        }
        return false
      }
      for (const cardId of [...conditionCardSet].sort()) {
        if (conditionCards.some((c) => c.cardId === cardId && c.alternative === undefined)) continue
        const branches = new Set(nodeMap.get(cardId)!.edges.map((e) => e.to))
        if (branches.size < 2) continue
        for (const branchId of branches) {
          if (onPath.has(branchId) && !canAvoid(cardId, branchId)) {
            conditionCards.push({ cardId, branchId, alternative })
          }
        }
      }
    }

    summaries.push({
      id,
      sectionId,
      endingKind,
      gates,
      ...(alternatives ? { alternatives } : {}),
      conditionCards,
      awards,
      ...(repeatOnlyFlag !== undefined ? { repeatOnlyFlag } : {}),
      ...(replayBranchFlag !== undefined ? { replayBranchFlag } : {}),
    })
  }

  return summaries
}

type NodeRefLookup = ReadonlyMap<string, { conditionRef?: { nodeId: string }; choiceRef?: { nodeId: string } }>

function matchesChoiceGate(
  cardId: string,
  branchId: string,
  gates: readonly EndingSummaryGate[],
  refs: NodeRefLookup,
): boolean {
  const menuId = refs.get(cardId)?.conditionRef?.nodeId
  const choiceId = refs.get(branchId)?.choiceRef?.nodeId
  if (!menuId || !choiceId) return false
  return gates.some(
    (gate) =>
      gate.kind === 'choice' &&
      gate.menuId === menuId &&
      gate.choiceIds.length === 1 &&
      gate.choiceIds[0] !== null &&
      gate.choiceIds[0] === choiceId,
  )
}

/** Collect all node IDs referenced by an ending summary projection. */
export function endingSummaryNodeRefs(summary: EndingSummaryProjection, refs?: NodeRefLookup): string[] {
  const ids = new Set<string>()
  const collectGate = (gate: EndingSummaryGate) => {
    if (gate.kind === 'choice') {
      ids.add(gate.menuId)
      for (const c of gate.choiceIds) if (c) ids.add(c)
    } else if (gate.kind === 'observed') {
      ids.add(gate.nodeId)
    } else if (gate.kind === 'clear') {
      for (const tid of gate.targetIds) ids.add(tid)
    }
  }
  for (const gate of summary.gates) collectGate(gate)
  for (const branch of summary.alternatives ?? []) {
    for (const gate of branch) collectGate(gate)
  }
  for (const cc of summary.conditionCards) {
    const branch = cc.alternative !== undefined ? summary.alternatives?.[cc.alternative] : undefined
    if (branch && refs && matchesChoiceGate(cc.cardId, cc.branchId, branch, refs)) continue
    ids.add(cc.cardId)
    ids.add(cc.branchId)
  }
  for (const award of summary.awards) {
    if (award.orbs > 0) ids.add(award.cardId)
    if (award.requiredEnding) ids.add(award.requiredEnding)
    for (const [from, to] of award.via ?? []) {
      ids.add(from)
      ids.add(to)
    }
  }
  return [...ids]
}

const textSeg = (text: string): CommentSelectSegment => ({ kind: 'text', text })

function joinSegments(parts: CommentSelectSegment[][], sep: string): CommentSelectSegment[] {
  const out: CommentSelectSegment[] = []
  parts.forEach((part, idx) => {
    if (idx > 0) out.push(textSeg(sep))
    out.push(...part)
  })
  return out
}

type Segments = CommentSelectSegment[]

/** One set of links for the drawer, chapter, companion and search. */
export function formatEndingSummary(
  summary: EndingSummaryProjection,
  summaries: readonly EndingSummaryProjection[],
  lang: LangKey,
  index: ReadonlyMap<
    string,
    {
      text: string
      sectionId: string
      kind: string
      conditionFormula?: ConditionFormula
      conditionRef?: { nodeId: string }
      choiceRef?: { nodeId: string }
      variantNote?: string
    }
  >,
  core: Readonly<Record<string, string>>,
): { text: string; segments: Segments } {
  const template = (key: string, slots: Record<string, Segments> = {}): Segments => {
    const value = core['endingSummary.' + key]
    if (!value?.trim()) throw Error('Missing ending summary template ' + key)
    const unused = new Set(Object.keys(slots))
    const out: Segments = []
    let last = 0
    for (const match of value.matchAll(/\{(\w+)\}/g)) {
      if (match.index > last) out.push(textSeg(value.slice(last, match.index)))
      if (!Object.hasOwn(slots, match[1])) throw Error('Unknown slot ' + match[0] + ' in ' + key)
      out.push(...slots[match[1]])
      unused.delete(match[1])
      last = match.index + match[0].length
    }
    if (unused.size) throw Error('Missing slot in ' + key + ' for ' + [...unused].join(', '))
    if (last < value.length) out.push(textSeg(value.slice(last)))
    return out
  }
  const ref = (nodeId: string): Segments => {
    const entry = index.get(nodeId)
    if (!entry?.text.trim()) throw Error('Missing ending summary reference ' + nodeId)
    return [{ kind: 'ref', text: entry.text, ref: { kind: 'node', sectionId: entry.sectionId, nodeId } }]
  }
  const options = (ids: string[]) => joinSegments(ids.map(ref), core['formula.or'])
  const replay =
    summary.replayBranchFlag === undefined
      ? undefined
      : summaries.find((s) =>
          s.awards.some((award) => award.flag === summary.replayBranchFlag && award.cardId === s.id),
        )
  const formatGate = (gate: EndingSummaryGate): Segments => {
    switch (gate.kind) {
      case 'orbs': {
        const { exact, minimum, maximum, matches } = gate
        if (exact !== undefined) return [textSeg(formatOrbBound(core, matches ? 'exact' : 'notExact', exact))]
        if (minimum !== undefined)
          return [textSeg(formatOrbBound(core, matches ? 'minimum' : 'maximum', matches ? minimum : minimum - 1))]
        if (maximum !== undefined)
          return [textSeg(formatOrbBound(core, matches ? 'maximum' : 'minimum', matches ? maximum : maximum + 1))]
        throw Error('Missing orb bound for ' + summary.id)
      }
      case 'clear':
        if (!gate.matches && gate.flag === summary.replayBranchFlag && replay === summary) {
          return template('automatic')
        }
        return template(gate.matches ? 'clearRequired' : 'clearAbsent', { target: options(gate.targetIds) })
      case 'observed':
        return template(gate.present ? 'observed' : 'notObserved', { node: ref(gate.nodeId) })
      case 'choice': {
        const menu = ref(gate.menuId)
        const choices = gate.choiceIds.filter((c) => c !== null)
        if (!choices.length) return template('skipMenu', { menu })
        return template(gate.choiceIds.includes(null) ? 'choiceOrSkip' : 'choiceAt', {
          menu,
          options: options(choices),
        })
      }
    }
  }

  const matchesOrbConditionCard = (gate: EndingSummaryGate, cards: readonly EndingSummaryConditionCard[]) =>
    gate.kind === 'orbs' &&
    cards.some(({ cardId }) => {
      const formula = index.get(cardId)?.conditionFormula
      return (
        formula?.kind === 'orbs' &&
        ('minimum' in formula
          ? formula.minimum === gate.minimum
          : 'maximum' in formula
            ? formula.maximum === gate.maximum
            : formula.exact === gate.exact)
      )
    })

  const lines: Segments[] = []
  if (summary.repeatOnlyFlag !== undefined) lines.push(template('repeatOnly'))
  const unscopedConditions = summary.conditionCards.filter((c) => c.alternative === undefined)
  for (const gate of summary.gates) {
    // A linked, single-bound condition already states this orb count.
    if (gate.kind === 'orbs' && gate.matches && matchesOrbConditionCard(gate, unscopedConditions)) continue
    lines.push(formatGate(gate))
    // One physical question can change its answers with the partner.
    const variant = gate.kind === 'choice' && index.get(gate.menuId)?.variantNote
    if (variant) lines.push([textSeg(variant)])
  }
  for (const { cardId, branchId } of unscopedConditions) {
    lines.push(template('conditionBranch', { card: ref(cardId), branch: ref(branchId) }))
  }
  if (summary.alternatives) {
    const branches = [...summary.alternatives.entries()]
    if (replay) {
      branches.sort(
        ([, a], [, b]) => Number(a.some((g) => g.kind === 'choice')) - Number(b.some((g) => g.kind === 'choice')),
      )
    }
    const paths = branches.map(([alternative, branch]) => {
      const conditions = summary.conditionCards.filter(
        (c) => c.alternative === alternative && !matchesChoiceGate(c.cardId, c.branchId, branch, index),
      )
      const gates = branch.filter((gate) => !matchesOrbConditionCard(gate, conditions))
      const path = joinSegments(
        [
          ...gates.map(formatGate),
          ...conditions.map(({ cardId, branchId }) =>
            template('conditionBranch', { card: ref(cardId), branch: ref(branchId) }),
          ),
        ],
        core['formula.and'],
      )
      if (!replay || !branch.some((g) => g.kind === 'choice')) return path
      return replay === summary
        ? template('onReplay', { path })
        : template('afterEnding', { ending: ref(replay.id), path })
    })
    lines.push(template('anyPath', { items: joinSegments(paths, '\n– ') }))
  }

  const awards = (group: EndingSummaryAward[]) =>
    joinSegments(
      group.map((a) => ref(a.cardId)),
      localeSeparator(lang),
    )
  const firstClear = summary.awards.filter((a) => a.firstClearOnly)
  if (firstClear.length) lines.push(template('firstClear', { items: awards(firstClear) }))
  const conditional = new Map<string, EndingSummaryAward[]>()
  for (const award of summary.awards) {
    if (!award.conditional) continue
    const key = JSON.stringify([award.requiredEnding, award.via])
    conditional.set(key, [...(conditional.get(key) ?? []), award])
  }
  for (const group of conditional.values()) {
    const { requiredEnding, via } = group[0]
    lines.push(template('conditional', { items: awards(group) }))
    if (requiredEnding) lines.push(template('clearRequired', { target: ref(requiredEnding) }))
    for (const [from, to] of via ?? []) {
      lines.push(
        index.get(from)?.kind === 'condition'
          ? template('conditionBranch', { card: ref(from), branch: ref(to) })
          : template('choiceAt', { menu: ref(from), options: ref(to) }),
      )
    }
  }
  if (summary.awards.some((a) => a.spend)) lines.push(template('spend'))
  for (const other of summaries) {
    for (const award of other.awards) {
      if (award.requiredEnding === summary.id) {
        lines.push(template('collectLater', { orb: ref(award.cardId), ending: ref(other.id) }))
      }
    }
  }
  const segments = joinSegments(lines, '\n')
  return { text: selectSegmentText(segments), segments }
}
