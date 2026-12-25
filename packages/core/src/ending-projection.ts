import { localeSeparator, type LangKey } from './language.ts'
import { selectSegmentText } from './node-labels.ts'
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
import type { CommentSelectSegment } from './types.ts'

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

const MAX_CHOICE_GATES = 4
const MAX_CONDITION_CARDS = 3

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
    const present = gate.accepts.some((v) => v !== null)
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
 * Deterministically project ending summary records for all 51 ending targets
 * (49 `quit` endings with `endingKind` plus 2 `lightOutcomes` wishes) from the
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
    if (!entries.length) return { canReachTarget, onPath, entries, doms: new Set([targetId]) }
    const doms = new Set<string>([targetId])
    for (const candidate of canReachTarget) {
      if (candidate === targetId) continue
      // Check if targetId is reachable from any entry without visiting candidate.
      const seen = new Set<string>()
      const queue: string[] = []
      for (const entry of entries) {
        if (entry !== candidate) {
          seen.add(entry)
          queue.push(entry)
        }
      }
      let reached = false
      while (queue.length && !reached) {
        const cur = queue.shift()!
        if (cur === targetId) {
          reached = true
          break
        }
        for (const edge of nodeMap.get(cur)?.edges ?? []) {
          if (edge.to === candidate || !canReachTarget.has(edge.to) || seen.has(edge.to)) continue
          seen.add(edge.to)
          queue.push(edge.to)
        }
      }
      if (!reached) doms.add(candidate)
    }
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

  function summaryGateHoldsOnEveryPath(
    targetId: string,
    canReachTarget: ReadonlySet<string>,
    entries: readonly string[],
    gate: EndingSummaryGate,
  ): boolean {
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
          pg.accepts.some((v) => v !== null) === gate.present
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
    return holdsOnEveryPath(
      targetId,
      canReachTarget,
      entries,
      (pn) => {
        if (
          gate.kind === 'choice' &&
          !gate.school &&
          pn.pick &&
          pn.pick[0] === gate.menuId &&
          gate.choiceIds.includes(pn.pick[1])
        ) {
          return true
        }
        return (pn.gates ?? []).some(matchPlannerGate)
      },
      (_from, edge) => (edge.gates ?? []).some(matchPlannerGate),
    )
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
      awardFlags.add(flag)
      awards.push({
        cardId: nid,
        flag,
        orbs,
        ...(isSpend ? { spend: true } : {}),
        ...(isOrbAward && isUnconditionalOrb ? { firstClearOnly: true } : {}),
        ...(isOrbAward && !isUnconditionalOrb ? { conditional: true } : {}),
      })
    }

    // 4. Repeat-only flag (every boundary path requires clear(flag, true)) and replayBranchFlag (graph.replayClear).
    let repeatOnlyFlag: number | undefined
    const boundaryClearTrueFlags = boundary.map((b) => {
      const fromGates = !entriesForSection.has(b.from) ? (nodeMap.get(b.from)?.gates ?? []) : []
      const gates = [...fromGates, ...(b.edge.gates ?? []), ...(nodeMap.get(b.to)?.gates ?? [])]
      return new Set(gates.flatMap((g) => (g.kind === 'clear' && g.matches ? [g.flag] : [])))
    })
    if (boundaryClearTrueFlags.length > 0) {
      const commonTrue = [...boundaryClearTrueFlags[0]].filter(
        (flag) => flag !== graph.replayClear && boundaryClearTrueFlags.every((set) => set.has(flag)),
      )
      if (commonTrue.length === 1 && clearAwardCards.size > 0) {
        // Confirm flag corresponds to an orb clear award (repeat bypass target like sunohara_0570).
        const targetCard = graph.clears[commonTrue[0]]
        if (targetCard && clearAwardCards.has(targetCard)) {
          repeatOnlyFlag = commonTrue[0]
        }
      }
    }

    let replayBranchFlag: number | undefined
    const hasReplayClearGate = (gates: readonly Gate[] | undefined) =>
      gates?.some((g) => g.kind === 'clear' && g.flag === graph.replayClear) ?? false
    if (
      [...canReachTarget].some((nid) => {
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

    // 5a. Unconditional persistent gates: from dominating section nodes/edges (excluding section entry unlock gates)
    //     and boundary persistent gates common to EVERY boundary path entering the basin.
    for (const domId of [...doms].sort()) {
      const pn = nodeMap.get(domId)
      if (!pn) continue
      if (!entriesForSection.has(domId)) {
        for (const g of pn.gates ?? []) {
          if (g.kind === 'history') continue
          if (g.kind === 'clear' && shouldSkipClearGate(g.flag, g.matches)) continue
          addGate(toSummaryGate(g, graph, menuIds), persistentGates)
        }
      }
      // If a dominating node has a single edge into canReachTarget, every path to targetId traverses that edge.
      const domEdges = pn.edges.filter((e) => canReachTarget.has(e.to))
      if (domEdges.length === 1) {
        for (const g of domEdges[0].gates ?? []) {
          if (g.kind === 'history') continue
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

    // 5b. Abstracted condition cards on boundary edges or immediate parent of a wish/boundary node.
    const conditionCardSet = new Set<string>()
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
    for (const b of boundary) {
      if (b.edge.basis && abstractedNodes.has(b.from) && !isPureAwardGuard(b.from)) {
        conditionCardSet.add(b.from)
      }
      // For wish options or single-step nodes under an abstracted condition (e.g. nagisa_1270 -> nagisa_1310 -> nagisa_1330, kotomi_0650 -> kotomi_0670 -> kotomi_0680 -> kotomi_0690)
      if (!b.edge.basis) {
        for (const { from: parentFrom, edge: parentEdge } of rev.get(b.from) ?? []) {
          if (
            parentEdge.basis &&
            nodeMap.get(parentFrom)?.section === secIdx &&
            abstractedNodes.has(parentFrom) &&
            !isPureAwardGuard(parentFrom)
          ) {
            conditionCardSet.add(parentFrom)
          }
          // One more hop for condition -> branch -> menu -> choice (e.g. kotomi_0650 -> kotomi_0670 -> kotomi_0680)
          if (nodeMap.get(b.from)?.menu && nodeMap.get(parentFrom)?.section === secIdx) {
            for (const { from: grandFrom, edge: grandEdge } of rev.get(parentFrom) ?? []) {
              if (
                grandEdge.basis &&
                nodeMap.get(grandFrom)?.section === secIdx &&
                abstractedNodes.has(grandFrom) &&
                !isPureAwardGuard(grandFrom)
              ) {
                conditionCardSet.add(grandFrom)
              }
            }
          }
        }
      }
    }
    const conditionCards: EndingSummaryConditionCard[] = [...conditionCardSet]
      .sort()
      .flatMap((cardId) => {
        if (!onPath.has(cardId) || !doms.has(cardId)) return []
        const pn = nodeMap.get(cardId)
        const allBranches = [...new Set((pn?.edges ?? []).map((e) => e.to))]
        const onPathBranches = allBranches.filter((branchId) => onPath.has(branchId))
        if (onPathBranches.length !== 1 || onPathBranches.length >= allBranches.length) return []
        const branchId = onPathBranches[0]
        if (!doms.has(branchId)) return []
        return [{ cardId, branchId }]
      })
      .slice(0, MAX_CONDITION_CARDS)

    // 5c. Minimal decisive choice / observation gates:
    //     - Unconditional gates (`gates`) MUST hold on EVERY in-section path to `id`.
    //     - Multi-path endings whose boundaries diverge into distinct branch conditions
    //       expose their alternative paths in `alternatives` instead of conflating them
    //       as unconditional requirements.
    const choicesByMenu = new Map<string, { school: boolean; choiceIds: Set<string | null> }>()
    const dominatingChoiceKeys = new Set<string>()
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
        dominatingChoiceKeys.add(`${pn.pick[0]}:0`)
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

    if (boundary.length === 1) {
      for (const gate of boundaryBranches[0] ?? []) {
        if (gate.kind === 'choice') {
          if (summaryGateHoldsOnEveryPath(id, canReachTarget, entries, gate)) {
            recordChoice(gate.menuId, gate.choiceIds, Boolean(gate.school))
          }
        } else if (gate.kind === 'observed') {
          if (summaryGateHoldsOnEveryPath(id, canReachTarget, entries, gate)) {
            addGate(gate, otherHistoryGates)
          }
        }
      }
    }

    const choiceGates: EndingSummaryGate[] = []
    const sortedChoices = [...choicesByMenu.entries()].sort((a, b) => {
      const aDom = dominatingChoiceKeys.has(a[0]) ? 0 : 1
      const bDom = dominatingChoiceKeys.has(b[0]) ? 0 : 1
      return aDom - bDom || a[0].localeCompare(b[0])
    })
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

    const boundedHistory = [...choiceGates, ...otherHistoryGates].slice(0, MAX_CHOICE_GATES)
    const gates: EndingSummaryGate[] = [...persistentGates, ...boundedHistory]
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

/** Collect all node IDs referenced by an ending summary projection. */
export function endingSummaryNodeRefs(summary: EndingSummaryProjection): string[] {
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
    ids.add(cc.cardId)
    ids.add(cc.branchId)
  }
  for (const award of summary.awards) {
    if (award.orbs !== 0) ids.add(award.cardId)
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

function renderTemplate(template: string, slots: Record<string, CommentSelectSegment[]>): CommentSelectSegment[] {
  const out: CommentSelectSegment[] = []
  let last = 0
  for (const match of template.matchAll(/\{([a-zA-Z0-9_]+)\}/g)) {
    const at = match.index ?? 0
    if (at > last) out.push(textSeg(template.slice(last, at)))
    const replacement = slots[match[1]]
    if (replacement) out.push(...replacement)
    last = at + match[0].length
  }
  if (last < template.length) out.push(textSeg(template.slice(last)))
  return out
}

function mergeAdjacentText(segments: CommentSelectSegment[]): CommentSelectSegment[] {
  const out: CommentSelectSegment[] = []
  for (const seg of segments) {
    if (seg.kind === 'text' && seg.text === '') continue
    const prev = out[out.length - 1]
    if (seg.kind === 'text' && prev?.kind === 'text') {
      prev.text += seg.text
    } else {
      out.push(seg.kind === 'text' ? { kind: 'text', text: seg.text } : seg)
    }
  }
  return out
}

/**
 * Format a projected ending summary record into `CommentSelectSegment[]` and
 * plain search text for `zh`, `en`, or `ja` using `core` locale templates.
 */
export function formatEndingSummary(
  summary: EndingSummaryProjection,
  lang: LangKey,
  index: ReadonlyMap<string, { text: string; sectionId: string }>,
  core: Readonly<Record<string, string>>,
): { text: string; segments: CommentSelectSegment[] } {
  const listSep = core['endingSummary.listSep'] ?? localeSeparator(lang)
  const clauseSep = core['endingSummary.clauseSep'] ?? (lang === 'en' ? ' ' : '')
  const orSep = core['formula.or'] ?? ' / '
  const branchOrSep = core['endingSummary.branchOr'] ?? orSep
  const branchAndSep = core['endingSummary.branchAnd'] ?? listSep

  const nodeRef = (nodeId: string): CommentSelectSegment => {
    const entry = index.get(nodeId)
    if (!entry) throw Error(`Missing ending summary reference ${nodeId}`)
    return { kind: 'ref', text: entry.text, ref: { kind: 'node', sectionId: entry.sectionId, nodeId } }
  }

  const formatGate = (gate: EndingSummaryGate): CommentSelectSegment[] => {
    if (gate.kind === 'orbs') {
      if (gate.exact !== undefined) {
        const key = gate.matches ? 'endingSummary.orbsExact' : 'endingSummary.orbsNotExact'
        return renderTemplate(core[key], { count: [textSeg(String(gate.exact))] })
      }
      if (gate.minimum !== undefined) {
        const key = gate.matches
          ? gate.minimum === 1
            ? 'endingSummary.orbsMinOne'
            : 'endingSummary.orbsMin'
          : 'endingSummary.orbsBelow'
        return renderTemplate(core[key], { count: [textSeg(String(gate.minimum))] })
      }
      if (gate.maximum !== undefined) {
        const key = gate.matches ? 'endingSummary.orbsMax' : 'endingSummary.orbsAbove'
        return renderTemplate(core[key], { count: [textSeg(String(gate.maximum))] })
      }
      return []
    }
    if (gate.kind === 'clear') {
      const key = gate.matches ? 'endingSummary.clearRequired' : 'endingSummary.clearAbsent'
      const targetList = joinSegments(
        gate.targetIds.map((tid) => [nodeRef(tid)]),
        orSep,
      )
      return renderTemplate(core[key], { target: targetList })
    }
    if (gate.kind === 'choice') {
      const nonNull = gate.choiceIds.filter((c): c is string => c !== null)
      const allowsSkip = gate.choiceIds.includes(null)
      if (nonNull.length === 0 && allowsSkip) {
        return renderTemplate(core['endingSummary.skipMenu'], { menu: [nodeRef(gate.menuId)] })
      }
      const optionList = joinSegments(
        nonNull.map((c) => [nodeRef(c)]),
        orSep,
      )
      const key = allowsSkip ? 'endingSummary.choiceOrSkip' : 'endingSummary.choiceAt'
      return renderTemplate(core[key], { menu: [nodeRef(gate.menuId)], options: optionList })
    }
    const key = gate.present ? 'endingSummary.observed' : 'endingSummary.notObserved'
    return renderTemplate(core[key], { node: [nodeRef(gate.nodeId)] })
  }

  const clauses: CommentSelectSegment[][] = []

  // 1. Repeat-only notice (e.g. Sunohara Good Ending 2).
  if (summary.repeatOnlyFlag !== undefined) {
    clauses.push(renderTemplate(core['endingSummary.repeatOnly'], {}))
  }

  // 2. Unconditional persistent gates (orbs and clear flags).
  const persistentParts: CommentSelectSegment[][] = []
  for (const gate of summary.gates) {
    if (gate.kind === 'orbs' || gate.kind === 'clear') {
      const rendered = formatGate(gate)
      if (rendered.length) persistentParts.push(rendered)
    }
  }
  if (persistentParts.length) {
    clauses.push(renderTemplate(core['endingSummary.requires'], { items: joinSegments(persistentParts, listSep) }))
  }

  // 3. Unconditional key choices & observations.
  const choiceParts: CommentSelectSegment[][] = []
  for (const gate of summary.gates) {
    if (gate.kind === 'choice' || gate.kind === 'observed') {
      const rendered = formatGate(gate)
      if (rendered.length) choiceParts.push(rendered)
    }
  }
  if (choiceParts.length) {
    clauses.push(renderTemplate(core['endingSummary.keyChoices'], { items: joinSegments(choiceParts, listSep) }))
  }

  // 3b. Alternative ending paths (disjunction of branch conjunctions).
  if (summary.alternatives?.length) {
    const branchParts = summary.alternatives.map((branch) => joinSegments(branch.map(formatGate), branchAndSep))
    clauses.push(renderTemplate(core['endingSummary.anyPath'], { items: joinSegments(branchParts, branchOrSep) }))
  }

  // 4. Abstracted condition cards with unambiguous branch polarity (transparent links instead of unverified score prose).
  if (summary.conditionCards.length) {
    const branchTemplate = core['endingSummary.conditionBranch'] ?? '{card} → {branch}'
    const cards = joinSegments(
      summary.conditionCards.map((cc) =>
        renderTemplate(branchTemplate, {
          card: [nodeRef(cc.cardId)],
          branch: [nodeRef(cc.branchId)],
        }),
      ),
      listSep,
    )
    clauses.push(renderTemplate(core['endingSummary.conditionCards'], { items: cards }))
  }

  // 5. Awards (unconditional first-clear orb awards, conditional orb awards, and orb spends).
  const unconditionalOrbAwards = summary.awards.filter((a) => a.orbs > 0 && !a.conditional)
  const conditionalOrbAwards = summary.awards.filter((a) => a.orbs > 0 && a.conditional)
  const spendAwards = summary.awards.filter((a) => a.orbs < 0 || a.spend)
  if (unconditionalOrbAwards.length) {
    const items = joinSegments(
      unconditionalOrbAwards.map((a) => [nodeRef(a.cardId)]),
      listSep,
    )
    const allFirstClear = unconditionalOrbAwards.every((a) => a.firstClearOnly)
    const key = allFirstClear ? 'endingSummary.orbAwardFirstClear' : 'endingSummary.orbAward'
    clauses.push(renderTemplate(core[key], { items }))
  }
  if (conditionalOrbAwards.length) {
    const items = joinSegments(
      conditionalOrbAwards.map((a) => [nodeRef(a.cardId)]),
      listSep,
    )
    clauses.push(renderTemplate(core['endingSummary.orbAwardConditional'], { items }))
  }
  if (spendAwards.length) {
    clauses.push(renderTemplate(core['endingSummary.orbSpend'], {}))
  }

  // 6. Replay branch notice (After Story True / Ushio replay choice after replayClear).
  if (summary.replayBranchFlag !== undefined) {
    clauses.push(renderTemplate(core['endingSummary.replayBranch'], {}))
  }

  // Fallback if an ending has only a clear flag or route completion with no special gates.
  if (!clauses.length) {
    const key =
      summary.endingKind === 'good' || summary.endingKind === 'true'
        ? 'endingSummary.routeClear'
        : 'endingSummary.routeEnding'
    clauses.push(renderTemplate(core[key], {}))
  }

  const segments = mergeAdjacentText(joinSegments(clauses, clauseSep))
  return { text: selectSegmentText(segments), segments }
}
