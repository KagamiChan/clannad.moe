import { classifyDetailNode, type SkipCauses } from '@clannad/core/node-schema'
import { skipBadgeKind, skipPaths, type SkipPaths, type SkipPath } from '@clannad/core/skip-causes'
import { guard } from '@clannad/core/planner-transition'
import type { NeutralNode, NeutralSection } from '@clannad/core/types'
import type { PlannerGraph } from '@clannad/core/planner-types'
import type { Check } from '../planner/validate-fields.ts'
import { historySets } from '../planner/generate-planner.ts'

export function checkSkipCauses(
  data: SkipCauses,
  sections: Iterable<NeutralSection>,
  planner: PlannerGraph,
  check: Check,
  rendered?: Record<string, SkipPaths>,
) {
  const nodes = new Map(planner.nodes.map((n) => [n.id, n]))
  const menus = new Set(planner.nodes.filter((n) => n.menu).map((n) => n.id))
  const incoming = new Map<string, Set<string>>()
  for (const node of planner.nodes)
    for (const { to } of node.edges) {
      if (!incoming.has(to)) incoming.set(to, new Set())
      incoming.get(to)!.add(node.id)
    }
  function ancestorsOf(ids: Iterable<string>) {
    const result = new Set(ids)
    for (const id of result) for (const from of incoming.get(id) ?? []) result.add(from)
    return result
  }

  const conditions = new Map<string, { parent: NeutralNode; section: NeutralSection }>()
  const used = new Set<string>()
  const formulaSources = new Set<string>()
  const branches = new Map<string, { source: string; mixed: boolean }>()
  for (const section of sections)
    for (const node of section.nodes) {
      if (node.kind === 'condition') conditions.set(node.id, { parent: node, section })
      if (!skipBadgeKind(node)) continue
      const model = classifyDetailNode(node, section, menus)
      if (model.semanticKind !== 'condition-branch') {
        check(false, node.id + ': skip marker outside condition branch')
        continue
      }
      const parent = model.parent
      if (node.choiceRef) {
        const children = new Set(section.edges.filter((e) => e.from === parent.id).map((e) => e.to))
        check(
          !section.nodes.some((n) => children.has(n.id) && n.skippedOnly),
          node.id + ': skip belongs to the absent-only sibling',
        )
      }
      const context = parent.conditionFormula?.kind === 'any' && parent.conditionFormula.contextChoice
      const source = parent.conditionRef?.nodeId ?? (context && nodes.get(context)?.pick?.[0])
      if (!source || !menus.has(source) || !data.causes[source]) {
        check(false, node.id + ': missing skip cause')
        continue
      }
      used.add(source)
      branches.set(node.id, { source, mixed: !!node.includesSkipped })
      if (parent.conditionFormula) {
        formulaSources.add(source)
        const edges = nodes.get(parent.id)!.edges.filter((e) => e.to === node.id)
        if (parent.conditionFormula.kind === 'picked') {
          const matches = edges.some(({ gates }) =>
            gates?.some((g) => g.kind === 'history' && g.key === source && g.accepts.includes(null)),
          )
          check(matches, node.id + ': skip cause inconsistent with formula')
        } else {
          // A skipped menu on this formula arm requires missing a second choice.
          // The other bypass of the menu selects the opposite result.
          const items = data.causes[source].expr.items
          const pick = nodes.get(items[0].ref.nodeId)?.pick
          const matches =
            pick &&
            edges.some(
              ({ gates }) =>
                gates?.some((g) => g.kind === 'history' && g.key === source && g.accepts.includes(null)) &&
                gates.some(
                  (g) =>
                    g.kind === 'history' &&
                    g.key === pick[0] &&
                    g.accepts.includes(null) &&
                    !g.accepts.includes(pick[1]),
                ),
            )
          check(items.length === 1 && matches, node.id + ': skip cause inconsistent with formula')
        }
      }
    }

  for (const [source, cause] of Object.entries(data.causes)) {
    check(used.has(source), 'unused skip cause ' + source)
    const entrances = new Set<string>()
    for (const { ref, kind, parentId } of cause.expr.items) {
      const node = nodes.get(ref.nodeId)
      const parent = nodes.get(parentId)
      check(
        node &&
          parent &&
          planner.sections[node.section] === ref.sectionId &&
          parent.section === node.section &&
          parent.edges.some((e) => e.to === node.id) &&
          parent.edges.some((e) => e.to !== node.id) &&
          (kind === 'picked' ? node.pick?.[0] === parentId : conditions.has(parentId) && !node.pick) &&
          !entrances.has(node.id),
        source + ': invalid skip entrance ' + ref.nodeId,
      )
      entrances.add(ref.nodeId)
    }

    // Explicit bypasses must leave the source's ancestor graph. In
    // particular, an entrance that accepts null is not a named refusal.
    const ancestors = ancestorsOf([source])
    // Every path around the menu leaves its ancestors once. Count that
    // first exit only if it can rejoin a continuation of the menu.
    const exits = new Set<string>()
    if (cause.bypasses) {
      const downstream = new Set([source])
      for (const id of downstream) for (const edge of nodes.get(id)!.edges) downstream.add(edge.to)
      const rejoining = ancestorsOf(downstream)
      for (const id of ancestors) {
        if (id === source) continue
        for (const { to } of nodes.get(id)!.edges) {
          if (!ancestors.has(to) && rejoining.has(to)) exits.add(id + '→' + to)
        }
      }
    }
    for (const { parentId, nodeId, skipped } of cause.bypasses ?? []) {
      const node = nodes.get(nodeId)
      check(
        node && node.section === nodes.get(source)!.section && exits.delete(parentId + '→' + nodeId),
        source + ': invalid bypass ' + nodeId,
      )
      const fallback = node?.gates?.find((g) => g.kind === 'history' && g.accepts.includes(null))
      check(
        skipped === (fallback?.kind === 'history' ? fallback.key : undefined) && (!skipped || data.causes[skipped]),
        source + ': invalid fallback ' + nodeId,
      )
    }
    for (const exit of exits) check(false, source + ': missing bypass ' + exit)
    for (const { ref, parentId } of cause.expr.items) {
      if (!nodes.get(ref.nodeId)?.gates?.some((g) => g.kind === 'history' && g.accepts.includes(null))) continue
      for (const edge of nodes.get(parentId)!.edges)
        if (!ancestors.has(edge.to)) {
          check(
            cause.bypasses?.some((b) => b.nodeId === edge.to),
            source + ': missing explicit bypass ' + edge.to,
          )
        }
    }

    // Walk every incoming path back to the declared cut. All intermediate
    // branches must reconverge at the menu, except for formula-scoped skips.
    const pending = [source]
    const visited = new Set<string>()
    const found = new Set<string>()
    while (pending.length) {
      const id = pending.pop()!
      if (visited.has(id)) continue
      visited.add(id)
      if (entrances.has(id)) found.add(id)
      else {
        const previous = incoming.get(id)
        check(previous?.size, source + ': uncovered skip path at ' + id)
        if (previous) pending.push(...previous)
      }
    }
    check(found.size === entrances.size, source + ': unrelated skip entrance')
    if (!formulaSources.has(source)) {
      for (const id of visited)
        if (id !== source)
          check(
            nodes.get(id)!.edges.every((e) => visited.has(e.to)),
            source + ': bypass from ' + id,
          )
    }
  }
  // Observe the actual exit or entrance, including automatic branches.
  // Testing just its choice gate would also accept paths that never visit it.
  const observed = new Set(
    Object.values(data.causes).flatMap((cause) => [
      ...cause.expr.items.map((item) => item.ref.nodeId),
      ...(cause.bypasses ?? []).map((item) => item.nodeId),
    ]),
  )
  const sets = historySets({
    ...planner,
    nodes: planner.nodes.map((n) => (observed.has(n.id) ? { ...n, seen: true } : n)),
  })
  const { equals, reachable, and, or, invert, guards, witness, project } = sets
  const coverage = { conditions: 0, outcomes: 0, directMenus: 0, reachableAnswers: 0, formulas: 0 }
  const paths: Record<string, SkipPaths> = {}
  for (const [conditionId, { parent, section }] of conditions) {
    const { edges } = nodes.get(conditionId)!
    if (edges.some((e) => e.unresolved || (e.basis && !e.modeled))) continue
    const ref = parent.conditionRef?.nodeId
    const hasDirectMenu = !!(ref && planner.questions[ref])
    const inputs = new Set<string>()
    if (hasDirectMenu) inputs.add(ref)
    const outcomes = new Map<string, number>()
    // Query membership in P at the parent. Only A includes the child's
    // entry guards. Parallel edges are alternatives for the same outcome.
    for (const { to, gates } of edges) {
      const child = nodes.get(to)!
      for (const g of [...(gates ?? []), ...(child.gates ?? [])]) inputs.add(guard(g).key)
      const accepts = and(guards(gates), guards(child.gates))
      outcomes.set(to, or(outcomes.get(to) ?? 0, accepts))
    }
    const queryKeys = new Set(inputs)
    const seenCauses = new Set<string>()
    let hasBranch = false
    function collectCauseKeys(sourceKey: string) {
      if (seenCauses.has(sourceKey)) return
      seenCauses.add(sourceKey)
      queryKeys.add(sourceKey)
      const cause = data.causes[sourceKey]
      if (!cause) return
      if (!cause.bypasses) {
        for (const item of cause.expr.items) queryKeys.add(item.ref.nodeId)
      } else {
        for (const { nodeId, skipped } of cause.bypasses) {
          queryKeys.add(nodeId)
          if (skipped) collectCauseKeys(skipped)
        }
      }
    }
    for (const id of outcomes.keys()) {
      const branch = branches.get(id)
      if (branch) {
        hasBranch = true
        collectCauseKeys(branch.source)
      }
    }
    // Conditions with neither a direct menu nor a skip badge only run
    // unsatisfiable partition checks (uncovered / conflicting), which prune
    // to 0 immediately under direct backward(). Project when satisfiable
    // answer or skip-path queries will run at this conditionId.
    const projected = hasDirectMenu || hasBranch ? project(conditionId, queryKeys) : undefined
    const reachableAt = (query: number) => (projected ? projected.reachable(query) : reachable(conditionId, query))
    if (hasDirectMenu) {
      coverage.directMenus++
      for (const answer of [null, ...planner.questions[ref]])
        if (reachableAt(equals(ref, answer))) coverage.reachableAnswers++
    }
    if (parent.conditionFormula) coverage.formulas++
    coverage.conditions++
    coverage.outcomes += outcomes.size
    function reject(reason: string, ids: string[], query: number) {
      if (!query || !reachableAt(query)) return
      // A deleted edge may leave its branch card at the same script point.
      const detached = section.nodes.filter(
        (n) =>
          !incoming.has(n.id) &&
          n.scriptPoints?.some(
            (p) => p.branch !== undefined && parent.scriptPoints?.some((q) => q.scene === p.scene && q.line === p.line),
          ),
      )
      check(
        false,
        reason +
          ' ' +
          JSON.stringify({
            conditionId,
            sourceOccurrence: [...inputs],
            outcomes: ids,
            detachedOutcomes: detached.map((n) => n.id),
            witness: witness(conditionId, query, inputs),
          }),
      )
    }
    reject('uncovered parent history', [...outcomes.keys()], invert([...outcomes.values()].reduce(or, 0)))
    for (const [id, accepts] of outcomes) {
      for (const [other, set] of outcomes) {
        if (other === id) break
        reject('conflicting outcomes', [other, id], and(set, accepts))
      }
    }
    for (const [id, accepts] of outcomes) {
      const branch = branches.get(id)
      if (!branch) continue
      const { source, mixed } = branch
      const absent = and(accepts, equals(source, null))
      const answered = and(accepts, invert(equals(source, null)))
      check(reachableAt(absent), id + ': unreachable skipped menu ' + source)
      if (mixed) check(reachableAt(answered), id + ': mixed badge lacks an answer for ' + source)
      else reject('absent-only badge accepts an answer', [id], answered)
      const cause = data.causes[source]
      const excluded = !cause.bypasses
      const witnesses = new Map<number, boolean>()
      function possible(query: number) {
        if (!witnesses.has(query)) witnesses.set(query, reachableAt(query))
        return witnesses.get(query)!
      }
      const compatible = (path: SkipPath[]) =>
        possible(
          path.reduce((set, { nodeId, skipped }) => {
            const visit = and(set, equals(nodeId, excluded ? null : nodeId))
            return skipped ? and(visit, equals(skipped, null)) : visit
          }, absent),
        )
      const rows = rendered ? rendered[id] : skipPaths(source, data, compatible)
      check(rows?.source === source && rows.excluded === excluded && rows.items.length, id + ': missing skip paths')
      if (!rows) continue

      // Independently enumerate witnessed tuples, carrying the symbolic
      // intersection down each chain even when an ancestor row is shared.
      const tuple = ({ parentId, nodeId, skipped }: SkipPath) => JSON.stringify([parentId, nodeId, skipped])
      const expected = new Set<string>()
      const expanded = new Set<string>()
      function collect(key: string, prefix: number) {
        const state = key + ':' + prefix
        if (expanded.has(state)) return
        expanded.add(state)
        for (const { parentId, nodeId, skipped } of data.causes[key].bypasses ?? []) {
          const visit = and(prefix, equals(nodeId, nodeId))
          if (!possible(visit)) continue
          if (skipped && possible(and(visit, equals(skipped, null)))) {
            expected.add(tuple({ parentId, nodeId, skipped }))
            collect(skipped, and(visit, equals(skipped, null)))
          } else expected.add(tuple({ parentId, nodeId }))
        }
      }
      if (excluded) {
        for (const { parentId, ref } of cause.expr.items)
          if (possible(and(absent, equals(ref.nodeId, null)))) expected.add(tuple({ parentId, nodeId: ref.nodeId }))
      } else collect(source, absent)
      const seen = new Set<string>()
      for (const row of rows.items) {
        const key = tuple(row)
        check(!seen.has(key), id + ': duplicate skip path ' + key)
        seen.add(key)
        check(expected.delete(key), id + ': incompatible skip path ' + row.nodeId + ' ' + key)
      }
      for (const key of expected) check(false, id + ': missing skip path ' + key)
      paths[id] = rows
    }
  }
  for (const id of branches.keys()) check(paths[id], id + ': unchecked skip badge')
  return { branches: branches.size, sources: used.size, coverage, paths }
}
