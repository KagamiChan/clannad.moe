import { classifyDetailNode, type SkipCauses } from '../web/src/node-schema.ts'
import { skipBadgeKind, skipSource, skipPaths, type SkipPaths, type SkipPath } from '../web/src/skip-causes.ts'
import type { NeutralSection } from '../web/src/types.ts'
import type { PlannerGraph } from '../web/src/planner-types.ts'
import type { Check } from './validate-fields.ts'
import { historySets } from './generate-planner.ts'

export function checkSkipCauses(data: SkipCauses, sections: Iterable<NeutralSection>, planner: PlannerGraph, check: Check, rendered?: Record<string, SkipPaths>) {
  const nodes = new Map(planner.nodes.map(n => [n.id, n]))
  const menus = new Set(planner.nodes.filter(n => n.menu).map(n => n.id))
  const incoming = new Map<string, Set<string>>()
  for (const node of planner.nodes) for (const { to } of node.edges) {
    if (!incoming.has(to)) incoming.set(to, new Set())
    incoming.get(to)!.add(node.id)
  }
  function ancestorsOf(ids: Iterable<string>) {
    const result = new Set(ids)
    for (const id of result) for (const from of incoming.get(id) ?? []) result.add(from)
    return result
  }

  const conditions = new Set<string>()
  const used = new Set<string>()
  const formulas = new Set<string>()
  const branches = new Map<string, string>()
  for (const section of sections) for (const node of section.nodes) {
    if (node.kind === 'condition') conditions.add(node.id)
    if (!skipBadgeKind(node)) continue
    const model = classifyDetailNode(node, section, menus)
    if (model.semanticKind !== 'condition-branch') {
      check(false, node.id + ': skip marker outside condition branch')
      continue
    }
    const parent = model.parent
    if (node.choiceRef) {
      const children = new Set(section.edges.filter(e => e.from === parent.id).map(e => e.to))
      check(!section.nodes.some(n => children.has(n.id) && n.skippedOnly),
        node.id + ': skip belongs to the absent-only sibling')
    }
    const source = skipSource(parent, node, data)
    if (!source || !menus.has(source) || !data.causes[source]) {
      check(false, node.id + ': missing skip cause')
      continue
    }
    used.add(source)
    branches.set(node.id, source)
    if (!model.source) {
      formulas.add(parent.id)
      // A skipped menu on this formula arm requires missing a second choice.
      // The other bypass of the menu selects the opposite result.
      const edges = nodes.get(parent.id)!.edges.filter(e => e.to === node.id)
      const items = data.causes[source].expr.items
      const pick = nodes.get(items[0].ref.nodeId)?.pick
      const matches = pick && edges.some(({ gates }) =>
        gates?.some(g => g.kind === 'history' && g.key === source && g.accepts.includes(null)) &&
        gates.some(g => g.kind === 'history' && g.key === pick[0] && g.accepts.includes(null) && !g.accepts.includes(pick[1])))
      check(parent.conditionFormula && items.length === 1 && matches, node.id + ': skip cause inconsistent with formula')
    }
  }
  for (const id of Object.keys(data.formulaSources)) check(formulas.has(id), 'unused formula source ' + id)

  for (const [source, cause] of Object.entries(data.causes)) {
    check(used.has(source), 'unused skip cause ' + source)
    const entrances = new Set<string>()
    for (const { ref, kind, parentId } of cause.expr.items) {
      const node = nodes.get(ref.nodeId)
      const parent = nodes.get(parentId)
      check(node && parent && planner.sections[node.section] === ref.sectionId && parent.section === node.section &&
        parent.edges.some(e => e.to === node.id) && parent.edges.some(e => e.to !== node.id) &&
        (kind === 'picked' ? node.pick?.[0] === parentId : conditions.has(parentId) && !node.pick) &&
        !entrances.has(node.id), source + ': invalid skip entrance ' + ref.nodeId)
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
      check(node && node.section === nodes.get(source)!.section && exits.delete(parentId + '→' + nodeId),
        source + ': invalid bypass ' + nodeId)
      const fallback = node?.gates?.find(g => g.kind === 'history' && g.accepts.includes(null))
      check(skipped === (fallback?.kind === 'history' ? fallback.key : undefined) &&
        (!skipped || data.causes[skipped]), source + ': invalid fallback ' + nodeId)
    }
    for (const exit of exits) check(false, source + ': missing bypass ' + exit)
    for (const { ref, parentId } of cause.expr.items) {
      if (!nodes.get(ref.nodeId)?.gates?.some(g => g.kind === 'history' && g.accepts.includes(null))) continue
      for (const edge of nodes.get(parentId)!.edges) if (!ancestors.has(edge.to)) {
        check(cause.bypasses?.some(b => b.nodeId === edge.to), source + ': missing explicit bypass ' + edge.to)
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
    if (!Object.values(data.formulaSources).includes(source)) {
      for (const id of visited) if (id !== source)
        check(nodes.get(id)!.edges.every(e => visited.has(e.to)), source + ': bypass from ' + id)
    }
  }
  // Observe the actual exit or entrance, including automatic branches.
  // Testing just its choice gate would also accept paths that never visit it.
  const observed = new Set(Object.values(data.causes).flatMap(cause => [
    ...cause.expr.items.map(item => item.ref.nodeId),
    ...(cause.bypasses ?? []).map(item => item.nodeId),
  ]))
  const { equals, reachable, and } = historySets({
    ...planner, nodes: planner.nodes.map(n => observed.has(n.id) ? { ...n, seen: true } : n),
  })
  const paths: Record<string, SkipPaths> = {}
  for (const [id, source] of branches) {
    const absent = equals(source, null)
    check(reachable(id, absent), id + ': unreachable skipped menu ' + source)
    const excluded = !data.causes[source].bypasses
    const witnesses = new Map<number, boolean>()
    const compatible = ({ nodeId, skipped }: SkipPath) => {
      const condition = and(absent, equals(nodeId, excluded ? null : nodeId))
      const query = skipped ? and(condition, equals(skipped, null)) : condition
      if (!witnesses.has(query)) witnesses.set(query, reachable(id, query))
      return witnesses.get(query)!
    }
    const rows = rendered?.[id] ?? skipPaths(source, data, compatible)
    check(rows.source === source && rows.excluded === excluded && rows.items.length, id + ': missing skip paths')
    for (const row of rows.items) check(compatible(row), id + ': incompatible skip path ' + row.nodeId)
    paths[id] = rows
  }
  return { branches: branches.size, sources: used.size, formulas: formulas.size, paths }
}
