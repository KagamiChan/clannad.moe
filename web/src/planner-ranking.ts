import type { PlannerEdge, PlannerNode } from './planner-types.ts'

export type Ranking = 'normal' | 'reverse'

export function rankChoices(nodes: Map<string, PlannerNode>, order: Map<string, number>,
  after: boolean, ranking: Ranking) {
  // Prefer answers equivalent to skipping a menu in later automatic checks.
  const neutral = new Set<string>()
  for (const id of order.keys()) for (const edge of nodes.get(id)!.edges) {
    if (!edge.basis || edge.basis === 'counter' || !order.has(edge.to)) continue
    for (const gate of edge.gates ?? []) {
      if (gate.kind === 'history' && !gate.school && gate.accepts.includes(null)) {
        for (const answer of gate.accepts) if (answer) neutral.add(answer)
      }
    }
  }
  const preferred = new Map<string, PlannerEdge[]>()
  for (const id of order.keys()) {
    const node = nodes.get(id)!
    if (!node.menu) continue
    if (after) {
      // Prefer a continuation that does not immediately branch on the orb count.
      const sensitive = (edge: PlannerEdge) => nodes.get(edge.to)!.edges.some(next =>
        nodes.get(next.to)?.edges.some(arm => arm.gates?.some(g =>
          g.kind === 'progress' && g.requirement.kind === 'orbs')))
      if (node.edges.some(sensitive)) preferred.set(id, [...node.edges].sort((a, b) =>
        Number(sensitive(a)) - Number(sensitive(b))))
      continue
    }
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
    if (!menu || !order.has(menu)) continue
    const edges = nodes.get(menu)!.edges
    preferred.set(menu, [...edges].sort((a, b) => Number(b.to === choice) - Number(a.to === choice)))
  }
  if (ranking === 'reverse') for (const id of order.keys()) {
    const node = nodes.get(id)!
    if (node.menu) preferred.set(id, [...(preferred.get(id) ?? node.edges)].reverse())
  }
  return preferred
}
