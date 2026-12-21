import type { PlannerEdge, PlannerNode } from './planner-types.ts'

export type Ranking = 'normal' | 'reverse'

export function rankChoices(
  nodes: Map<string, PlannerNode>,
  order: Map<string, number>,
  after: boolean,
  ranking: Ranking,
  choices: string[] = [],
) {
  // Prefer answers equivalent to skipping a menu in later automatic checks.
  const neutral = new Set<string>()
  for (const id of order.keys())
    for (const edge of nodes.get(id)!.edges) {
      if (!edge.basis || edge.basis === 'counter' || !order.has(edge.to)) continue
      for (const gate of edge.gates ?? []) {
        if (gate.kind === 'history' && !gate.school && gate.accepts.includes(null)) {
          for (const answer of gate.accepts) if (answer) neutral.add(answer)
        }
      }
    }
  const answers = new Map<string, string>()
  for (const choice of choices) {
    const pick = nodes.get(choice)?.pick
    if (pick) answers.set(...pick)
  }
  const preferred = new Map<string, PlannerEdge[]>()
  for (const id of order.keys()) {
    const node = nodes.get(id)!
    if (!node.menu) continue
    // A reduced menu needs another player action before the paths converge.
    const exits = node.edges.filter((edge) => !nodes.get(edge.to)?.returnsToReducedMenu)
    if (exits.length && exits.length < node.edges.length) {
      preferred.set(id, [...exits, ...node.edges.filter((edge) => nodes.get(edge.to)?.returnsToReducedMenu)])
      continue
    }
    const selected = (edge: PlannerEdge) => {
      const pick = nodes.get(edge.to)?.pick
      return !!pick && answers.get(pick[0]) === pick[1]
    }
    if (answers.size && node.edges.some(selected)) {
      preferred.set(
        id,
        [...node.edges].sort((a, b) => Number(selected(b)) - Number(selected(a))),
      )
      continue
    }
    if (after) {
      // Prefer a continuation that does not immediately branch on the orb count.
      const sensitive = (edge: PlannerEdge) =>
        nodes
          .get(edge.to)!
          .edges.some((next) =>
            nodes
              .get(next.to)
              ?.edges.some((arm) => arm.gates?.some((g) => g.kind === 'progress' && g.requirement.kind === 'orbs')),
          )
      if (node.edges.some(sensitive))
        preferred.set(
          id,
          [...node.edges].sort((a, b) => Number(sensitive(a)) - Number(sensitive(b))),
        )
      continue
    }
    if (node.edges.some((e) => neutral.has(e.to))) {
      preferred.set(
        id,
        [...node.edges].sort((a, b) => Number(neutral.has(b.to)) - Number(neutral.has(a.to))),
      )
    } else if (
      node.edges.every((edge) => {
        const option = nodes.get(edge.to)!
        return !option.routeEffects && option.edges.length === 1 && nodes.get(option.edges[0].to)?.menu
      })
    ) {
      // Among nested menus, prefer a direct jump to the later decision.
      const rank = (edge: PlannerEdge) => order.get(nodes.get(edge.to)!.edges[0].to) ?? Infinity
      preferred.set(
        id,
        [...node.edges].sort((a, b) => rank(a) - rank(b)),
      )
    }
  }
  if (ranking === 'reverse')
    for (const id of order.keys()) {
      const node = nodes.get(id)!
      if (node.menu) preferred.set(id, [...(preferred.get(id) ?? node.edges)].reverse())
    }
  return preferred
}
