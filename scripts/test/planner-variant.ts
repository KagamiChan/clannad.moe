import { historyDiagram } from '../planner/history-diagram.ts'
import { flagBit, type State } from '@clannad/core/planner-transition'
import type { Gate } from '@clannad/core/planner-types'
import { data } from './planner-snapshot.ts'

// A cache hit costs one step. Replay its entire subtree without memoization,
// charging that same one step so 500/12000-step probes have identical clocks.
// The replay result replaces the lookup result, including an unexpected win.
// For large School Life subtrees use the independent least fixed point to
// rule out dead prefixes before descending through exponentially many paths.
export function unreachableFactory() {
  const graph = {
    ...data,
    nodes: data.nodes.map((node) => ({
      ...node,
      edges: node.edges.map((edge) => ({ ...edge, unresolved: false })),
    })),
  }
  const whole = historyDiagram(graph)
  let last: string | undefined
  let wins: Map<string, number>
  let contains = whole.contains
  return (
    target: string,
    skip: string | undefined,
    id: string,
    state: State,
    events: Set<string>,
    routes: Gate[][] | undefined,
    forbidden: ReadonlySet<string> | undefined,
  ) => {
    const key = JSON.stringify([target, skip, routes, forbidden && [...forbidden]])
    if (last !== key) {
      // A resume joins before entry, so the terminal does not run the
      // resume card's guards or writes. Preserve the original domains.
      const diagram = forbidden
        ? historyDiagram({
            ...data,
            nodes: [
              ...data.nodes.map((node) => ({
                ...node,
                edges: node.edges
                  .filter((edge) => !forbidden.has(edge.to))
                  .map((edge) => (edge.to === target ? { ...edge, to: 'join' } : edge)),
              })),
              { id: 'join', section: 0, edges: [] },
            ],
          })
        : whole
      const { guards, or, backward } = diagram
      contains = diagram.contains
      wins = backward(forbidden ? 'join' : target, routes?.map(guards).reduce(or, 0) ?? 1, skip, true)
      last = key
    }
    return !contains(wins.get(id) ?? 0, (name) =>
      name === 'orbs'
        ? String(state.orbs)
        : name.startsWith('clear:')
          ? state.clears & flagBit(Number(name.slice(6)))
            ? 'yes'
            : null
          : events.has(name)
            ? 'yes'
            : (state.current[name] ?? null),
    )
  }
}
