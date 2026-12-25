import { historyDiagram } from '../planner/history-diagram.ts'
import { flagBit, type State } from '@clannad/core/planner-transition'
import type { Gate } from '@clannad/core/planner-types'
import { data } from './planner-snapshot.ts'

// A cache hit costs one step. Replay its entire subtree without memoization,
// charging that same one step so 500/12000-step probes have identical clocks.
// The replay result replaces the lookup result, including an unexpected win.
// For large School Life and After Story subtrees use the independent least
// fixed point to rule out dead prefixes before descending through exponentially
// many paths.
export function unreachableFactory() {
  const graph = {
    ...data,
    nodes: data.nodes.map((node) => ({
      ...node,
      edges: node.edges.map((edge) => ({ ...edge, unresolved: false })),
    })),
  }
  const schoolKeys = new Set<string>()
  const collectSchool = (gates?: Gate[]) => {
    for (const gate of gates ?? []) if (gate.kind === 'history' && gate.school) schoolKeys.add(gate.key)
  }
  for (const node of data.nodes) {
    collectSchool(node.gates)
    for (const edge of node.edges) collectSchool(edge.gates)
  }
  for (const target of data.targets) for (const route of target.routes ?? []) collectSchool(route)
  const whole = historyDiagram(graph)
  type CacheEntry = {
    wins: Map<string, number>
    contains: typeof whole.contains
    activeSchoolKeys: ReadonlySet<string>
  }
  const MAX_CACHE_ENTRIES = 64
  const cache = new Map<string, CacheEntry>()
  let lastTarget: string | undefined
  let lastSkip: string | undefined
  let lastRoutes: Gate[][] | undefined
  let lastForbidden: ReadonlySet<string> | undefined
  let current: CacheEntry | undefined
  return (
    target: string,
    skip: string | undefined,
    id: string,
    state: State,
    events: Set<string>,
    routes: Gate[][] | undefined,
    forbidden: ReadonlySet<string> | undefined,
    after: boolean,
  ) => {
    if (
      !current ||
      target !== lastTarget ||
      skip !== lastSkip ||
      routes !== lastRoutes ||
      forbidden !== lastForbidden
    ) {
      const key = JSON.stringify([target, skip, routes, forbidden && [...forbidden]])
      let entry = cache.get(key)
      if (!entry) {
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
        const wins = backward(forbidden ? 'join' : target, routes?.map(guards).reduce(or, 0) ?? 1, skip, true)
        let activeSchoolKeys: ReadonlySet<string> = schoolKeys
        if (routes?.some((route) => route.some((gate) => gate.kind === 'history' && gate.school))) {
          const extended = new Set(schoolKeys)
          for (const route of routes)
            for (const gate of route) if (gate.kind === 'history' && gate.school) extended.add(gate.key)
          activeSchoolKeys = extended
        }
        entry = { wins, contains: diagram.contains, activeSchoolKeys }
        if (cache.size >= MAX_CACHE_ENTRIES) {
          const oldest = cache.keys().next().value
          if (oldest !== undefined) cache.delete(oldest)
        }
        cache.set(key, entry)
      } else {
        cache.delete(key)
        cache.set(key, entry)
      }
      current = entry
      lastTarget = target
      lastSkip = skip
      lastRoutes = routes
      lastForbidden = forbidden
    }
    const bdd = current.wins.get(id) ?? 0
    if (bdd === 0) return true
    if (bdd === 1) return false
    const { contains, activeSchoolKeys } = current
    return !contains(bdd, (name) =>
      name === 'orbs'
        ? String(state.orbs)
        : name.startsWith('clear:')
          ? state.clears & flagBit(Number(name.slice(6)))
            ? 'yes'
            : null
          : after && activeSchoolKeys.has(name)
            ? state.school[name]
            : events.has(name)
              ? 'yes'
              : (state.current[name] ?? null),
    )
  }
}
