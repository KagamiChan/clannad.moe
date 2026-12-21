import { readFileSync } from 'node:fs'
import { stripTypeScriptTypes } from 'node:module'
import { historyDiagram } from '../planner/history-diagram.ts'
import { flagBit, type State } from '@clannad/core/planner-transition'
import assert from 'node:assert/strict'
import type { createPathPlanner } from '@clannad/core/path-planner'
import type { Gate } from '@clannad/core/planner-types'
import { data } from './planner-snapshot.ts'

const sourceURL = new URL(import.meta.resolve('@clannad/core/path-planner'))
const solverSource = readFileSync(sourceURL, 'utf8')
export async function variant(...edits: [string | RegExp, string][]): Promise<typeof createPathPlanner> {
  let source = solverSource
  for (const [from, to] of edits) {
    assert.equal(source.split(from).length, 2, String(from))
    source = source.replace(from, to)
  }
  const js = stripTypeScriptTypes(source).replace(
    /from '(\.\/[^']+)'/g,
    (_, file) => "from '" + new URL(file, sourceURL).href + "'",
  )
  const code = js + '\nexport let unreachable; export function configure(fn) { unreachable = fn }'
  const module = await import('data:text/javascript;base64,' + Buffer.from(code).toString('base64'))
  if (js.includes('unreachable(')) module.configure(unreachableFactory())
  return module.createPathPlanner
}

export const withoutPruning: [string, string] = ['if (forbidden?.has(id)) return', 'return new Map()']

// A cache hit costs one step. Replay its entire subtree without memoization,
// charging that same one step so 500/12000-step probes have identical clocks.
// The replay result replaces the lookup result, including an unexpected win.
// For large School Life subtrees use the independent least fixed point to
// rule out dead prefixes before descending through exponentially many paths.
function unreachableFactory() {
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
    forbidden: Set<string> | undefined,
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
