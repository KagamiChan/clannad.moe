import { readFileSync } from 'node:fs'
import { stripTypeScriptTypes } from 'node:module'
import { historyDiagram } from '../planner/history-diagram.ts'
import { flagBit, type State } from '@clannad/core/planner-transition'
import assert from 'node:assert/strict'
import type { createPathPlanner } from '@clannad/core/path-planner'
import type { Gate } from '@clannad/core/planner-types'
import { data } from './planner-snapshot.ts'

const sourceURL = new URL(import.meta.resolve('@clannad/core/path-planner'))
const plannerModules = [
  './planner-index.ts',
  './planner-analysis.ts',
  './planner-join.ts',
  './planner-inspection.ts',
  './planner-solver.ts',
  './planner-queries.ts',
  './path-planner.ts',
] as const
const moduleSources = new Map(
  plannerModules.map((file) => [file, readFileSync(new URL(file, sourceURL), 'utf8')] as const),
)
let variantId = 0

export async function variant(...edits: [string | RegExp, string][]): Promise<typeof createPathPlanner> {
  const sources = new Map(moduleSources)
  const modified = new Set<string>()
  for (const [from, to] of edits) {
    const matches = plannerModules.filter((file) => sources.get(file)!.split(from).length > 1)
    assert.equal(matches.length, 1, String(from))
    const target = matches[0]
    const current = sources.get(target)!
    assert.equal(current.split(from).length, 2, String(from))
    sources.set(target, current.replace(from, to))
    modified.add(target)
  }
  const rebuilt = new Map<string, string>()
  const toConfigure: string[] = []
  const runId = ++variantId
  for (const file of plannerModules) {
    const source = sources.get(file)!
    const importsRebuilt = [...source.matchAll(/from '(\.\/[^']+)'/g)].some(([, dep]) => rebuilt.has(dep))
    if (!modified.has(file) && !importsRebuilt) continue
    let js = stripTypeScriptTypes(source).replace(
      /from '(\.\/[^']+)'/g,
      (_, dep) => "from '" + (rebuilt.get(dep) ?? new URL(dep, sourceURL).href) + "'",
    )
    const needsOracle = js.includes('unreachable(')
    if (needsOracle) {
      js += `\nexport let unreachable; export function configure(fn) { unreachable = fn }\n/* variant:${runId} */`
    }
    const url = 'data:text/javascript;base64,' + Buffer.from(js).toString('base64')
    rebuilt.set(file, url)
    if (needsOracle) toConfigure.push(url)
  }
  for (const url of toConfigure) {
    const mod = await import(url)
    mod.configure(unreachableFactory())
  }
  const entry = await import(rebuilt.get('./path-planner.ts') ?? sourceURL.href)
  return entry.createPathPlanner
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
