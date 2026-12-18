import { classifyDetailNode, visualKind, type CardKind } from './node-schema.ts'
import { buildOptionAttribution } from './option-events.ts'
import { computeLayout, contractHiddenNodes, isDrawnEdge } from './layout.ts'
import type { GraphNode, Section } from './types'

export function displayKinds(data: Section) {
  const live = new Set(data.liveMenuIds)
  const result = new Map<string, CardKind>()
  for (const node of data.nodes) {
    const model = classifyDetailNode(node, data, live)
    result.set(node.id, visualKind(model, node))
  }
  return result
}

// Read each fork with its immediate answers, then follow their paths in
// chart order. A shared destination waits for the last incoming path.
export function presentChapter(section: Section) {
  const { nodes: positions } = computeLayout(section)
  const { nodes, edges } = contractHiddenNodes(section)
  const children = new Map(nodes.map(node => [node.id, [] as GraphNode[]]))
  const remaining = new Map(nodes.map(node => [node.id, 0]))
  const byId = new Map(nodes.map(node => [node.id, node]))
  for (const { from, to } of edges.filter(isDrawnEdge)) {
    children.get(from)!.push(byId.get(to)!)
    remaining.set(to, remaining.get(to)! + 1)
  }
  const reading: GraphNode[] = []
  function compare(a: GraphNode, b: GraphNode) {
    const x = positions[a.id], y = positions[b.id]
    return x.y - y.y || x.x - y.x
  }
  function visit(node: GraphNode) {
    const ready = children.get(node.id)!.filter(child => {
      const count = remaining.get(child.id)! - 1
      remaining.set(child.id, count)
      return count === 0
    }).sort(compare)
    reading.push(...ready)
    ready.forEach(visit)
  }
  for (const root of nodes.filter(node => !remaining.get(node.id)).sort(compare)) {
    reading.push(root)
    visit(root)
  }
  if (reading.length !== nodes.length) throw new Error('Cycle in chapter ' + section.sectionId)
  return { section, attribution: buildOptionAttribution(section), reading }
}
