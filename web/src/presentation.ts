import { classifyDetailNode, visualKind, type CardKind } from './node-schema.ts'
import { buildOptionAttribution } from './option-events.ts'
import { computeLayout } from './layout.ts'
import type { Section } from './types'

export function displayKinds(data: Section) {
  const live = new Set(data.liveMenuIds)
  const result = new Map<string, CardKind>()
  for (const node of data.nodes) {
    const model = classifyDetailNode(node, data, live)
    result.set(node.id, visualKind(model, node))
  }
  return result
}

// Preserve Steam option order while reading in chart order.
export function presentChapter(section: Section) {
  const { nodes: positions } = computeLayout(section)
  const reading = section.nodes.filter(n => positions[n.id]).sort((a, b) => {
    const x = positions[a.id], y = positions[b.id]
    return x.y - y.y || x.x - y.x
  })
  return { section, attribution: buildOptionAttribution(section), reading }
}
