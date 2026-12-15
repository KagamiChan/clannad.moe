import { classifyDetailNode, visualKind, type CardKind } from './node-schema.ts'
import { buildOptionAttribution, hasRemainingCommentBody } from './option-events.ts'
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

// Preserve the canonical array for Steam option order. Reading and numbering
// share the chart's visual order, independently of legacy comment numbers.
export function presentChapter(section: Section) {
  const { nodes: positions } = computeLayout(section)
  const reading = section.nodes.filter(n => positions[n.id]).sort((a, b) => {
    const x = positions[a.id], y = positions[b.id]
    return x.y - y.y || x.x - y.x
  })
  const attribution = buildOptionAttribution(section)
  const notes = reading.filter(n => hasRemainingCommentBody(n, attribution.pathGroupsByParent.get(n.id) ?? []))
  const numbers = new Map(notes.map((n, i) => [n.id, String(i + 1)]))
  const nodes = section.nodes.map(node => {
    const number = numbers.get(node.id) ?? ''
    return node.comment ? { ...node, comment: { ...node.comment, number } } : node
  })
  const byId = new Map(nodes.map(n => [n.id, n]))
  return { section: { ...section, nodes }, attribution, reading: reading.map(n => byId.get(n.id)!) }
}
