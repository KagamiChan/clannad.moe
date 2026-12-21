import type { NeutralNode, GraphNode } from './types.ts'

export function nodeLabels(node: Pick<NeutralNode, 'endingMeta'>, values: Record<string, string>) {
  const labels: Pick<GraphNode, 'endingMeta'> = {}
  const meta = node.endingMeta
  if (meta) {
    const safeTag = values[meta.safeTagId]
    labels.endingMeta = { safeTag, guideNote: values[meta.guideNoteId] }
  }
  return labels
}
