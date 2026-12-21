import type { NeutralNode, GraphNode } from './types.ts'

export function nodeLabels(node: Pick<NeutralNode, 'endingMeta' | 'spoiler'>, values: Record<string, string>) {
  const labels: Pick<GraphNode, 'spoiler' | 'endingMeta'> = {}
  if (node.spoiler) labels.spoiler = true
  const meta = node.endingMeta
  if (meta) {
    const safeTag = values[meta.safeTagId]
    labels.endingMeta =
      'guideNoteId' in meta
        ? { safeTag, guideNote: values[meta.guideNoteId] }
        : { safeTag, spoilerNote: values[meta.spoilerNoteId] }
  }
  return labels
}
