import type { CommentSelectRef, CommentSelectSegment } from './types'

export type CommentSelectRefText = (ref: CommentSelectRef) => string

export function parseSelectTemplate(
  template: string,
  refs: readonly CommentSelectRef[],
  refText: CommentSelectRefText,
): CommentSelectSegment[] {
  const segments: CommentSelectSegment[] = []
  let last = 0
  for (const match of template.matchAll(/\{(\d+)\}/g)) {
    const at = match.index ?? 0
    if (at > last) segments.push({ kind: 'text', text: template.slice(last, at) })
    const ref = refs[Number(match[1])]
    if (ref) segments.push({
      kind: 'ref',
      color: ref.color,
      text: refText(ref),
      ref: ref.kind === 'node'
        ? { kind: 'node', sectionId: ref.sectionId, nodeId: ref.nodeId }
        : { kind: 'route', routeId: ref.routeId },
    })
    last = at + match[0].length
  }
  if (last < template.length) segments.push({ kind: 'text', text: template.slice(last) })
  return segments
}

/** Plain search text of an assembled comment select body. */
export function selectSegmentText(segments: readonly CommentSelectSegment[]): string {
  return segments.map((segment) => segment.text).join('')
}
