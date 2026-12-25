import { formatEndingSpec, type EndingNodeIndex } from './ending-spec.ts'
import type { LangKey } from './language.ts'
import type { CommentSelectRef, CommentSelectSegment, GraphNode, NeutralNode } from './types.ts'

export type SelectRefText = (ref: CommentSelectRef) => string

export function parseSelectTemplate(
  template: string,
  refs: readonly CommentSelectRef[],
  refText: SelectRefText,
): CommentSelectSegment[] {
  const segments: CommentSelectSegment[] = []
  let last = 0
  for (const match of template.matchAll(/\{(\d+)\}/g)) {
    const at = match.index ?? 0
    if (at > last) segments.push({ kind: 'text', text: template.slice(last, at) })
    const ref = refs[Number(match[1])]
    if (ref)
      segments.push({
        kind: 'ref',
        text: refText(ref),
        ref:
          ref.kind === 'node'
            ? { kind: 'node', sectionId: ref.sectionId, nodeId: ref.nodeId }
            : { kind: 'route', routeId: ref.routeId },
      })
    last = at + match[0].length
  }
  if (last < template.length) segments.push({ kind: 'text', text: template.slice(last) })
  return segments
}

/** Plain search text of an assembled template body. */
export function selectSegmentText(segments: readonly CommentSelectSegment[]): string {
  return segments.map((segment) => segment.text).join('')
}

export function routeTextResolver(core: Readonly<Record<string, string>>): (routeId: string) => string {
  const pattern = core.ui_route_name ?? '{route}'
  return (routeId) => {
    const key = 'route.' + routeId
    const title = core[key + '.title']
    return title ? pattern.replace('{route}', title) : (core[key + '.name'] ?? core[key + '.label'] ?? routeId)
  }
}

export type EndingFormatContext = {
  lang: LangKey
  nodeIndex: EndingNodeIndex
  core: Readonly<Record<string, string>>
}

export function nodeLabels(
  node: Pick<NeutralNode, 'endingMeta'>,
  values: Record<string, string>,
  endingContext?: EndingFormatContext,
) {
  const labels: Pick<GraphNode, 'endingMeta'> = {}
  const meta = node.endingMeta
  if (meta) {
    const safeTag = values[meta.safeTagId]
    if (endingContext) {
      const formatted = formatEndingSpec(
        meta.endingSpec,
        endingContext.lang,
        endingContext.nodeIndex,
        endingContext.core,
      )
      labels.endingMeta = {
        safeTag,
        guideNote: formatted.text,
        ...(formatted.segments.some((s) => s.kind === 'ref') && { guideNoteSegments: formatted.segments }),
      }
    } else {
      labels.endingMeta = { safeTag, guideNote: '' }
    }
  }
  return labels
}
