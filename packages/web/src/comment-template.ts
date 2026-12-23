import { localeSeparator, type Lang, type LangKey } from '@clannad/core/language'
import type { CommentSelectRef, CommentSelectSegment } from '@clannad/core/types'

type CommentSelectRefText = (ref: CommentSelectRef) => string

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
    if (ref)
      segments.push({
        kind: 'ref',
        color: ref.color,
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

/** Plain search text of an assembled comment select body. */
export function selectSegmentText(segments: readonly CommentSelectSegment[]): string {
  return segments.map((segment) => segment.text).join('')
}

// Calendar prefixes in the guide use month/day, an ordinal day or a CJK date.
export function ruleDate(date: string | undefined, segments: CommentSelectSegment[]) {
  const first = segments[0]
  if (!date || first?.kind !== 'ref') return date
  return /^(?:\d+(?:日|月|st|nd|rd|th|\/\d+)|(?:April|May) \d+)/.test(first.text) ? undefined : date
}

function alreadyDated(text: string, title: string, sectionId: string) {
  if (text.includes(title)) return true
  const day = sectionId.match(/^public\/apr-(\d+)$/)?.[1]
  if (!day) return false
  return new RegExp(
    String.raw`(?<![\d/月])(?:${day}日|4/\s*${day}\b|Apr(?:il|\.)?\s+${day}\b|${day}(?:st|nd|rd|th)\b)`,
    'i',
  ).test(text)
}

/** Distinguish identical reading links unless the prose already names their section. */
export function qualifyCommentLinks(
  segments: CommentSelectSegment[],
  sectionTitle: (id: string) => string,
  lang: Lang | LangKey = 'en',
): CommentSelectSegment[] {
  const sep = localeSeparator(lang)
  const sections = new Map<string, Set<string>>()
  for (const segment of segments) {
    if (segment.kind !== 'ref' || segment.ref.kind !== 'node') continue
    const ids = sections.get(segment.text) ?? new Set<string>()
    sections.set(segment.text, ids.add(segment.ref.sectionId))
  }
  return segments.map((segment, i) => {
    if (segment.kind !== 'ref' || segment.ref.kind !== 'node' || sections.get(segment.text)!.size < 2) return segment
    const { sectionId } = segment.ref
    const title = sectionTitle(sectionId)
    const adjacent = [segments[i - 1], segments[i + 1]]
    if (adjacent.some((part) => part?.kind === 'text' && alreadyDated(part.text, title, sectionId))) return segment
    return { ...segment, text: title + sep + segment.text }
  })
}
