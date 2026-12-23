import { localeSeparator, type Lang, type LangKey } from '@clannad/core/language'
import type { CommentSelectSegment } from '@clannad/core/types'
export { parseSelectTemplate, selectSegmentText } from '@clannad/core/node-labels'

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
