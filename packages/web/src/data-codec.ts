import { selectSegmentText } from '@clannad/core/node-labels'
import type { CommentSelectSegment, NodeIndexEntry } from '@clannad/core/types'
import type { PlannerTarget } from '@clannad/core/planner-types'

export type CompactSelectSegment =
  | string
  | [color: 0 | 1, text: string, sectionIdx: number, nodeId: string]
  | [color: 0 | 1, text: string, routeId: string]

export type CompactNodeIndexEntry = string | [text: string, safeTag: string, guideNote: string | CompactSelectSegment[]]

export type CompactNodeIndex = {
  sections: string[]
  groups: Record<string, CompactNodeIndexEntry>[]
}

export function compactNodeIndex(index: Record<string, NodeIndexEntry>): CompactNodeIndex {
  const sections: string[] = []
  const groups: Record<string, CompactNodeIndexEntry>[] = []
  const sectionIds = new Map<string, number>()
  const sectionIdxOf = (sectionId: string): number => {
    let idx = sectionIds.get(sectionId)
    if (idx === undefined) {
      idx = sections.length
      sections.push(sectionId)
      groups.push({})
      sectionIds.set(sectionId, idx)
    }
    return idx
  }
  const compactSegment = (segment: CommentSelectSegment): CompactSelectSegment => {
    if (segment.kind === 'text') return segment.text
    const color = segment.color === 'red' ? 0 : 1
    return segment.ref.kind === 'node'
      ? [color, segment.text, sectionIdxOf(segment.ref.sectionId), segment.ref.nodeId]
      : [color, segment.text, segment.ref.routeId]
  }
  for (const [id, entry] of Object.entries(index)) {
    const sectionIdx = sectionIdxOf(entry.sectionId)
    groups[sectionIdx][id] = entry.endingMeta
      ? [
          entry.text,
          entry.endingMeta.safeTag,
          entry.endingMeta.guideNoteSegments
            ? entry.endingMeta.guideNoteSegments.map(compactSegment)
            : entry.endingMeta.guideNote,
        ]
      : entry.text
  }
  return { sections, groups }
}

export function hydrateNodeIndex(compact: CompactNodeIndex): Map<string, NodeIndexEntry> {
  const map = new Map<string, NodeIndexEntry>()
  const { sections, groups } = compact
  const hydrateSegment = (segment: CompactSelectSegment): CommentSelectSegment => {
    if (typeof segment === 'string') return { kind: 'text', text: segment }
    const color = segment[0] === 0 ? 'red' : 'blue'
    return segment.length === 4
      ? {
          kind: 'ref',
          color,
          text: segment[1],
          ref: { kind: 'node', sectionId: sections[segment[2]], nodeId: segment[3] },
        }
      : { kind: 'ref', color, text: segment[1], ref: { kind: 'route', routeId: segment[2] } }
  }
  for (let i = 0; i < sections.length; i++) {
    const sectionId = sections[i]
    for (const [id, row] of Object.entries(groups[i])) {
      if (typeof row === 'string') {
        map.set(id, { sectionId, text: row })
      } else if (Array.isArray(row[2])) {
        const guideNoteSegments = row[2].map(hydrateSegment)
        map.set(id, {
          sectionId,
          text: row[0],
          endingMeta: { safeTag: row[1], guideNote: selectSegmentText(guideNoteSegments), guideNoteSegments },
        })
      } else {
        map.set(id, { sectionId, text: row[0], endingMeta: { safeTag: row[1], guideNote: row[2] } })
      }
    }
  }
  return map
}

export type ResumeIndex = {
  targets: Record<string, string>
  prefixes: Record<string, string>
  sections: Record<string, string>
  exceptions?: Record<string, string>
}

const NODE_ID_PREFIX = /^([a-z0-9_]+?)_\d+$/

export function buildResumeIndex(
  nodeIndex: Record<string, NodeIndexEntry>,
  plannerTargets: readonly PlannerTarget[],
  coreValues: Readonly<Record<string, string>>,
): ResumeIndex {
  const targets: Record<string, string> = {}
  for (const target of plannerTargets) {
    const entry = nodeIndex[target.id]
    if (entry) targets[target.id] = entry.text
  }

  const prefixes: Record<string, string> = {}
  const exceptions: Record<string, string> = {}
  const sections: Record<string, string> = {}
  let hasExceptions = false

  for (const [id, entry] of Object.entries(nodeIndex)) {
    const { sectionId } = entry
    if (!(sectionId in sections)) {
      sections[sectionId] = coreValues['section.' + sectionId + '.title'] ?? sectionId
    }
    const match = NODE_ID_PREFIX.exec(id)
    const prefix = match?.[1]
    if (!prefix) {
      exceptions[id] = sectionId
      hasExceptions = true
    } else if (!(prefix in prefixes)) {
      prefixes[prefix] = sectionId
    } else if (prefixes[prefix] !== sectionId) {
      exceptions[id] = sectionId
      hasExceptions = true
    }
  }

  return hasExceptions ? { targets, prefixes, sections, exceptions } : { targets, prefixes, sections }
}

export function resolveResumeSection(index: ResumeIndex, id: string): string | undefined {
  if (index.exceptions && id in index.exceptions) return index.exceptions[id]
  const match = NODE_ID_PREFIX.exec(id)
  return match ? index.prefixes[match[1]] : undefined
}
