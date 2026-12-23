import type { NodeIndexEntry } from '@clannad/core/types'
import type { PlannerTarget } from '@clannad/core/planner-types'

export type CompactNodeIndexEntry = string | [text: string, safeTag: string, guideNote: string]

export type CompactNodeIndex = {
  sections: string[]
  groups: Record<string, CompactNodeIndexEntry>[]
}

export function compactNodeIndex(index: Record<string, NodeIndexEntry>): CompactNodeIndex {
  const sections: string[] = []
  const groups: Record<string, CompactNodeIndexEntry>[] = []
  const sectionIds = new Map<string, number>()
  for (const [id, entry] of Object.entries(index)) {
    let sectionIdx = sectionIds.get(entry.sectionId)
    if (sectionIdx === undefined) {
      sectionIdx = sections.length
      sections.push(entry.sectionId)
      groups.push({})
      sectionIds.set(entry.sectionId, sectionIdx)
    }
    groups[sectionIdx][id] = entry.endingMeta
      ? [entry.text, entry.endingMeta.safeTag, entry.endingMeta.guideNote]
      : entry.text
  }
  return { sections, groups }
}

export function hydrateNodeIndex(compact: CompactNodeIndex): Map<string, NodeIndexEntry> {
  const map = new Map<string, NodeIndexEntry>()
  const { sections, groups } = compact
  for (let i = 0; i < sections.length; i++) {
    const sectionId = sections[i]
    for (const [id, row] of Object.entries(groups[i])) {
      if (typeof row === 'string') {
        map.set(id, { sectionId, text: row })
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
