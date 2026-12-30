import { classifyDetailNode } from '@clannad/core/node-schema'
import { hasRemainingCommentBody } from '@clannad/core/option-events'
import type { GraphNode, Section } from '@clannad/core/types'
import { visibleScriptNote, type SteamMenus } from './localize-guide.ts'

function hasNonCautionCommentBody(
  node: GraphNode,
  pathGroups: NonNullable<GraphNode['comment']>['optionGroups'],
  includeMarks = false,
): boolean {
  const comment = node.comment
  if (!comment) return false
  return hasRemainingCommentBody({ ...node, comment: { ...comment, caution: '' } }, pathGroups, includeMarks)
}

export function ownedNoteFacts(
  section: Section,
  node: GraphNode,
  paths: NonNullable<GraphNode['comment']>['optionGroups'],
  steamMenus?: SteamMenus | null,
  semanticKind = classifyDetailNode(node, section, new Set(section.liveMenuIds)).semanticKind,
) {
  const comment = node.comment
  const supplement =
    semanticKind === 'condition' && comment
      ? { ...node, derivedRules: undefined, comment: { ...comment, selectSegments: [] } }
      : node
  const hasCommentNoteBody = hasNonCautionCommentBody(supplement, paths, false)
  return {
    supplement,
    hasCommentNoteBody,
    ...visibleScriptNote(section, node, steamMenus?.nodes[node.id], semanticKind),
  }
}

export function hasOwnedDetailNote(node: GraphNode, note: ReturnType<typeof ownedNoteFacts>) {
  return Boolean(
    node.asideNotes?.length ||
    node.endingMeta?.guideNote ||
    node.comment?.caution ||
    note.hasCommentNoteBody ||
    note.scriptNote ||
    note.scriptNoteSegments?.length,
  )
}
