import data from './generated/skip-paths.json'
import type { SkipPaths } from '@clannad/core/skip-causes'
import { ruleDate } from './comment-template'
import { localeParens, m, type Lang } from './i18n'
import { jumpTargetTitle } from './manifest'
import type { CommentSelectSegment, GraphNode, NodeIndexEntry } from '@clannad/core/types'

const paths: Record<string, SkipPaths> = data

export function skipExplanationNodeIds(nodeId: string): string[] {
  const path = paths[nodeId]
  if (!path) return []
  const ids = [path.source]
  for (const { parentId, nodeId: itemNodeId } of path.items) ids.push(parentId, itemNodeId)
  return ids
}

export function skipExplanation(node: GraphNode, index: ReadonlyMap<string, NodeIndexEntry>, lang: Lang) {
  const path = paths[node.id]
  if (!path) return
  const locale = { locale: lang }
  const source = { nodeId: path.source, sectionId: index.get(path.source)!.sectionId }
  const lead = node.skippedOnly ? m.ui_skip_only : node.choiceRef ? m.ui_skip_also : m.ui_skip_formula
  const seen = new Set<string>()
  const rules: NonNullable<NonNullable<GraphNode['comment']>['rules']> = []
  function link(nodeId: string, color: 'blue' | 'red'): CommentSelectSegment {
    const { sectionId, text } = index.get(nodeId)!
    return { kind: 'ref', color, text, ref: { kind: 'node', sectionId, nodeId } }
  }
  for (const { parentId, nodeId, skipped } of path.items) {
    const parent = index.get(parentId)!
    const segments: CommentSelectSegment[] = [
      link(parentId, 'blue'),
      { kind: 'text', text: ' → ' },
      link(nodeId, 'red'),
    ]
    if (skipped) segments.push({ kind: 'text', text: localeParens(lang, m.ui_includes_skipped({}, locale)) })
    const date =
      parent.sectionId === source.sectionId ? undefined : ruleDate(jumpTargetTitle(parent.sectionId, lang), segments)
    const key = [parentId, nodeId, skipped].join(':')
    if (seen.has(key)) continue
    seen.add(key)
    rules.push({ kind: path.excluded ? 'exclude' : 'case', date, segments })
  }
  const description = !path.excluded ? m.ui_skip_bypasses : rules.length === 1 ? m.ui_skip_path : m.ui_skip_paths
  return {
    source,
    heading: m.ui_skip_heading({}, locale),
    lead: lead({}, locale),
    description: description({}, locale),
    rules,
  }
}
