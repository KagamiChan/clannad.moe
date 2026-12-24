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

const SKIP_SUMMARY = {
  only: {
    path: m.ui_skip_only_path,
    paths: m.ui_skip_only_paths,
    bypasses: m.ui_skip_only_bypasses,
  },
  also: {
    path: m.ui_skip_also_path,
    paths: m.ui_skip_also_paths,
    bypasses: m.ui_skip_also_bypasses,
  },
  formula: {
    path: m.ui_skip_formula_path,
    paths: m.ui_skip_formula_paths,
    bypasses: m.ui_skip_formula_bypasses,
  },
} as const

export function skipExplanation(node: GraphNode, index: ReadonlyMap<string, NodeIndexEntry>, lang: Lang) {
  const path = paths[node.id]
  if (!path) return
  const locale = { locale: lang }
  const source = { nodeId: path.source, sectionId: index.get(path.source)!.sectionId }
  const seen = new Set<string>()
  const rules: NonNullable<NonNullable<GraphNode['comment']>['rules']> = []
  function link(nodeId: string): CommentSelectSegment {
    const { sectionId, text } = index.get(nodeId)!
    return { kind: 'ref', text, ref: { kind: 'node', sectionId, nodeId } }
  }
  for (const { parentId, nodeId, skipped } of path.items) {
    const parent = index.get(parentId)!
    const segments: CommentSelectSegment[] = [link(parentId), { kind: 'text', text: ' → ' }, link(nodeId)]
    if (skipped) segments.push({ kind: 'text', text: localeParens(lang, m.ui_includes_skipped({}, locale)) })
    const date =
      parent.sectionId === source.sectionId ? undefined : ruleDate(jumpTargetTitle(parent.sectionId, lang), segments)
    const key = [parentId, nodeId, skipped].join(':')
    if (seen.has(key)) continue
    seen.add(key)
    rules.push({ kind: path.excluded ? 'exclude' : 'case', date, segments })
  }
  const mode = node.skippedOnly ? 'only' : node.choiceRef ? 'also' : 'formula'
  const rule = !path.excluded ? 'bypasses' : rules.length === 1 ? 'path' : 'paths'
  return {
    source,
    heading: m.ui_skip_heading({}, locale),
    summary: SKIP_SUMMARY[mode][rule]({}, locale),
    rules,
  }
}
