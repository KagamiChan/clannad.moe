import { hasRemainingCommentBody, type OptionAttribution } from './option-events.ts'
import type { GraphNode, RouteEffect, Section } from './types.ts'

type Jump = GraphNode['jumps'][number]
type Badge = { label: string } & (
  | { kind: RouteEffect; skipped?: boolean }
  | { kind: 'event'; mark: string; fullLabel: string }
  | { kind: 'count' }
)
type Action = { label: string } & (
  | { kind: 'note' | 'save' }
  | { kind: 'source'; ref: NonNullable<GraphNode['conditionRef']> }
  | { kind: 'jump'; jump: Jump }
)

export type CardSlots = { title: string; hasIcon: true; badges: Badge[]; actions: Action[] }

export function cardSlots(section: Section, node: GraphNode, attribution: OptionAttribution, labels: {
  title: string
  save: boolean
  ui: (key: 'ui_includes_skipped' | 'ui_enter' | 'ui_exit' | 'ui_untrigger' | 'ui_save_pill' | 'ui_note_short' | 'ui_reduced_return') => string
  badge: (key: string, text: string) => string
  event: (mark: string) => string
  count: (count: number) => string
  source?: (ref: NonNullable<GraphNode['conditionRef']>) => string
  jump: (jump: Jump) => string
}): CardSlots {
  const badges: Badge[] = []
  if (node.skipBadge) badges.push({
    kind: 'untrigger', skipped: node.skipBadge === 'ui_includes_skipped', label: labels.ui(node.skipBadge),
  })
  for (const { effect, key, label } of node.routeBadges) {
    badges.push({ kind: effect, label: labels.badge(key, label || labels.ui(`ui_${effect}`)) })
  }
  const events = attribution.eventMarksByNode.get(node.id) ?? []
  for (const mark of events.slice(0, 2)) {
    const fullLabel = labels.event(mark)
    badges.push({ kind: 'event', mark, fullLabel, label: fullLabel.split(' / ')[0] })
  }
  if (events.length > 2) badges.push({ kind: 'count', label: labels.count(events.length - 2) })

  const actions: Action[] = []
  if (labels.save) actions.push({ kind: 'save', label: labels.ui('ui_save_pill') })
  if (hasRemainingCommentBody(node, attribution.pathGroupsByParent.get(node.id) ?? [])) {
    actions.push({ kind: 'note', label: labels.ui('ui_note_short') })
  }
  if (node.conditionRef && labels.source) {
    actions.push({ kind: 'source', ref: node.conditionRef, label: labels.source(node.conditionRef) })
  }
  if (node.dateRole !== 'exit') {
    for (const jump of node.jumps) actions.push({ kind: 'jump', jump, label: labels.jump(jump) })
    if (node.returnsToReducedMenu) actions.push({
      kind: 'jump', label: labels.ui('ui_reduced_return'),
      jump: {
        kind: 'menuReturn', internal: true,
        target: { sectionId: section.sectionId, nodeId: section.edges.find(edge => edge.to === node.id)!.from },
      },
    })
  }
  return { title: labels.title, hasIcon: true, badges, actions }
}
