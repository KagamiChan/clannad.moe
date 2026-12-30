import { localeSeparator, type Lang, type LangKey } from '@clannad/core/language'
import { hasOwnedDetailNote, ownedNoteFacts } from './owned-note.ts'
import type { SteamMenus } from './localize-guide.ts'
import type { OptionAttribution } from '@clannad/core/option-events'
import type { GraphNode, RouteEffect, Section } from '@clannad/core/types'

type Jump = GraphNode['jumps'][number]
type Badge = { label: string } & (
  | { kind: RouteEffect; skipped?: boolean }
  | { kind: 'event'; mark: string; fullLabel: string }
  | { kind: 'count' }
  | { kind: 'safeTag' }
)
export type SaveBadge = 'save' | 'return'
type Action = { label: string } & (
  | { kind: 'note' | SaveBadge }
  | { kind: 'source'; ref: NonNullable<GraphNode['conditionRef']> }
  | { kind: 'jump'; target: Jump['target'] }
)

export type CardSlots = {
  endingKind?: GraphNode['endingKind']
  title: string
  hasIcon: true
  badges: Badge[]
  actions: Action[]
}

export function shortEventLabel(label: string) {
  return label.split(/\s*[/／]\s*/)[0]
}

export function reducedParent(section: Section, node: GraphNode) {
  if (node.returnsToReducedMenu)
    return { sectionId: section.sectionId, nodeId: section.edges.find((edge) => edge.to === node.id)!.from }
}

export function cardSlots(
  section: Section,
  node: GraphNode,
  attribution: OptionAttribution,
  labels: {
    save?: SaveBadge
    steamMenus?: SteamMenus | null
    ui: (
      key:
        | 'ui_includes_skipped'
        | 'ui_enter'
        | 'ui_exit'
        | 'ui_untrigger'
        | 'ui_save_pill'
        | 'ui_save_return_pill'
        | 'ui_note_short'
        | 'ui_reduced_return'
        | 'ui_chapter_return'
        | 'ui_condition_source_short',
    ) => string
    event: (mark: string) => string
    count: (count: number) => string
    sectionTitle: (sectionId: string) => string
    lang?: Lang | LangKey
  } = {
    // Chapter ordering needs the same slots before UI translations are available.
    ui: () => '',
    event: (mark) => mark,
    count: String,
    sectionTitle: (id) => id,
  },
): CardSlots {
  const badges: Badge[] = []
  if (node.skipBadge)
    badges.push({
      kind: 'untrigger',
      skipped: node.skipBadge === 'ui_includes_skipped',
      label: labels.ui(node.skipBadge),
    })
  for (const badge of node.routeBadges) {
    badges.push({ kind: badge.effect, label: badge.label || labels.ui(`ui_${badge.effect}`) })
  }
  const events = attribution.eventMarksByNode.get(node.id) ?? []
  for (const mark of events.slice(0, 2)) {
    const fullLabel = labels.event(mark)
    badges.push({ kind: 'event', mark, fullLabel, label: shortEventLabel(fullLabel) })
  }
  if (events.length > 2) badges.push({ kind: 'count', label: labels.count(events.length - 2) })
  if (node.endingMeta?.safeTag) badges.push({ kind: 'safeTag', label: node.endingMeta.safeTag })

  const actions: Action[] = []
  if (labels.save)
    actions.push({
      kind: labels.save,
      label: labels.ui(labels.save === 'return' ? 'ui_save_return_pill' : 'ui_save_pill'),
    })
  const note = ownedNoteFacts(section, node, attribution.pathGroupsByParent.get(node.id) ?? [], labels.steamMenus)
  if (hasOwnedDetailNote(node, note)) {
    actions.push({ kind: 'note', label: labels.ui('ui_note_short') })
  }
  if (node.conditionRef) {
    const ref = node.conditionRef
    const suffix =
      ref.sectionId === section.sectionId
        ? ''
        : localeSeparator(labels.lang ?? 'en') + labels.sectionTitle(ref.sectionId)
    actions.push({ kind: 'source', ref, label: labels.ui('ui_condition_source_short') + suffix })
  }
  if (node.dateRole !== 'exit') {
    for (const { kind, target } of node.jumps) {
      const label =
        kind === 'menuReturn'
          ? labels.ui('ui_chapter_return')
          : kind === 'retry'
            ? section.nodes.find((n) => n.id === target.nodeId)!.text
            : labels.sectionTitle(target.sectionId)
      actions.push({ kind: 'jump', target, label })
    }
    const parent = reducedParent(section, node)
    if (parent) actions.push({ kind: 'jump', label: labels.ui('ui_reduced_return'), target: parent })
  }
  return { endingKind: node.endingKind, title: node.text, hasIcon: true, badges, actions }
}
