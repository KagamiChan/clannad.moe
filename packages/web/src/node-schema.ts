import type { SemanticNodeKind } from '@clannad/core/node-schema'
import type { GraphNode } from '@clannad/core/types'

export function showChoiceDestination(
  mode: 'current' | 'historical' | 'referenced',
  sectionId: string,
  target?: string,
) {
  return mode !== 'current' || (!!target && target !== sectionId)
}

// Keep the chart's CSS and search keys independent of the stored node spelling.
export const cardKinds = {
  'choice-menu': 'selection',
  'choice-option': 'option',
  condition: 'condition',
  'condition-branch': 'condition_branch',
  ending: 'quit',
  event: 'event',
} as const satisfies Record<SemanticNodeKind, string>

export type CardKind = (typeof cardKinds)[SemanticNodeKind] | 'date' | 'orb' | 'jump'

export function visualKind(
  model: { semanticKind: SemanticNodeKind },
  node: Pick<GraphNode, 'kind' | 'optionStyle'>,
): CardKind {
  if (node.optionStyle === 'orb') return 'orb'
  if (model.semanticKind === 'event' && node.kind === 'date') return 'date'
  return cardKinds[model.semanticKind]
}
