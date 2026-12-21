import metadata from '../../../data/ending-meta.json' with { type: 'json' }
import { catalogFor } from './catalog.ts'
import type { Lang } from '@clannad/core/language'
import { permitted } from './visibility.ts'
export { endingNote, maskedBadgeLabel } from './visibility.ts'

export type EndingMetaEntry = {
  /** Spoiler-free trigger/branch distinction shown in Target Picker & Node Drawer. */
  safeTag: string
  guideNote?: string
  /** Story/scene uniqueness masked when Spoiler Shield is ON. */
  spoilerNote?: string
}

export function getEndingMeta(nodeId: string, lang: Lang): EndingMetaEntry | undefined {
  return catalogFor(lang).endings[nodeId]
}

export function isSpoilerMaskedTitle(nodeId: string, spoilerShield: boolean): boolean {
  return metadata.maskedNodes.includes(nodeId) && !permitted('spoilerProtected', spoilerShield, 'display')
}

export function maskNodeTitle(
  nodeId: string,
  originalTitle: string,
  lang: Lang,
  spoilerShield: boolean,
): string {
  if (!isSpoilerMaskedTitle(nodeId, spoilerShield)) return originalTitle
  return catalogFor(lang).masks[nodeId].maskedTitle
}
