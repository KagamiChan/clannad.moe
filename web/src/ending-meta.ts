import metadata from '../../data/ending-meta.json' with { type: 'json' }
import { catalogFor } from './catalog.ts'
import type { Lang } from './language.ts'
import { permitted, type Purpose } from './visibility.ts'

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

export function endingNote(meta: EndingMetaEntry | undefined, shield: boolean, purpose: Purpose = 'display') {
  return meta?.guideNote ?? (permitted('spoilerProtected', shield, purpose) ? meta?.spoilerNote : undefined)
}

export function isSpoilerMaskedTitle(nodeId: string, spoilerShield: boolean): boolean {
  return metadata.maskedNodes.includes(nodeId) && !permitted('spoilerProtected', spoilerShield, 'display')
}

export function maskedBadgeLabel(key: string | undefined, shield: boolean, character: string, sectionId: string, purpose: Purpose = 'display') {
  if (permitted('spoilerProtected', shield, purpose)) return
  if (key === 'naoyuki') return character + ' A'
  if (key === 'ushio') return character + ' B'
  if (sectionId === 'after-story') {
    if (key === 'fuko') return character + ' C'
    if (key === 'kouko') return character + ' D'
  }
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
