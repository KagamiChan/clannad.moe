import type { SemanticNodeKind } from '@clannad/core/node-schema'
import type { GuidanceRule, GraphNode } from '@clannad/core/types'
import type { Lang } from '@clannad/core/language'
import type { CardKind } from './node-schema'

type ChapterTarget = { sectionId: string; nodeId?: string }
export type ChapterPart = { text: string; target?: ChapterTarget }
export type ChapterNote = { id: string; text: string; parts?: ChapterPart[]; bullets?: ChapterItem[] }
export type ChapterParentLink = { label: string; parts: ChapterPart[] }
export type ChapterItem = { id?: string; parts: ChapterPart[]; groups?: ChapterGroup[] }
export type ChapterGroup = {
  label: string
  labelParts?: ChapterPart[]
  kind?:
    | GuidanceRule['kind']
    | 'select'
    | 'caution'
    | 'directOutcome'
    | 'scriptNote'
    | 'source'
    | 'skip'
    | 'basis'
    | 'menu'
    | 'savePoint'
    | 'commentNote'
  tier?: 'emphasis' | 'info'
  note?: string
  noteParts?: ChapterPart[]
  annotation?: string
  annotationParts?: ChapterPart[]
  itemsLabel?: string
  ordered?: boolean
  items: ChapterItem[]
}
export type ChapterContent = {
  lang: Lang
  sectionId: string
  title: string
  route: string
  nodes: {
    id: string
    kind: string
    cardKind: CardKind
    semanticKind: SemanticNodeKind
    endingKind?: GraphNode['endingKind']
    positiveEnding?: boolean
    returnsToMenu?: boolean
    returnsToMenuLabel?: string
    safeTag?: string
    isOption: boolean
    title: string
    parentLink?: ChapterParentLink
    notes: ChapterNote[]
    groups: ChapterGroup[]
  }[]
}
