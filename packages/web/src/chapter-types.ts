import type { CommentRule } from '@clannad/core/types'
import type { Lang } from '@clannad/core/language'

type ChapterTarget = { sectionId: string; nodeId?: string }
export type ChapterPart = { text: string; target?: ChapterTarget }
export type ChapterNote = { id: string; text: string; parts?: ChapterPart[]; bullets?: ChapterItem[] }
export type ChapterItem = { id?: string; parts: ChapterPart[]; groups?: ChapterGroup[] }
export type ChapterGroup = {
  label: string
  labelParts?: ChapterPart[]
  kind?: CommentRule['kind'] | 'select' | 'caution' | 'scriptNote' | 'source' | 'skip'
  note?: string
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
    isOption: boolean
    title: string
    noteHeading?: string
    notes: ChapterNote[]
    groups: ChapterGroup[]
  }[]
}
