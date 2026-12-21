import type { NoteFact } from './presentation'
import type { CommentRule } from '@clannad/core/types'
import type { Lang } from '@clannad/core/language'

export type ChapterTarget = { sectionId: string; nodeId?: string }
export type ChapterPart = { text: string; target?: ChapterTarget; spoiler?: true }
export type ChapterItem = { id?: string; parts: ChapterPart[]; groups?: ChapterGroup[] }
export type ChapterGroup = {
  label: string
  kind?: CommentRule['kind'] | 'select' | 'caution' | 'scriptNote' | 'source' | 'skip'
  note?: string
  annotation?: string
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
    spoiler?: true
    title: string
    noteHeading?: string
    notes: NoteFact[]
    groups: ChapterGroup[]
  }[]
}
