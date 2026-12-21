import type { CardKind } from './node-schema'

export const searchLocales = ['zh', 'en', 'ja'] as const
export type SearchLocale = (typeof searchLocales)[number]

export type SearchField = {
  kind: 'catalog' | 'title' | 'choice' | 'condition' | 'comment' | 'caution' | 'note' | 'successor' | 'reference'
  text: string
  source?: string
}

export type SearchForm = {
  kind: 'reading' | 'alias'
  text: string
  original?: string
}

type SearchDestination =
  | { kind: CardKind | 'route'; sectionId: string; nodeId: string; achievementId?: never }
  | { kind: 'achievement'; achievementId: string; sectionId: ''; nodeId: '' }

export type SearchDoc = SearchDestination & {
  text: string
  endingKind?: import('@clannad/core/types').GraphNode['endingKind']
  eventMarks?: string[]
  date?: string
  parent?: string
  fields?: SearchField[]
  forms?: SearchForm[]
}

export type SearchSection = {
  title: string
  routeId: string
  route: string
  routeTerms: string[]
}

export type SearchIndex = {
  schemaVersion: 4
  lang: SearchLocale
  sections: Record<string, SearchSection>
  docs: SearchDoc[]
  // Unchanged public documents share storage with their unshielded counterparts.
  publicDocs: (SearchDoc | number)[]
  aggregates: SearchDoc[]
  publicAggregates: SearchDoc[]
  achievementLabel: string
}
