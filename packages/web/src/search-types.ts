import type { CardKind } from './node-schema'

export const searchLocales = ['zh', 'en', 'ja'] as const
export type SearchLocale = (typeof searchLocales)[number]

export type SearchField = {
  kind: 'catalog' | 'title' | 'choice' | 'condition' | 'comment' | 'caution' | 'note' | 'successor' | 'reference'
  text: string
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
  ancestors?: string[]
  fields?: SearchField[]
  aliases?: string[]
}

export type SearchSection = {
  title: string
  routeId: string
  route: string
  routeTerms: string[]
}

export type SearchIndex = {
  schemaVersion: 8
  lang: SearchLocale
  sections: Record<string, SearchSection>
  docs: SearchDoc[]
  aggregates: SearchDoc[]
  achievementLabel: string
}

export type CompactSearchField = [kindIdx: number, text: string]

export type CompactSearchDoc = [
  sectionIdx: number,
  nodeId: string,
  text: string,
  kindIdx: number,
  dateIdx?: number | null,
  parent?: string | null,
  fields?: CompactSearchField[] | null,
  endingKind?: import('@clannad/core/types').GraphNode['endingKind'] | null,
  eventMarks?: string[] | null,
  ancestors?: string[] | null,
  aliases?: string[] | null,
  achievementId?: string | null,
]

export type CompactSearchIndex = {
  schemaVersion: 8
  lang: SearchLocale
  sectionIds: string[]
  docKinds: SearchDoc['kind'][]
  fieldKinds: SearchField['kind'][]
  dates: string[]
  sections: Record<string, SearchSection>
  docs: CompactSearchDoc[]
  aggregates: CompactSearchDoc[]
  achievementLabel: string
}

function intern<T>(table: T[], index: Map<T, number>, value: T): number {
  let idx = index.get(value)
  if (idx === undefined) {
    idx = table.length
    table.push(value)
    index.set(value, idx)
  }
  return idx
}

export function compactSearchIndex(index: SearchIndex): CompactSearchIndex {
  const sectionIds: string[] = []
  const sectionIdxMap = new Map<string, number>()
  const docKinds: SearchDoc['kind'][] = []
  const docKindMap = new Map<SearchDoc['kind'], number>()
  const fieldKinds: SearchField['kind'][] = []
  const fieldKindMap = new Map<SearchField['kind'], number>()
  const dates: string[] = []
  const dateMap = new Map<string, number>()

  function encodeDoc(doc: SearchDoc): CompactSearchDoc {
    const sectionIdx = doc.sectionId ? intern(sectionIds, sectionIdxMap, doc.sectionId) : -1
    const kindIdx = intern(docKinds, docKindMap, doc.kind)
    const dateIdx = doc.date != null ? intern(dates, dateMap, doc.date) : null
    const fields = doc.fields?.map<CompactSearchField>((f) => [intern(fieldKinds, fieldKindMap, f.kind), f.text])
    const row: unknown[] = [
      sectionIdx,
      doc.nodeId,
      doc.text,
      kindIdx,
      dateIdx,
      doc.parent ?? null,
      fields ?? null,
      doc.endingKind ?? null,
      doc.eventMarks ?? null,
      doc.ancestors ?? null,
      doc.aliases ?? null,
      doc.kind === 'achievement' ? doc.achievementId : null,
    ]
    while (row.length > 4 && row[row.length - 1] === null) row.pop()
    return row as CompactSearchDoc
  }

  return {
    schemaVersion: 8,
    lang: index.lang,
    sectionIds,
    docKinds,
    fieldKinds,
    dates,
    sections: index.sections,
    docs: index.docs.map(encodeDoc),
    aggregates: index.aggregates.map(encodeDoc),
    achievementLabel: index.achievementLabel,
  }
}

export function hydrateSearchIndex(compact: CompactSearchIndex): SearchIndex {
  const { sectionIds, docKinds, fieldKinds, dates } = compact

  function decodeDoc(row: CompactSearchDoc): SearchDoc {
    const kind = docKinds[row[3]]
    const base =
      kind === 'achievement'
        ? ({ kind: 'achievement', achievementId: row[11]!, sectionId: '', nodeId: '', text: row[2] } as SearchDoc)
        : ({
            kind,
            sectionId: row[0] >= 0 ? sectionIds[row[0]] : '',
            nodeId: row[1],
            text: row[2],
          } as SearchDoc)
    if (row[4] != null) base.date = dates[row[4]]
    if (row[5] != null) base.parent = row[5]
    if (row[6] != null) base.fields = row[6].map(([k, text]) => ({ kind: fieldKinds[k], text }))
    if (row[7] != null) base.endingKind = row[7]
    if (row[8] != null) base.eventMarks = row[8]
    if (row[9] != null) base.ancestors = row[9]
    if (row[10] != null) base.aliases = row[10]
    return base
  }

  return {
    schemaVersion: compact.schemaVersion,
    lang: compact.lang,
    sections: compact.sections,
    docs: compact.docs.map(decodeDoc),
    aggregates: compact.aggregates.map(decodeDoc),
    achievementLabel: compact.achievementLabel,
  }
}
