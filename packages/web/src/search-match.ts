import MiniSearch from 'minisearch'
import { localeSeparator, type Lang, type LangKey } from '@clannad/core/language'
import type { SearchDoc, SearchField, SearchIndex } from './search-types.ts'

export type SearchMatchMode = 'or' | 'and'
export type SearchResult = SearchDoc & {
  order: number
  routeId: string
  routeLabel: string
  sectionTitle: string
  snippet?: string
}

export function resultContext(
  hit: SearchDoc & { routeLabel: string; sectionTitle: string },
  lang: Lang | LangKey = 'en',
) {
  const parts = [hit.routeLabel, hit.date ?? hit.sectionTitle, hit.parent, ...(hit.ancestors ?? [])]
  return [...new Set(parts.filter(Boolean))].join(localeSeparator(lang))
}

const boost = { primary: 10, aliases: 7, choices: 5, catalog: 2, notes: 1, context: 1 }

function processTerm(term: string) {
  return term
    .normalize('NFKC')
    .toLowerCase()
    .replace(/[’‘']/g, "'")
    .replace(/[ァ-ヶ]/g, (k) => String.fromCharCode(k.charCodeAt(0) - 0x60))
}

function preview(text: string, at: number) {
  if (text.length <= 132) return text
  const start = Math.max(0, at - 28)
  const end = start + 132
  return (start ? '…' : '') + text.slice(start, end).trim() + (end < text.length ? '…' : '')
}

function snippet(doc: SearchDoc, match: Record<string, string[]>) {
  const entries = Object.entries(match)
  for (const field of doc.fields ?? []) {
    if (field.text === doc.text) continue
    const name = fieldName(field.kind)
    const text = processTerm(field.text)
    let at = Infinity
    for (const [term, names] of entries) {
      if (!names.includes(name)) continue
      const pos = text.indexOf(term)
      if (pos >= 0) at = Math.min(at, pos)
    }
    if (at !== Infinity) return preview(field.text, at)
  }
}

function fieldName(kind: SearchField['kind']) {
  if (kind === 'choice' || kind === 'title') return 'primary'
  if (kind === 'successor') return 'choices'
  return kind === 'catalog' ? 'catalog' : 'notes'
}

export function normalizeForSegment(text: string, lang: LangKey) {
  const normalized = text.normalize('NFKC')
  if (lang !== 'ja') return normalized
  return normalized.replace(/[ぁ-ゖ]+ー[ぁ-ゖー]*/g, (run) =>
    run.replace(/[ぁ-ゖ]/g, (h) => String.fromCharCode(h.charCodeAt(0) + 0x60)),
  )
}

export function createSearcher(index: SearchIndex) {
  const segmenter = new Intl.Segmenter(index.lang === 'zh' ? 'zh-CN' : index.lang, { granularity: 'word' })
  const search = new MiniSearch({
    fields: Object.keys(boost),
    stringifyField: (values: string[]) => values.join(' '),
    // Segment NFKC text before folding kana so katakana loanwords keep their word boundaries.
    tokenize: (text) =>
      Array.from(segmenter.segment(normalizeForSegment(text, index.lang)))
        .filter((s) => s.isWordLike)
        .map((s) => s.segment),
    processTerm,
    searchOptions: { boost, prefix: true, fuzzy: 0.2 },
  })
  const routes = new Map<string, SearchResult>()
  for (const [sectionId, { route, routeTerms, routeId, title }] of Object.entries(index.sections)) {
    const target = { sectionId, nodeId: '', routeId, routeLabel: route, sectionTitle: title }
    const jump: SearchResult = { ...target, kind: 'route', text: route, order: -1 }
    for (const name of [route, ...routeTerms]) {
      const key = processTerm(name)
      if (!routes.has(key)) routes.set(key, jump)
    }
  }

  const cards = [...index.docs, ...index.aggregates].map((doc, order) => {
    const { route, routeTerms, routeId, title } =
      doc.kind === 'achievement'
        ? { route: index.achievementLabel, routeTerms: [], routeId: 'achievements', title: '' }
        : index.sections[doc.sectionId]
    const fields: Record<keyof typeof boost, string[]> = {
      primary: [doc.text],
      aliases: doc.aliases ?? [],
      choices: [],
      catalog: [],
      notes: [],
      context: [route, ...routeTerms, doc.date ?? '', doc.parent ?? '', ...(doc.ancestors ?? [])],
    }
    for (const { kind, text } of doc.fields ?? []) fields[fieldName(kind)].push(text)
    const labels = [...fields.primary, ...fields.aliases, ...fields.catalog].map(processTerm)
    search.add({ id: order, ...fields })
    return { labels, card: { ...doc, order, routeId, routeLabel: route, sectionTitle: title } }
  })

  return (query: string, mode: SearchMatchMode = 'or'): SearchResult[] => {
    const trimmed = query.trim()
    if (!trimmed) return []
    const key = processTerm(trimmed)
    const jump = routes.get(key) ?? routes.get(key.replace(/(?:路?线|るーと| route)$/, ''))
    const hits = search.search(trimmed, {
      combineWith: mode === 'and' ? 'AND' : 'OR',
      boostDocument: (id) => (cards[id].labels.includes(key) ? 10 : 1),
    })
    const results: SearchResult[] = hits.map(({ id, match }) => {
      const { card } = cards[id]
      return { ...card, snippet: snippet(card, match) }
    })
    if (jump) results.unshift(jump)
    return results
  }
}

export function visibleResults(matches: SearchResult[], kind: string, story: boolean, grouped: boolean) {
  const filtered = matches.filter((hit) => !kind || hit.kind === kind)
  if (story) filtered.sort((a, b) => a.order - b.order)
  const hits = filtered.slice(0, 60)
  const total = filtered.length
  if (!grouped) return { total, hits }
  const pinned = hits.filter((hit) => hit.kind === 'route')
  const groups = new Map<string, SearchResult[]>()
  for (const hit of hits) {
    if (hit.kind === 'route') continue
    if (!groups.has(hit.routeId)) groups.set(hit.routeId, [])
    groups.get(hit.routeId)!.push(hit)
  }
  return { total, hits: [...pinned, ...[...groups.values()].flat()] }
}
