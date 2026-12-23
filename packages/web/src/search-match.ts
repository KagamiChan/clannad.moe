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
  const parts = [hit.routeLabel, hit.sectionTitle, hit.date, hit.parent, ...(hit.ancestors ?? [])]
  return [...new Set(parts.filter(Boolean))].join(localeSeparator(lang))
}

const boost = { primary: 10, aliases: 7, choices: 5, catalog: 2, notes: 1, context: 1 }
const dateIndexedFields = new Set(['primary', 'context', 'notes', 'catalog'])
const dateTokenPrefix = ':date:'
const dateSpanPattern =
  /(?<![0-9a-z])(?:0?([45])\s*月\s*0?([1-9]|[12]\d|3[01])\s*日|(april|apr\.?|may)\s+0?([1-9]|[12]\d|3[01])|0?([45])[/.-]0?([1-9]|[12]\d|3[01]))(?![0-9a-z])/gi

function canonicalDateToken(month: number, day: number): string | null {
  if (month === 4 && day >= 1 && day <= 30) return `${dateTokenPrefix}4_${day}`
  if (month === 5 && day >= 1 && day <= 31) return `${dateTokenPrefix}5_${day}`
  return null
}

function isCanonicalDateToken(term: string): boolean {
  return term.startsWith(dateTokenPrefix)
}

function matchDateToken(match: RegExpExecArray): string | null {
  if (match[1] && match[2]) return canonicalDateToken(Number(match[1]), Number(match[2]))
  if (match[3] && match[4]) {
    const month = match[3].toLowerCase().startsWith('apr') ? 4 : 5
    return canonicalDateToken(month, Number(match[4]))
  }
  if (match[5] && match[6]) return canonicalDateToken(Number(match[5]), Number(match[6]))
  return null
}

function normalizeDateSpans(normalized: string): { tokens: string[]; remainder: string } {
  const tokens: string[] = []
  let remainder = ''
  let cursor = 0
  dateSpanPattern.lastIndex = 0
  for (let match = dateSpanPattern.exec(normalized); match; match = dateSpanPattern.exec(normalized)) {
    const token = matchDateToken(match)
    if (!token) continue
    tokens.push(token)
    remainder += normalized.slice(cursor, match.index) + ' '
    cursor = match.index + match[0].length
  }
  remainder += normalized.slice(cursor)
  return { tokens, remainder }
}

function parseExactDate(text: string): string | null {
  const normalized = processTerm(text).trim()
  if (!normalized) return null
  const { tokens, remainder } = normalizeDateSpans(normalized)
  return tokens.length === 1 && !remainder.trim() ? tokens[0] : null
}

function findDateSpanIndex(normalized: string, targetToken: string): number {
  dateSpanPattern.lastIndex = 0
  for (let match = dateSpanPattern.exec(normalized); match; match = dateSpanPattern.exec(normalized)) {
    if (matchDateToken(match) === targetToken) return match.index
  }
  return -1
}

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
      const pos = isCanonicalDateToken(term) ? findDateSpanIndex(text, term) : text.indexOf(term)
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
  const segmentWords = (text: string) =>
    Array.from(segmenter.segment(text))
      .filter((s) => s.isWordLike)
      .map((s) => s.segment)
  const search = new MiniSearch({
    fields: Object.keys(boost),
    stringifyField: (values: string[]) => values.join(' '),
    // Segment NFKC text before folding kana so katakana loanwords keep their word boundaries.
    tokenize: (text, field) => {
      const normalized = normalizeForSegment(text, index.lang)
      if (!field) {
        const { tokens, remainder } = normalizeDateSpans(normalized)
        return [...tokens, ...segmentWords(remainder)]
      }
      const words = segmentWords(normalized)
      if (!dateIndexedFields.has(field)) return words
      const { tokens } = normalizeDateSpans(normalized)
      return tokens.length ? [...words, ...tokens] : words
    },
    processTerm,
    searchOptions: {
      boost,
      prefix: (term) => !isCanonicalDateToken(term),
      fuzzy: (term) => (isCanonicalDateToken(term) ? false : 0.2),
    },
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
    const dateToken = doc.date ? parseExactDate(doc.date) : null
    const exactDate = doc.kind === 'date' ? parseExactDate(doc.text) : null
    const sectionDate = doc.kind === 'date' ? parseExactDate(title) : null
    search.add({ id: order, ...fields })
    return {
      labels,
      dateToken,
      exactDate,
      sectionDate,
      card: { ...doc, order, routeId, routeLabel: route, sectionTitle: title },
    }
  })

  return (query: string, mode: SearchMatchMode = 'or'): SearchResult[] => {
    const trimmed = query.trim()
    if (!trimmed) return []
    const key = processTerm(trimmed)
    const queryDate = parseExactDate(trimmed)
    const jump = routes.get(key) ?? routes.get(key.replace(/(?:路?线|るーと| route)$/, ''))
    const hits = search.search(trimmed, {
      combineWith: mode === 'and' ? 'AND' : 'OR',
      boostDocument: (id) => {
        const entry = cards[id]
        if (queryDate && entry.card.kind === 'date' && entry.dateToken === queryDate) {
          if (entry.exactDate === queryDate) return entry.sectionDate === queryDate ? 25 : 20
          return 12
        }
        return entry.labels.includes(key) ? 10 : 1
      },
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
