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

const katakanaRunPattern = /[ァ-ヶー]{2,}/g
const katakanaTokenPattern = /^[ァ-ヶー]{2,}$/
const katakanaCharPattern = /[ァ-ヶ]/
const katakanaOrProlongedPattern = /[ァ-ヶー]/
const hiraganaCharPattern = /[ぁ-ゖ]/
const kanaRunPattern = /[ぁ-ゖァ-ヶー]+/g
const standaloneHiraganaRunPattern = /^[ぁ-ゖー]+$/

interface KatakanaLexiconMeta {
  maxLen: number
  prefixes: Set<string>
}

const katakanaLexiconCache = new WeakMap<ReadonlySet<string>, KatakanaLexiconMeta>()

function getKatakanaLexiconMeta(lexicon: ReadonlySet<string>): KatakanaLexiconMeta {
  const cached = katakanaLexiconCache.get(lexicon)
  if (cached) return cached
  let maxLen = 0
  const prefixes = new Set<string>()
  for (const term of lexicon) {
    if (term.length > maxLen) maxLen = term.length
    for (let len = 3; len < term.length; len++) {
      prefixes.add(term.slice(0, len))
    }
  }
  const meta = { maxLen, prefixes }
  katakanaLexiconCache.set(lexicon, meta)
  return meta
}

let jaWordSegmenter: Intl.Segmenter | undefined

function getJaSegmenter() {
  return (jaWordSegmenter ??= new Intl.Segmenter('ja', { granularity: 'word' }))
}

function toKatakana(text: string) {
  return text.replace(/[ぁ-ゖ]/g, (h) => String.fromCharCode(h.charCodeAt(0) + 0x60))
}

function toHiragana(text: string) {
  return text.replace(/[ァ-ヶ]/g, (k) => String.fromCharCode(k.charCodeAt(0) - 0x60))
}

function normalizeJaIndexEntry(text: string) {
  const normalized = text.normalize('NFKC')
  const trimmed = normalized.trim()
  return standaloneHiraganaRunPattern.test(trimmed) && trimmed.includes('ー') ? toKatakana(normalized) : normalized
}

function collectKatakanaTerms(text: string | undefined, lexicon: Set<string>, segmenter: Intl.Segmenter) {
  if (!text) return
  const normalized = normalizeJaIndexEntry(text)
  for (const match of normalized.matchAll(katakanaRunPattern)) {
    const run = match[0]
    if (!katakanaCharPattern.test(run)) continue
    const folded = toHiragana(run)
    if (lexicon.has(folded)) continue
    lexicon.add(folded)
    for (const { segment, isWordLike } of segmenter.segment(run)) {
      if (isWordLike && katakanaTokenPattern.test(segment) && katakanaCharPattern.test(segment)) {
        lexicon.add(toHiragana(segment))
      }
    }
  }
}

export function buildKatakanaLexicon(index: SearchIndex): Set<string> {
  const lexicon = new Set<string>()
  if (index.lang !== 'ja') return lexicon
  const segmenter = getJaSegmenter()
  for (const { route, title, routeTerms } of Object.values(index.sections)) {
    collectKatakanaTerms(route, lexicon, segmenter)
    collectKatakanaTerms(title, lexicon, segmenter)
    for (const term of routeTerms) collectKatakanaTerms(term, lexicon, segmenter)
  }
  collectKatakanaTerms(index.achievementLabel, lexicon, segmenter)
  for (const doc of [...index.docs, ...index.aggregates]) {
    collectKatakanaTerms(doc.text, lexicon, segmenter)
    for (const alias of doc.aliases ?? []) collectKatakanaTerms(alias, lexicon, segmenter)
    for (const field of doc.fields ?? []) collectKatakanaTerms(field.text, lexicon, segmenter)
    collectKatakanaTerms(doc.date, lexicon, segmenter)
    collectKatakanaTerms(doc.parent, lexicon, segmenter)
    for (const ancestor of doc.ancestors ?? []) collectKatakanaTerms(ancestor, lexicon, segmenter)
  }
  return lexicon
}

function processTerm(term: string) {
  return toHiragana(term.normalize('NFKC').toLowerCase().replace(/[’‘']/g, "'"))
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

export function normalizeForSegment(text: string, lang: LangKey, katakanaLexicon?: ReadonlySet<string>) {
  const normalized = text.normalize('NFKC')
  if (lang !== 'ja' || !katakanaLexicon?.size) return normalized
  const segmenter = getJaSegmenter()
  const { maxLen, prefixes } = getKatakanaLexiconMeta(katakanaLexicon)
  const fullBoundaries = new Set<number>([normalized.length])
  const fullSegmentStarts: number[] = []
  for (const { index } of segmenter.segment(normalized)) {
    fullBoundaries.add(index)
    fullSegmentStarts.push(index)
  }
  let fullSegIdx = 0
  return normalized.replace(kanaRunPattern, (run, offset: number) => {
    if (!hiraganaCharPattern.test(run)) return run
    const folded = toHiragana(run)
    const nextChar = normalized[offset + run.length]
    const atTokenEnd = !nextChar || /\s/.test(nextChar)
    let promoted = ''
    let afterPromotion = false
    for (let pos = 0; pos < run.length;) {
      const remaining = run.length - pos
      if (fullBoundaries.has(offset + pos) || afterPromotion) {
        let matchEnd = -1
        for (let len = Math.min(maxLen, remaining); len >= 2; len--) {
          const end = pos + len
          if (
            end < run.length &&
            katakanaOrProlongedPattern.test(run[end - 1]) &&
            katakanaOrProlongedPattern.test(run[end])
          ) {
            continue
          }
          const slice = run.slice(pos, end)
          if (len === 2 && len < run.length && !katakanaOrProlongedPattern.test(slice)) {
            continue
          }
          if (len === 3 && pos > 0 && !katakanaOrProlongedPattern.test(slice) && !fullBoundaries.has(offset + end)) {
            continue
          }
          if (katakanaLexicon.has(folded.slice(pos, end))) {
            matchEnd = end
            break
          }
        }
        if (matchEnd > pos) {
          promoted += toKatakana(folded.slice(pos, matchEnd))
          pos = matchEnd
          afterPromotion = true
          continue
        }
        if (atTokenEnd && remaining >= 3 && prefixes.has(folded.slice(pos))) {
          promoted += toKatakana(folded.slice(pos))
          break
        }
      }
      while (fullSegIdx < fullSegmentStarts.length && fullSegmentStarts[fullSegIdx] <= offset + pos) {
        fullSegIdx += 1
      }
      const nextAbs = fullSegIdx < fullSegmentStarts.length ? fullSegmentStarts[fullSegIdx] : offset + run.length
      const next = Math.min(run.length, nextAbs - offset)
      promoted += run.slice(pos, next)
      pos = next
      afterPromotion = false
    }
    return promoted
  })
}

export function createSearcher(index: SearchIndex) {
  const segmenter =
    index.lang === 'ja'
      ? getJaSegmenter()
      : new Intl.Segmenter(index.lang === 'zh' ? 'zh-CN' : index.lang, { granularity: 'word' })
  const katakanaLexicon = index.lang === 'ja' ? buildKatakanaLexicon(index) : undefined
  const segmentWords = (text: string) =>
    Array.from(segmenter.segment(text))
      .filter((s) => s.isWordLike)
      .map((s) => s.segment)
  const search = new MiniSearch({
    fields: Object.keys(boost),
    stringifyField: (values: string[]) => (index.lang === 'ja' ? values.map(normalizeJaIndexEntry) : values).join(' '),
    // Segment NFKC text before folding kana so katakana loanwords keep their word boundaries.
    tokenize: (text, field) => {
      if (!field) {
        const normalized = normalizeForSegment(text, index.lang, katakanaLexicon)
        const { tokens, remainder } = normalizeDateSpans(normalized)
        return [...tokens, ...segmentWords(remainder)]
      }
      const normalized = text.normalize('NFKC')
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
    const jump = routes.get(key) ?? routes.get(key.replace(/(?:\s*(?:路?线|るーと)|\s+route)$/, ''))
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
