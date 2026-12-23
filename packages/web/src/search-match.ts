import { localeSeparator, type Lang, type LangKey } from '@clannad/core/language'
import type { SearchDoc, SearchIndex } from './search-types.ts'

const resultLimit = 60

export type SearchResult = SearchDoc & {
  rank: number
  score: number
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

const cjk = '[\\p{Script=Han}\\p{Script=Hiragana}ー]'
const spacesInCjk = new RegExp(`(?<=${cjk}) +(?=${cjk})`, 'gu')
const scriptBoundary = new RegExp(`(?<=${cjk})(?=[a-z])|(?<=[a-z])(?=${cjk})`, 'gu')
const cjkEnd = new RegExp(cjk + '$', 'u')
const cjkStart = new RegExp('^' + cjk, 'u')
const digitBoundary = /(?<=\p{L})(?=\d)|(?<=\d)(?=\p{L})/gu
const sContractions = new Set([
  'all',
  'he',
  'here',
  'how',
  'it',
  'let',
  'she',
  'that',
  'there',
  'what',
  'when',
  'where',
  'who',
  'why',
])

function normalizeSearch(text: string): string {
  return text
    .normalize('NFKC')
    .toLowerCase()
    .replaceAll('ū', 'u')
    .replaceAll('ō', 'o')
    .replace(/\b([a-z]+)[’‘']s\b/g, (_, stem: string) => (sContractions.has(stem) ? `${stem}s` : stem))
    .replace(/[’‘']/g, '')
    .replace(/[ァ-ヶ]/g, (kana) => String.fromCharCode(kana.charCodeAt(0) - 0x60))
    .replace(/[^\p{L}\p{N}ー]+/gu, ' ')
    .replace(spacesInCjk, '')
    .replace(scriptBoundary, ' ')
    .replace(digitBoundary, ' ')
    .trim()
}

const datePattern =
  /\b(apr(?:il)?\.?|may)\s*(\d{1,2})(?:st|nd|rd|th)?\b|([45])\s*月\s*(\d{1,2})\s*日|(?<!\d)([45])\s*[/.-]\s*(\d{1,2})(?!\d)/gi

function dates(text: string): string[] {
  return [...text.normalize('NFKC').matchAll(datePattern)].map((match) => {
    const month = match[1] ? (match[1].toLowerCase() === 'may' ? '5' : '4') : match[3] || match[5]
    return month + '/' + Number(match[2] || match[4] || match[6])
  })
}

function negated(text: string): boolean {
  return /\b(?:no|not|never|dont|doesnt|didnt|cant|cannot|wont|without)\b|ない|なかった|ません|ずに|不|没|無|無い|别|不要/.test(
    text,
  )
}

function phraseAt(text: string, query: string): number {
  let from = 0
  while (from <= text.length) {
    const at = text.indexOf(query, from)
    if (at < 0) return -1
    // Numeric suffixes and dates are complete tokens, even in unspaced text.
    if (
      (!/^\d/.test(query) || !/\d/.test(text[at - 1] ?? '')) &&
      (!/\d$/.test(query) || !/\d/.test(text[at + query.length] ?? ''))
    )
      return at
    from = at + 1
  }
  return -1
}

type Field = { normalized: string; original: string }
type PreparedDoc = {
  order: number
  doc: SearchDoc
  catalog: Field[]
  primary: Field[]
  aliases: Field[]
  body: Field[]
  dateKeys: string[]
}
type PreparedSection = {
  title: string
  route: string
  terms: string[]
}
type Query = {
  text: string
  parts: string[]
  words: string[]
  negative: boolean
  containsNumber: boolean
  numberedEnding: boolean
  qualified: boolean
  qualifiers?: string[]
  fuzzy: boolean
}
type Match = { rank: number; score: number; original?: string; term?: string }

function asQuery(text: string, qualified = false, qualifiers?: string[]): Query {
  const normalized = normalizeSearch(text)
  const parts = text.normalize('NFKC').trim().split(/\s+/).map(normalizeSearch).filter(Boolean)
  const words = normalized.split(' ')
  const negative = negated(normalized)
  const containsNumber = /\d/.test(normalized)
  return {
    text: normalized,
    parts,
    words,
    negative,
    containsNumber,
    numberedEnding: /(?:ending|えんど) \d/.test(normalized),
    qualified,
    qualifiers,
    fuzzy: !negative && !containsNumber && words.some(typoEligible),
  }
}

function typoEligible(term: string): boolean {
  return term.length >= 5 && /^[a-z]+$|^[\p{Script=Han}\p{Script=Hiragana}ー]+$/u.test(term)
}

function oneEdit(left: string, right: string): boolean {
  let first = 0
  while (left[first] === right[first] && first < left.length) first++
  if (left.length > right.length) return oneEdit(right, left)
  if (left.length !== right.length) return left.slice(first) === right.slice(first + 1)
  if (left.slice(first + 1) === right.slice(first + 1)) return true
  return (
    left[first] === right[first + 1] &&
    left[first + 1] === right[first] &&
    left.slice(first + 2) === right.slice(first + 2)
  )
}

function closeTerm(query: string, candidate: string): boolean {
  if (!typoEligible(query) || Math.abs(query.length - candidate.length) > 1) return false
  // A single edit can disrupt several adjacent pairs, but a word of this
  // length must still share at least one pair with a plausible candidate.
  for (let i = 0; i < query.length - 1; i++) {
    if (candidate.includes(query.slice(i, i + 2))) return oneEdit(query, candidate)
  }
  return false
}

function typoMatch(query: Query, text: string): boolean {
  if (negated(text)) return false
  const words = text.split(' ')
  for (let start = 0; start <= words.length - query.words.length; start++) {
    let edits = 0
    let i = 0
    for (; i < query.words.length; i++) {
      if (query.words[i] === words[start + i]) continue
      if (edits || !closeTerm(query.words[i], words[start + i])) break
      edits++
    }
    if (i === query.words.length && edits === 1) return true
  }
  return false
}

function matchFields(fields: Field[], query: Query, tier: number, option = false): Match | undefined {
  let best: Match | undefined
  for (const { normalized, original } of fields) {
    const at = phraseAt(normalized, query.text)
    if (at < 0) continue
    const quality = normalized === query.text ? 0 : at === 0 ? 1 : 2
    let rank = tier + quality
    if (option && quality > 0) {
      const negative = negated(normalized)
      if (query.negative && !negative) continue
      if (!query.negative && negative) rank += 2
    }
    const match = { rank, score: at * 2 + normalized.length - query.text.length, original, term: query.text }
    if (!best || match.rank < best.rank || (match.rank === best.rank && match.score < best.score)) best = match
  }
  return best
}

function searchCard(item: PreparedDoc, query: Query): Match | undefined {
  const primary = matchFields(item.primary, query, 0, item.doc.kind === 'option')
  if (primary?.rank === 0) return primary
  if (item.aliases.some((alias) => alias.normalized === query.text)) {
    return { rank: 1, score: 0 }
  }
  // Catalog entries match as phrases. Combining fragments from unrelated
  // notes would invent matches that no individual entry contains.
  const catalog = matchFields(item.catalog, query, 1)
  if (catalog?.rank === 1) return catalog
  if (primary) return primary
  const form = matchFields(item.aliases, query, 2, item.doc.kind === 'option')
  if (form) return form
  if (catalog) return catalog
  if (query.negative && item.doc.kind === 'option' && !item.primary.some((field) => negated(field.normalized))) return
  if (query.numberedEnding && item.doc.kind === 'quit') return
  const body = matchFields(item.body, query, 5)
  // A menu containing the exact playable choice belongs beside that option.
  if (
    body?.rank === 5 &&
    item.doc.kind === 'selection' &&
    item.doc.fields?.some((field) => field.kind === 'successor' && field.text === body.original)
  ) {
    return { ...body, rank: 0, score: 1 }
  }
  if (body) return body
  // Space-separated fragments can describe a card across multiple fields.
  // Keep numbered labels and negated phrases together in a single field.
  if (query.parts.length < 2 || query.containsNumber || query.negative) return
  const fields = [...item.primary, ...item.aliases, ...item.body]
  if (query.parts.every((part) => fields.some((field) => phraseAt(field.normalized, part) >= 0))) {
    const field = fields.find((field) => query.parts.some((part) => phraseAt(field.normalized, part) >= 0))!
    return { rank: 8, score: 0, original: field.original, term: query.parts[0] }
  }
}

const routeSuffixPattern = '(?: ?(?:路?线|るーと)| ?s? route)'
const leadingRouteSuffix = new RegExp('^' + routeSuffixPattern)
const trailingRouteSuffix = new RegExp(routeSuffixPattern + '$')

function stripRouteSuffix(text: string): string {
  return text.replace(trailingRouteSuffix, '').trim()
}

function stripQualifiedTerm(text: string, term: string): string | undefined {
  if (text.startsWith(term)) {
    const afterTerm = text.slice(term.length)
    const suffix = afterTerm.match(leadingRouteSuffix)?.[0]
    if (suffix) {
      const rest = afterTerm.slice(suffix.length)
      if (!rest || rest.startsWith(' ') || cjkEnd.test(suffix)) return rest
    }
    if (!afterTerm || afterTerm.startsWith(' ') || cjkEnd.test(term)) return afterTerm
  }
  for (const candidate of [text, stripRouteSuffix(text)]) {
    if (candidate === term) return ''
    if (candidate.endsWith(' ' + term) || (cjkStart.test(term) && candidate.endsWith(term))) {
      return candidate.slice(0, -term.length)
    }
  }
}

function qualifiedQuery(query: Query, section: PreparedSection): Query {
  for (const term of section.terms) {
    const rest = stripQualifiedTerm(query.text, term)
    if (rest !== undefined) {
      const qualifiers = section.terms.filter((alias) => containsQualifier(term, alias))
      return asQuery(rest, true, qualifiers)
    }
  }
  return query
}

function containsQualifier(text: string, qualifier: string): boolean {
  const asciiWord = /^[a-z]/.test(qualifier)
  let from = 0
  while (from <= text.length) {
    const at = text.indexOf(qualifier, from)
    if (at < 0) return false
    if (!asciiWord || at === 0 || text[at - 1] === ' ') return true
    from = at + 1
  }
  return false
}

function matchQualifier(item: PreparedDoc, qualifiers?: string[]): number {
  if (!qualifiers) return 0
  const fields = [...item.primary, ...item.aliases, ...item.body, ...item.catalog]
  // Terms are longest first, so prefer the full qualifier over a contained alias.
  for (const term of qualifiers) {
    if (fields.some((field) => containsQualifier(field.normalized, term))) return term === qualifiers[0] ? 2 : 1
  }
  return 0
}

function preview(text: string, term: string): string {
  if (text.length <= 132) return text
  const clauses = text.split(/(?<=[。！？!?\n])|(?<=\.)\s+/)
  const clause = clauses.find((clause) => phraseAt(normalizeSearch(clause), term) >= 0) ?? text
  const at = phraseAt(normalizeSearch(clause), term)
  const start = Math.max(0, at - 28)
  return (
    (start || clause !== clauses[0] ? '…' : '') +
    clause.slice(start, start + 132).trim() +
    (start + 132 < clause.length || clause !== clauses.at(-1) ? '…' : '')
  )
}

const compareId = (a: string, b: string) => (a < b ? -1 : a > b ? 1 : 0)

export function createSearcher(index: SearchIndex): (query: string) => SearchResult[] {
  const sections = new Map<string, PreparedSection>(
    Object.entries(index.sections).map(([id, section]) => [
      id,
      {
        title: section.title,
        route: section.route,
        terms: [...new Set([section.route, ...section.routeTerms].map(normalizeSearch))].sort(
          (a, b) => b.length - a.length || compareId(a, b),
        ),
      },
    ]),
  )
  function fields(original: string, form = original): Field[] {
    const normalized = normalizeSearch(form)
    const variants = [{ original, normalized }]
    if (/[’‘']s\b/i.test(form)) {
      const joined = normalizeSearch(form.replace(/[’‘']/g, ''))
      if (joined !== normalized) variants.push({ original, normalized: joined })
    }
    return variants
  }
  const prepared = [...index.docs, ...index.aggregates].map((doc: SearchDoc, order): PreparedDoc => {
    const primary = fields(doc.text)
    const body: Field[] = []
    const catalog: Field[] = []
    for (const item of doc.fields ?? []) {
      const target =
        item.kind === 'catalog' ? catalog : item.kind === 'choice' || item.kind === 'title' ? primary : body
      target.push(...fields(item.text))
    }
    for (const context of [doc.parent, doc.date, ...(doc.ancestors ?? [])]) {
      if (context) body.push(...fields(context))
    }
    const section = doc.kind === 'achievement' ? undefined : sections.get(doc.sectionId)!
    return {
      order,
      doc,
      primary,
      body,
      catalog,
      aliases: (doc.aliases ?? []).flatMap((alias) => fields(doc.text, alias)),
      dateKeys: section ? dates(doc.date ?? section.title) : [],
    }
  })

  return (rawQuery) => {
    const full = asQuery(rawQuery)
    if (!full.text) return []
    const routeName = stripRouteSuffix(full.text)
    const jumps = new Map<string, SearchResult>()
    for (const [sectionId, section] of sections) {
      if (!section.terms.includes(full.text) && !section.terms.includes(routeName)) continue
      const { routeId, route, title } = index.sections[sectionId]
      if (!jumps.has(routeId))
        jumps.set(routeId, {
          kind: 'route',
          sectionId,
          nodeId: '',
          routeId,
          routeLabel: route,
          text: route,
          sectionTitle: title,
          order: -1,
          rank: -1,
          score: 0,
        })
    }
    const requestedDates = dates(rawQuery)
    const withoutDate = requestedDates.length
      ? asQuery(rawQuery.normalize('NFKC').replace(datePattern, ' '), true)
      : full
    const queries = new Map(
      [...sections].map(([id, section]) => [
        id,
        {
          regular: jumps.has(index.sections[id].routeId) ? asQuery('', true) : qualifiedQuery(full, section),
          dated: qualifiedQuery(withoutDate, section),
        },
      ]),
    )
    const ranked: { item: PreparedDoc; match: Match; context: number; qualifierMatch: number }[] = []
    const fuzzy: { item: PreparedDoc; query: Query; context: number }[] = []
    for (const item of prepared) {
      const entry = item.doc.kind === 'achievement' ? { regular: full, dated: full } : queries.get(item.doc.sectionId)!
      const dateMatches = requestedDates.length > 0 && requestedDates.every((date) => item.dateKeys.includes(date))
      const query = dateMatches ? entry.dated : entry.regular
      const context = Number(query.qualified) + Number(dateMatches)
      const direct = searchCard(item, full)
      const qualified = query === full ? direct : query.text ? searchCard(item, query) : { rank: 9, score: 0 }
      const match = direct && (!qualified || direct.rank <= qualified.rank) ? direct : qualified
      if (match) {
        const qualifierMatch = matchQualifier(item, query.qualifiers)
        ranked.push({ item, match, context, qualifierMatch })
      } else if (query.fuzzy && (!requestedDates.length || dateMatches)) fuzzy.push({ item, query, context })
    }
    if (ranked.length < 3) {
      for (const { item, query, context } of fuzzy) {
        const match = [...item.primary, ...item.aliases].find((field) => typoMatch(query, field.normalized))
        if (match)
          ranked.push({
            item,
            context,
            qualifierMatch: matchQualifier(item, query.qualifiers),
            match: { rank: 10, score: match.normalized.length, original: match.original },
          })
      }
    }
    const conditionPenalty = ({ doc }: PreparedDoc) =>
      doc.kind === 'condition' || doc.kind === 'condition_branch' ? 1 : 0
    const cards = ranked
      .sort(
        (a, b) =>
          (jumps.size && conditionPenalty(a.item) - conditionPenalty(b.item)) ||
          a.match.rank - b.match.rank ||
          b.context - a.context ||
          conditionPenalty(a.item) - conditionPenalty(b.item) ||
          b.qualifierMatch - a.qualifierMatch ||
          a.match.score - b.match.score ||
          a.item.order - b.item.order,
      )
      .map(({ item: { doc, order }, match }) => {
        const { title, route, routeId } =
          doc.kind === 'achievement'
            ? { title: '', route: index.achievementLabel, routeId: 'achievements' }
            : index.sections[doc.sectionId]
        return {
          ...doc,
          order,
          rank: match.rank,
          score: match.score,
          routeId,
          sectionTitle: title,
          routeLabel: route,
          snippet:
            match.original && match.original !== doc.text ? preview(match.original, match.term ?? '') : undefined,
        }
      })
    return [...jumps.values(), ...cards]
  }
}

// Index insertion order follows the manifest and chapter reading order.
export function visibleResults(matches: SearchResult[], kind: string, story: boolean, grouped: boolean) {
  const filtered = matches.filter((hit) => !kind || hit.kind === kind)
  if (story) filtered.sort((a, b) => a.order - b.order)
  const hits = filtered.slice(0, resultLimit)
  if (!grouped) return { total: filtered.length, hits }
  const pinned = hits.filter((hit) => hit.kind === 'route')
  const routes = new Map<string, SearchResult[]>()
  for (const hit of hits) {
    if (hit.kind === 'route') continue
    const group = routes.get(hit.routeId)
    if (group) group.push(hit)
    else routes.set(hit.routeId, [hit])
  }
  return { total: filtered.length, hits: [...pinned, ...[...routes.values()].flat()] }
}
