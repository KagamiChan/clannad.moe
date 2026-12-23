import { hydrateSearchIndex, type CompactSearchIndex } from './search-types'
import { cachedLoad, fetchJsonAsset } from './data'
import { LANG_KEY, type Lang, type LangKey } from './i18n'
import { createSearcher } from './search-match'

export { visibleResults } from './search-match'
export type { SearchMatchMode, SearchResult } from './search-match'

const searchModules = import.meta.env.SSR
  ? import.meta.glob<CompactSearchIndex>('./generated/guide-search-*.json', { import: 'default' })
  : null
const searchUrls = !import.meta.env.SSR
  ? import.meta.glob<string>('./generated/guide-search-*.json', {
      query: '?url&no-inline',
      import: 'default',
      eager: true,
    })
  : null

type Searcher = ReturnType<typeof createSearcher>
const cache = new Map<LangKey, Promise<Searcher>>()

export function loadSearch(lang: Lang) {
  const key = LANG_KEY[lang]
  return cachedLoad(cache, key, async () => {
    const path = './generated/guide-search-' + key + '.json'
    const compact = import.meta.env.SSR
      ? await searchModules![path]()
      : await fetchJsonAsset<CompactSearchIndex>(searchUrls![path])
    if (compact.schemaVersion !== 8 || compact.lang !== key) throw new Error('Invalid search index: ' + key)
    return createSearcher(hydrateSearchIndex(compact))
  })
}
