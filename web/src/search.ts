import { cachedLoad } from './data'
import { LANG_KEY, type Lang, type LangKey } from './i18n'
import { createSearcher } from './search-match'

export { visibleResults } from './search-match'
export type { SearchResult } from './search-match'

const indexLoaders = {
  zh: () => import('virtual:guide-search-zh.js'),
  en: () => import('virtual:guide-search-en.js'),
  ja: () => import('virtual:guide-search-ja.js'),
}
type Searcher = ReturnType<typeof createSearcher>
const cache = new Map<LangKey, Promise<(query: string, shield: boolean) => ReturnType<Searcher>>>()

export function loadSearch(lang: Lang) {
  const key = LANG_KEY[lang]
  return cachedLoad(cache, key, async () => {
    const { default: index } = await indexLoaders[key]()
    if (index.schemaVersion !== 4 || index.lang !== key) throw new Error('Invalid search index: ' + key)
    let masked: Searcher | undefined
    let original: Searcher | undefined
    return (query: string, shield: boolean) => {
      const search = shield ? masked ??= createSearcher(index, true) : original ??= createSearcher(index)
      return search(query)
    }
  })
}
