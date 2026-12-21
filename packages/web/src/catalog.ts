import type { Catalog } from '../../../scripts/planner/catalog-schema.ts'
import type { Lang } from '@clannad/core/language'

const catalogs = new Map<Lang, Catalog>()

export function registerCatalog(lang: Lang, catalog: Catalog) {
  catalogs.set(lang, catalog)
}

export function catalogFor(lang: Lang): Catalog {
  const catalog = catalogs.get(lang)
  if (!catalog) throw new Error('Guide catalog not loaded: ' + lang)
  return catalog
}
