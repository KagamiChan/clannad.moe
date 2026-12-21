import type { MenuTable } from '@clannad/core/menu-table'
import type { NeutralSection, Section } from '@clannad/core/types'
import type { Lang, LangKey } from './i18n'
import { LANG_KEY, loadCore } from './i18n'
import { localizeMenus, localizeSection, routeTextResolver, type SteamMenus } from './localize-guide'

export type { SteamMenu, SteamMenus, SteamOutcome } from './localize-guide'

type LocaleChunk = { values: Record<string, string> }
const sectionLoaders = import.meta.glob<NeutralSection>('../../../data/sections/**/*.json', {
  import: 'default',
})
type SectionLocale = LocaleChunk & {
  references: Record<
    string,
    { sectionId: string; text: string; parentId?: string; sourceKind: Section['nodes'][number]['sourceKind'] }
  >
  externalLabels: Section['externalLabels']
  liveMenuIds: string[]
  choiceIds: string[]
}
const sectionLocaleLoaders = import.meta.glob<SectionLocale>('./generated/locales/*/sections/**/*.json', {
  import: 'default',
})
const menuLoaders = import.meta.glob<MenuTable & { exits: Record<string, string> }>('./generated/menus.json', {
  import: 'default',
})
const menuLocaleLoaders = import.meta.glob<LocaleChunk>('../../../data/locales/*/menus.json', { import: 'default' })
const nodeIndexLoaders = {
  zh: () => import('./generated/node-index-zh.json'),
  en: () => import('./generated/node-index-en.json'),
  ja: () => import('./generated/node-index-ja.json'),
}
const sectionCache = new Map<string, Promise<Section | undefined>>()
const menusCache = new Map<string, Promise<SteamMenus>>()
const nodeIndexCache = new Map<LangKey, Promise<Map<string, { sectionId: string; text: string }>>>()

/**
 * Deduplicate an in-flight load but never memoise a failure. A transient
 * network/parse error evicts its promise so the next navigation or render can
 * retry the same key.
 */
export function cachedLoad<K, V>(cache: Map<K, Promise<V>>, key: K, load: () => Promise<V> | V): Promise<V> {
  const cached = cache.get(key)
  if (cached) return cached
  const promise = Promise.resolve().then(load)
  cache.set(key, promise)
  promise.catch(() => {
    if (cache.get(key) === promise) cache.delete(key)
  })
  return promise
}

function keyFor(sectionId: string): string | undefined {
  const key = '../../../data/sections/' + sectionId + '.json'
  return sectionLoaders[key] ? key : undefined
}
function localeKey(lang: Lang, sectionId: string): string {
  return './generated/locales/' + LANG_KEY[lang] + '/sections/' + sectionId + '.json'
}

export function loadSection(sectionId: string, lang: Lang): Promise<Section | undefined> {
  const cacheKey = LANG_KEY[lang] + ':' + sectionId
  const key = keyFor(sectionId)
  const localeLoader = sectionLocaleLoaders[localeKey(lang, sectionId)]
  if (!key || !localeLoader) return Promise.resolve(undefined)
  return cachedLoad(sectionCache, cacheKey, async () => {
    const [section, locale, core] = await Promise.all([sectionLoaders[key](), localeLoader(), loadCore(lang)])
    return localizeSection({ ...section, externalLabels: locale.externalLabels }, locale.values, {
      liveMenuIds: locale.liveMenuIds,
      choices: new Set(locale.choiceIds),
      lang: LANG_KEY[lang],
      nodeIndex: new Map(Object.entries(locale.references)),
      core,
      routeText: routeTextResolver(core),
    })
  })
}

export function loadMenuTable(lang: Lang): Promise<SteamMenus> {
  const key = LANG_KEY[lang]
  return cachedLoad(menusCache, key, async () => {
    const [table, locale, nodeIndex] = await Promise.all([
      menuLoaders['./generated/menus.json'](),
      menuLocaleLoaders['../../../data/locales/' + key + '/menus.json'](),
      loadNodeIndex(lang),
    ])
    return localizeMenus(table, locale.values, nodeIndex, table.exits)
  })
}

export async function loadSteamMenus(
  { id: nodeId, conditionRef }: Section['nodes'][number],
  lang: Lang,
): Promise<SteamMenus> {
  const table = await loadMenuTable(lang)
  const node = table.nodes[nodeId]
  return {
    nodes: node ? { [nodeId]: node } : {},
    menus: table.menus.filter(
      (menu) =>
        menu.parentId === nodeId ||
        menu.parentId === conditionRef?.nodeId ||
        menu.choices.some((choice) => choice.nodeId === nodeId) ||
        (menu.role === 'live-choice' && node?.menuRefs?.includes(menu.scriptMenuId)),
    ),
  }
}

export function loadNodeIndex(lang: Lang): Promise<Map<string, { sectionId: string; text: string }>> {
  const key = LANG_KEY[lang]
  return cachedLoad(nodeIndexCache, key, async () => {
    const { default: entries } = await nodeIndexLoaders[key]()
    return new Map(Object.entries(entries))
  })
}
