import type { GraphNode, NeutralSection, NodeIndexEntry, Section } from '@clannad/core/types'
import { isDrawnEdge, type MenuTable } from '@clannad/core/menu-table'
import { classifyDetailNode } from '@clannad/core/node-schema'
import type { Lang, LangKey } from './i18n'
import { LANG_KEY, loadCore } from './i18n'
import { reducedParent } from './card-slots'
import { localizeMenus, localizeSection, routeTextResolver, type SteamMenus } from './localize-guide'
import { skipExplanationNodeIds } from './skip-explanation'

export type { SteamMenu, SteamMenus, SteamOutcome } from './localize-guide'

type LocaleChunk = { values: Record<string, string> }
const sectionLoaders = import.meta.glob<NeutralSection>('../../../data/sections/**/*.json', {
  import: 'default',
})
type SectionLocale = LocaleChunk & {
  references: Record<string, NodeIndexEntry & { parentId?: string; sourceKind: Section['nodes'][number]['sourceKind'] }>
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
const nodeIndexLoaders = import.meta.glob<Record<string, NodeIndexEntry>>('./generated/node-index-*.json', {
  import: 'default',
})
const sectionCache = new Map<string, Promise<Section | undefined>>()
const menusCache = new Map<string, Promise<SteamMenus>>()
const nodeIndexCache = new Map<LangKey, Promise<Map<string, NodeIndexEntry>>>()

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

export function loadNodeIndex(lang: Lang): Promise<Map<string, NodeIndexEntry>> {
  const key = LANG_KEY[lang]
  return cachedLoad(nodeIndexCache, key, async () => {
    const entries = await nodeIndexLoaders['./generated/node-index-' + key + '.json']()
    return new Map(Object.entries(entries))
  })
}

export function sliceNodeIndex(
  section: Section,
  node: GraphNode,
  steamMenus: SteamMenus,
  index: ReadonlyMap<string, NodeIndexEntry>,
): Record<string, NodeIndexEntry> {
  const ids = new Set<string>([node.id])
  const add = (id?: string | null) => {
    if (id) ids.add(id)
  }

  add(node.conditionRef?.nodeId)
  add(node.choiceRef?.nodeId)
  const model = classifyDetailNode(node, section, new Set(section.liveMenuIds))
  if (model.semanticKind === 'condition-branch') {
    add(model.parent.id)
    add(model.source?.nodeId)
  } else if (model.semanticKind === 'choice-option') {
    add(model.parent.id)
  } else if (model.semanticKind === 'event') {
    add(model.context?.id)
    add(model.condition?.id)
  }

  for (const jump of node.jumps) add(jump.target.nodeId)
  add(reducedParent(section, node)?.nodeId)
  for (const edge of section.edges) {
    if (edge.from === node.id && isDrawnEdge(edge)) add(edge.to)
  }

  for (const menu of steamMenus.menus) {
    add(menu.parentId)
    for (const choice of menu.choices) add(choice.nodeId)
    for (const variant of menu.variants ?? []) {
      for (const choice of variant.choices) add(choice.nodeId)
    }
  }

  for (const id of skipExplanationNodeIds(node.id)) add(id)

  const slice: Record<string, NodeIndexEntry> = {}
  for (const id of ids) {
    const entry = index.get(id)
    if (entry) slice[id] = entry
  }
  return slice
}
