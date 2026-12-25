import type {
  ConditionFormula,
  GraphNode,
  GuidanceRule,
  NeutralSection,
  NodeIndexEntry,
  Section,
} from '@clannad/core/types'
import type { PlannerData } from '@clannad/core/planner-types'
import { isDrawnEdge, type MenuTable } from '@clannad/core/menu-table'
import { classifyDetailNode } from '@clannad/core/node-schema'
import { hydrateNodeIndex, type CompactNodeIndex, type ResumeIndex } from './data-codec'
import type { Lang, LangKey } from './i18n'
import { LANG_KEY, loadCore } from './i18n'
import { reducedParent } from './card-slots'
import { localizeMenus, localizeSection, routeTextResolver, visibleScriptNote, type SteamMenus } from './localize-guide'
import { eventMarks } from './manifest'
import { skipExplanationNodeIds } from './skip-explanation'

export type { SteamMenu, SteamMenus, SteamOutcome } from './localize-guide'
export type { ResumeIndex } from './data-codec'

type LocaleChunk = { values: Record<string, string> }
type MenuAsset = MenuTable & {
  exits: Record<string, string>
  scopeFormulas?: Record<string, ConditionFormula>
}
const sectionLoaders = import.meta.glob<NeutralSection>('../../../data/sections/**/*.json', {
  import: 'default',
})
type SectionLocale = LocaleChunk & {
  references: Record<string, NodeIndexEntry & { parentId?: string; sourceKind: Section['nodes'][number]['sourceKind'] }>
  externalLabels: Section['externalLabels']
  liveMenuIds: string[]
  choiceIds: string[]
  derivedAsides?: Record<string, string[]>
  routeRules?: Record<string, GuidanceRule[]>
}
const sectionLocaleLoaders = import.meta.glob<SectionLocale>('./generated/locales/*/sections/**/*.json', {
  import: 'default',
})
const menuLocaleLoaders = import.meta.glob<LocaleChunk>('../../../data/locales/*/menus.json', { import: 'default' })

// Large generated datasets are served as Vite-hashed static JSON assets under
// /assets/ on the client (parsed natively via response.json()) and imported
// directly as modules during SSR.
const menuModules = import.meta.env.SSR
  ? import.meta.glob<MenuAsset>('./generated/menus.json', { import: 'default' })
  : null
const menuUrls = !import.meta.env.SSR
  ? import.meta.glob<string>('./generated/menus.json', { query: '?url&no-inline', import: 'default', eager: true })
  : null
const nodeIndexModules = import.meta.env.SSR
  ? import.meta.glob<CompactNodeIndex>('./generated/node-index-*.json', { import: 'default' })
  : null
const nodeIndexUrls = !import.meta.env.SSR
  ? import.meta.glob<string>('./generated/node-index-*.json', {
      query: '?url&no-inline',
      import: 'default',
      eager: true,
    })
  : null
const plannerDataModules = import.meta.env.SSR
  ? import.meta.glob<PlannerData>('./generated/planner-data.json', { import: 'default' })
  : null
const plannerDataUrls = !import.meta.env.SSR
  ? import.meta.glob<string>('./generated/planner-data.json', {
      query: '?url&no-inline',
      import: 'default',
      eager: true,
    })
  : null
const resumeIndexModules = import.meta.env.SSR
  ? import.meta.glob<ResumeIndex>('./generated/resume-index-*.json', { import: 'default' })
  : null
const resumeIndexUrls = !import.meta.env.SSR
  ? import.meta.glob<string>('./generated/resume-index-*.json', {
      query: '?url&no-inline',
      import: 'default',
      eager: true,
    })
  : null

const sectionCache = new Map<string, Promise<Section | undefined>>()
const menusCache = new Map<string, Promise<SteamMenus>>()
const nodeIndexCache = new Map<LangKey, Promise<Map<string, NodeIndexEntry>>>()
const plannerDataCache = new Map<string, Promise<PlannerData>>()
const resumeIndexCache = new Map<LangKey, Promise<ResumeIndex>>()

export async function fetchJsonAsset<T>(url: string): Promise<T> {
  const response = await fetch(url)
  if (!response.ok) throw new Error(`Failed to fetch ${url}: ${response.status}`)
  return (await response.json()) as T
}

function loadJsonAsset<T>(
  modules: Record<string, () => Promise<T>> | null,
  urls: Record<string, string> | null,
  key: string,
): Promise<T> {
  if (import.meta.env.SSR) return modules![key]()
  return fetchJsonAsset<T>(urls![key])
}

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
      derivedAsides: locale.derivedAsides,
      routeRules: locale.routeRules,
      lang: LANG_KEY[lang],
      nodeIndex: new Map(Object.entries(locale.references)),
      core,
      routeText: routeTextResolver(core),
      eventMarks,
    })
  })
}

export function loadMenuTable(lang: Lang): Promise<SteamMenus> {
  const key = LANG_KEY[lang]
  return cachedLoad(menusCache, key, async () => {
    const [table, locale, nodeIndex, core] = await Promise.all([
      loadJsonAsset(menuModules, menuUrls, './generated/menus.json'),
      menuLocaleLoaders['../../../data/locales/' + key + '/menus.json'](),
      loadNodeIndex(lang),
      loadCore(lang),
    ])
    return localizeMenus(
      table,
      locale.values,
      nodeIndex,
      table.exits,
      core,
      key,
      table.scopeFormulas ? new Map(Object.entries(table.scopeFormulas)) : undefined,
    )
  })
}

export async function loadSteamMenus(
  { id: nodeId, conditionRef }: Section['nodes'][number],
  lang: Lang,
): Promise<SteamMenus> {
  const table = await loadMenuTable(lang)
  const node = table.nodes[nodeId]
  const choiceParentIds = new Set<string>()
  for (const menu of table.menus) {
    if (menu.role === 'live-choice' && menu.choices.some((choice) => choice.nodeId === nodeId)) {
      choiceParentIds.add(menu.parentId)
    }
  }
  return {
    nodes: node ? { [nodeId]: node } : {},
    menus: table.menus.filter(
      (menu) =>
        menu.parentId === nodeId ||
        menu.parentId === conditionRef?.nodeId ||
        menu.choices.some((choice) => choice.nodeId === nodeId) ||
        (menu.role === 'live-choice' && choiceParentIds.has(menu.parentId)) ||
        (menu.role === 'live-choice' && node?.menuRefs?.includes(menu.scriptMenuId)),
    ),
  }
}

export function loadNodeIndex(lang: Lang): Promise<Map<string, NodeIndexEntry>> {
  const key = LANG_KEY[lang]
  return cachedLoad(nodeIndexCache, key, async () => {
    const compact = await loadJsonAsset(nodeIndexModules, nodeIndexUrls, './generated/node-index-' + key + '.json')
    return hydrateNodeIndex(compact)
  })
}

export function loadPlannerData(): Promise<PlannerData> {
  return cachedLoad(plannerDataCache, 'planner', () =>
    loadJsonAsset(plannerDataModules, plannerDataUrls, './generated/planner-data.json'),
  )
}

export function loadResumeIndex(lang: Lang): Promise<ResumeIndex> {
  const key = LANG_KEY[lang]
  return cachedLoad(resumeIndexCache, key, () =>
    loadJsonAsset(resumeIndexModules, resumeIndexUrls, './generated/resume-index-' + key + '.json'),
  )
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
    for (const seg of [...(menu.variantNoteSegments ?? []), ...(menu.noteSegments ?? [])]) {
      if (seg.kind === 'ref' && seg.ref.kind === 'node') add(seg.ref.nodeId)
    }
  }
  const { scriptNoteSegments } = visibleScriptNote(section, node, steamMenus.nodes[node.id], model.semanticKind)
  for (const seg of scriptNoteSegments ?? []) {
    if (seg.kind === 'ref' && seg.ref.kind === 'node') add(seg.ref.nodeId)
  }

  for (const id of skipExplanationNodeIds(node.id)) add(id)

  const slice: Record<string, NodeIndexEntry> = {}
  for (const id of ids) {
    const entry = index.get(id)
    if (entry) slice[id] = entry
  }
  return slice
}
