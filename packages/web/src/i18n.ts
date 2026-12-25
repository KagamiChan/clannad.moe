// UI and domain localisation adapter for the Vite app.
//
// UI chrome is compiled by Paraglide from `packages/web/messages/*.json` into one
// catalog module per locale. A catalog is fetched only for the active language;
// every message is still called with an explicit `{ locale }`, so no render
// depends on a mutable "active locale". Guide text (routes, sections, events)
// stays in the canonical lazy locale chunks under `data/locales`, loaded once
// per language and read synchronously through `coreValue`.
import type * as UiCatalogModule from './paraglide/messages/en.js'

import { registerCatalog } from './catalog'
import { LANG_KEY, type Lang, type LangKey } from '@clannad/core/language'
import type { GraphNode } from '@clannad/core/types'
import type { CardKind } from './node-schema'
export {
  isLang,
  localeParenPair,
  localeParens,
  localeSentenceJoin,
  localeSeparator,
  localeSlash,
  type Lang,
  type LangKey,
} from '@clannad/core/language'

export { LANGS } from '@clannad/core/language'
export const LANGUAGE_LABELS: Record<Lang, string> = {
  'zh-CN': '中文',
  en: 'English',
  ja: '日本語',
}
export { LANG_KEY }

type UiCatalog = typeof UiCatalogModule
type UiCatalogFn = (inputs: unknown) => string

const uiLoaders: Record<Lang, () => Promise<UiCatalog>> = {
  'zh-CN': () => import('./paraglide/messages/zh-CN.js'),
  en: () => import('./paraglide/messages/en.js'),
  ja: () => import('./paraglide/messages/ja.js'),
}

// One catalog promise per locale, mirroring the domain core below. The active
// catalog is loaded before its first render; a failed load is evicted so the
// next language selection can retry it.
const uiResources = new Map<Lang, Promise<UiCatalog>>()
const uiCatalogs = new Map<Lang, UiCatalog>()

export function hasUiCatalog(lang: Lang): boolean {
  return uiCatalogs.has(lang)
}

export function loadUi(lang: Lang): Promise<UiCatalog> {
  const cached = uiResources.get(lang)
  if (cached) return cached
  const promise = Promise.all([uiLoaders[lang](), import(`../../../data/locales/${LANG_KEY[lang]}/catalog.json`)]).then(
    ([catalog, guide]) => {
      registerCatalog(lang, guide.default)
      uiCatalogs.set(lang, catalog)
      return catalog
    },
  )
  uiResources.set(lang, promise)
  promise.catch(() => {
    if (uiResources.get(lang) === promise) uiResources.delete(lang)
  })
  return promise
}

type UiMessages = {
  [K in keyof UiCatalog]: UiCatalog[K] extends (inputs: infer I) => infer R
    ? (inputs: I, options?: { locale?: Lang }) => R
    : never
}

// Compiled message calls stay locale-explicit at every call site. The
// dispatcher resolves the requested catalog by locale, so concurrent renders
// for different loaded locales cannot overwrite one another.
export const m = new Proxy({} as UiMessages, {
  get(_target, key) {
    if (typeof key !== 'string') return undefined
    return (inputs: unknown, options?: { locale?: Lang }) => {
      const lang = options?.locale ?? 'zh-CN'
      const catalog = uiCatalogs.get(lang)
      if (!catalog) throw new Error('UI catalog not loaded: ' + lang)
      return (catalog[key as keyof UiCatalog] as unknown as UiCatalogFn)(inputs)
    }
  },
})

type LocaleCore = {
  schemaVersion: number
  lang: LangKey
  functions?: string[]
  values: Record<string, string>
}

const coreLoaders = import.meta.glob<LocaleCore>('../../../data/locales/*/core.json', {
  import: 'default',
})

// One immutable resource per locale, fetched lazily and shared by every
// component. The cache is keyed by the application locale, not by a mutable
// i18n instance, so concurrent renders for different locales cannot collide.
const coreResources = new Map<Lang, Promise<Readonly<Record<string, string>>>>()
const coreValues = new Map<Lang, Readonly<Record<string, string>>>()

/** Loads (once) the immutable domain core for a locale. */
export function loadCore(lang: Lang): Promise<Readonly<Record<string, string>>> {
  const cached = coreResources.get(lang)
  if (cached) return cached
  const loader = coreLoaders['../../../data/locales/' + LANG_KEY[lang] + '/core.json']
  const promise = (loader ? loader() : Promise.reject(Error('Missing locale core: ' + LANG_KEY[lang]))).then((core) => {
    const values = Object.freeze({ ...core.values })
    coreValues.set(lang, values)
    return values
  })
  coreResources.set(lang, promise)
  promise.catch(() => {
    // Let a later language switch retry a failed fetch.
    if (coreResources.get(lang) === promise) coreResources.delete(lang)
  })
  return promise
}

/** Clears cached domain core entries so tests can verify unloaded-core fallback without a second SSR server. */
export function resetCoreForTest(lang?: Lang): void {
  if (lang) {
    coreResources.delete(lang)
    coreValues.delete(lang)
    return
  }
  coreResources.clear()
  coreValues.clear()
}

/** Domain value lookup (`route.*`, `event.*`, `section.*`). */
export function coreValue(lang: Lang, id: string, fallback = ''): string {
  return coreValues.get(lang)?.[id] ?? fallback
}

export function sectionTitle(lang: Lang, sectionId: string, fallback = sectionId): string {
  return coreValue(lang, 'section.' + sectionId + '.title', fallback)
}

export function routeLabel(lang: Lang, routeId: string): string {
  return coreValue(lang, 'route.' + routeId + '.label', routeId)
}

type UiKindMessage = (inputs: Record<string, never>, options?: { locale?: Lang }) => string

export type CardKindLegendEntry = {
  readonly label: UiKindMessage
  readonly description: UiKindMessage
  readonly positiveEnding?: boolean
}

export type CardKindDefinition = {
  readonly label: UiKindMessage
  readonly surface: string
  readonly iconColor?: string
  readonly legend: readonly CardKindLegendEntry[]
}

// Single exhaustive registry of the 8 live semantic card kinds.
// Static `m.*` references keep every kind message in the compiled catalog.
export const CARD_KIND_REGISTRY: Record<CardKind, CardKindDefinition> = {
  date: {
    label: m.ui_kinds_date,
    surface: 'border-[#1c3d5c] bg-[linear-gradient(135deg,#28547d_0%,#1d3e5e_100%)] text-[#fcfdff]',
    iconColor: 'text-[#f3ca6b] mt-0',
    legend: [{ label: m.ui_kinds_date, description: m.ui_guide_node_date }],
  },
  selection: {
    label: m.ui_detail_menu,
    surface: 'border-[#b5d4ea] [--strip:#256aa8] bg-[#f4f9fe] text-[var(--ink-primary)]',
    iconColor: 'text-[#256aa8]',
    legend: [{ label: m.ui_detail_menu, description: m.ui_guide_node_selection }],
  },
  option: {
    label: m.ui_kinds_option,
    surface: 'border-[#d4e0ea] [--strip:#4a9a70] bg-white text-[var(--ink-primary)]',
    legend: [{ label: m.ui_kinds_option, description: m.ui_guide_node_option }],
  },
  event: {
    label: m.ui_kinds_event,
    surface: 'border-slate-300 bg-slate-50 text-slate-700',
    legend: [{ label: m.ui_kinds_event, description: m.ui_guide_node_event }],
  },
  orb: {
    label: m.ui_kinds_orb,
    surface: 'border-[#e6c373] [--strip:#e3a426] bg-[#fff8e5] text-[#754911]',
    legend: [{ label: m.ui_kinds_orb, description: m.ui_guide_node_orb }],
  },
  condition: {
    label: m.ui_detail_condition,
    surface: 'border-dashed border-[#ddb054] bg-[#fffcf2] text-[var(--ink-primary)]',
    iconColor: 'text-[#c07f18]',
    legend: [{ label: m.ui_detail_condition, description: m.ui_guide_node_condition }],
  },
  condition_branch: {
    label: m.ui_condition_branch_of,
    surface: 'border-[#e4d5b0] bg-[#fcfaf2] text-[#4d4026]',
    iconColor: 'text-[#b88930]',
    legend: [{ label: m.ui_condition_branch_of, description: m.ui_prior_desc }],
  },
  quit: {
    label: m.ui_detail_ending,
    surface: 'border-[#561f2e] [--strip:#eab062] bg-[linear-gradient(135deg,#7c3548_0%,#602535_100%)] text-[#fffafb]',
    iconColor: 'text-[#f2be72]',
    legend: [
      { label: m.ui_positive_ending, description: m.ui_positive_desc, positiveEnding: true },
      { label: m.ui_guide_negative, description: m.ui_guide_node_quit, positiveEnding: false },
    ],
  },
}

export const LEGEND_CARD_KINDS: readonly CardKind[] = Object.keys(CARD_KIND_REGISTRY) as CardKind[]

export const SEARCH_CARD_KINDS: readonly CardKind[] = [
  'selection',
  'option',
  'condition',
  'condition_branch',
  'event',
  'orb',
  'quit',
  'date',
]

export const KIND_MESSAGES = Object.fromEntries(
  LEGEND_CARD_KINDS.map((kind) => [kind, CARD_KIND_REGISTRY[kind].label]),
) as Record<CardKind, UiKindMessage>

/** Node-kind label used by card pills, chapter reading, and the search filter. */
export function kindLabel(lang: Lang, kind: CardKind, endingKind?: GraphNode['endingKind']): string {
  if (kind === 'quit') {
    if (endingKind === 'good' || endingKind === 'true') return m.ui_positive_ending({}, { locale: lang })
    if (endingKind === 'bad') return m.ui_guide_negative({}, { locale: lang })
  }
  return KIND_MESSAGES[kind]({}, { locale: lang })
}
