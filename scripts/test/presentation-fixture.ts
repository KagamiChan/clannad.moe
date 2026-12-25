import { languageFromPrefix, localeSeparator } from '@clannad/core/language'
import { buildOptionAttribution } from '@clannad/core/option-events'
import type { NodeIndexEntry, Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { presentationServer, renderSurface } from '../../packages/web/presentation-test.ts'
import type { ChapterContent } from '../../packages/web/src/chapter-types.ts'
import type { SteamMenus } from '../../packages/web/src/localize-guide.ts'
import { nodeFacts } from '../../packages/web/src/presentation.ts'
import type { searchLocales } from '../../packages/web/src/search-types.ts'
import { eventMarks } from './guide-fixture.ts'

export const count = (text: string, token: string) => text.split(token).length - 1
export const esc = (s: string) => s.replaceAll('&', '&amp;').replaceAll("'", '&#x27;').replaceAll('"', '&quot;')
export const sliceHtml = (full: string, id: string) => full.split('<li id="' + id + '"')[1].split('<li id="')[0]
export const sliceMd = (md: string, id: string) => md.split('<a id="' + id + '"></a>')[1].split('\n## ')[0]
export const stripUpstreamMd = (card: string, upstream: string) =>
  card.replace(new RegExp(`\\*\\*${upstream.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}\\*\\*\\n\\n[\\s\\S]*?\\n\\n`), '')
export const repeatedDate = /(\d{2})日の?\s*\[?4月\1日(?: · |・)|April (\d+)\s*\[?April \2 · /i

export type LocaleKey = (typeof searchLocales)[number]
type Lang = NonNullable<ReturnType<typeof languageFromPrefix>>
type SurfaceComponent = Parameters<typeof renderSurface<Record<string, unknown>>>[0]
type SkipExplanationFn = NonNullable<Parameters<typeof nodeFacts>[3]>['skipExplanation']

type PlannerDomain = {
  pathPlanner: { requirements: (progress: string[], school?: unknown) => { missing: Map<string, unknown[]> } }
  plannerData: { savePoints: Array<{ menu: string }> }
  plannerTargets: Array<{ id: string; routes?: Array<Array<{ kind: string; matches?: boolean; flag?: number }>> }>
  completionKeys: (target: unknown) => string[]
  clearLabelTarget: (flag: number, target: unknown) => string
  clearRequirementLabel: (flag: number, lang: Lang, title: (id: string) => string, target?: unknown) => string
  savePointsForGuide: (
    progress: ReadonlySet<string>,
    nodeIndex: ReadonlyMap<string, NodeIndexEntry>,
    lang: Lang,
  ) => Map<string, { missing: string[] }>
}

type HeadResult = {
  meta?: Array<Record<string, string>>
  scripts?: Array<{ children?: string }>
}

export type PresentationMods = {
  chapterMarkdown: (prefix: string, id: string) => Promise<Response>
  negotiateChapter: (
    request: Request,
    params: { lang: string; route: string; page?: string },
  ) => Promise<Response> | undefined
  editorialHead: (page: 'home' | 'buy') => (ctx: { match: { context: { lang: Lang } } }) => HeadResult
  chapterHead: (ctx: { loaderData: { lang: Lang; section: Section } }) => HeadResult
  introHead: (ctx: { match: { context: { lang: Lang } } }) => HeadResult
  loadChapter: (id: string, lang: Lang) => Promise<{ section: Section; content: ChapterContent }>
  getCachedChapter: (id: string, lang: Lang) => ChapterContent | undefined
  buildChapter: (
    section: Section,
    reading: Section['nodes'],
    attribution: ReturnType<typeof buildOptionAttribution>,
    lang: Lang,
    steamMenus: SteamMenus,
    nodeIndex: ReadonlyMap<string, NodeIndexEntry>,
    savePoints?: unknown,
  ) => ChapterContent
  loadNodeIndex: (lang: Lang) => Promise<Map<string, NodeIndexEntry>>
  loadMenuTable: (lang: Lang) => Promise<SteamMenus>
  loadSteamMenus: (node: Section['nodes'][number], lang: Lang) => Promise<SteamMenus>
  sliceNodeIndex: (
    section: Section,
    node: Section['nodes'][number],
    steamMenus: SteamMenus,
    nodeIndex: ReadonlyMap<string, NodeIndexEntry>,
  ) => Record<string, NodeIndexEntry>
  skipExplanation: SkipExplanationFn
  DangoSvg: SurfaceComponent
  EventBadge: SurfaceComponent
  FlowchartNodeCard: SurfaceComponent
  NodeDetailPanel: SurfaceComponent
  ChapterReading: SurfaceComponent
  CommentBody: SurfaceComponent
  loadUi: (lang: Lang) => Promise<void>
  loadCore: (lang: Lang) => Promise<Readonly<Record<string, string>>>
  resetCoreForTest: (lang?: Lang) => void
  m: Record<string, (inputs: Record<string, unknown>, options?: { locale?: Lang }) => string>
  routeLabel: (lang: Lang, routeId: string) => string
  saveImportNote: (props: { lang: Lang }) => string
  loadPlannerDomain: () => Promise<PlannerDomain>
}

export type ChapterEntry = {
  sectionId: string
  section: Section
  content: ChapterContent
  attribution: ReturnType<typeof buildOptionAttribution>
  byId: Map<string, ChapterContent['nodes'][number]>
  cards: Map<string, Section['nodes'][number]>
}

export type LocaleData = {
  key: LocaleKey
  lang: Lang
  sep: string
  ui: Record<string, string>
  nodeIndex: Map<string, NodeIndexEntry>
  steamMenus: SteamMenus
}

export type PresentationFixture = {
  mods: PresentationMods
  getUi: (key: LocaleKey) => Promise<{ lang: Lang; sep: string; ui: Record<string, string> }>
  getLocaleData: (key: LocaleKey) => Promise<LocaleData>
  getChapter: (key: LocaleKey, sectionId: string) => Promise<ChapterEntry>
  getReadingHtml: (key: LocaleKey, sectionId: string) => Promise<string>
  getMarkdownHttp: (key: LocaleKey, sectionId: string) => Promise<string>
  getDrawerHtml: (key: LocaleKey, sectionId: string, nodeId: string) => Promise<string>
  getNodeFacts: (key: LocaleKey, sectionId: string, nodeId: string) => Promise<ReturnType<typeof nodeFacts>>
  close: () => Promise<void>
}

export async function createPresentationFixture(): Promise<PresentationFixture> {
  const server = await presentationServer()
  const [http, seo, brand, content, data, skip, card, panel, reading, comment, i18n, progress, domain] =
    await Promise.all([
      server.ssrLoadModule('/src/chapter-http.server.ts'),
      server.ssrLoadModule('/src/seo.ts'),
      server.ssrLoadModule('/src/brand.tsx'),
      server.ssrLoadModule('/src/chapter-content.ts'),
      server.ssrLoadModule('/src/data.ts'),
      server.ssrLoadModule('/src/skip-explanation.ts'),
      server.ssrLoadModule('/src/flowchart-node-card.tsx'),
      server.ssrLoadModule('/src/node-detail-panel.tsx'),
      server.ssrLoadModule('/src/chapter-reading.tsx'),
      server.ssrLoadModule('/src/comment-body.tsx'),
      server.ssrLoadModule('/src/i18n.ts'),
      server.ssrLoadModule('/src/progress-panel.tsx'),
      server.ssrLoadModule('/src/planner-domain.ts'),
    ])
  const mods: PresentationMods = {
    chapterMarkdown: http.chapterMarkdown,
    negotiateChapter: http.negotiateChapter,
    editorialHead: seo.editorialHead,
    chapterHead: seo.chapterHead,
    introHead: seo.introHead,
    loadChapter: content.loadChapter,
    getCachedChapter: content.getCachedChapter,
    buildChapter: content.buildChapter,
    loadNodeIndex: data.loadNodeIndex,
    loadMenuTable: data.loadMenuTable,
    loadSteamMenus: data.loadSteamMenus,
    sliceNodeIndex: data.sliceNodeIndex,
    skipExplanation: skip.skipExplanation,
    DangoSvg: brand.DangoSvg,
    EventBadge: card.EventBadge,
    FlowchartNodeCard: card.FlowchartNodeCard,
    NodeDetailPanel: panel.NodeDetailPanel,
    ChapterReading: reading.ChapterReading,
    CommentBody: comment.CommentBody,
    loadUi: i18n.loadUi,
    loadCore: i18n.loadCore,
    resetCoreForTest: i18n.resetCoreForTest,
    m: i18n.m,
    routeLabel: i18n.routeLabel,
    saveImportNote: progress.saveImportNote,
    loadPlannerDomain: domain.loadPlannerDomain,
  }

  const uiCache = new Map<LocaleKey, Promise<{ lang: Lang; sep: string; ui: Record<string, string> }>>()
  const localeDataCache = new Map<LocaleKey, Promise<LocaleData>>()
  const chapterCache = new Map<string, Promise<ChapterEntry>>()
  const readingCache = new Map<string, Promise<string>>()
  const markdownCache = new Map<string, Promise<string>>()
  const drawerCache = new Map<string, Promise<string>>()
  const factsCache = new Map<string, Promise<ReturnType<typeof nodeFacts>>>()

  function getUi(key: LocaleKey) {
    let entry = uiCache.get(key)
    if (!entry) {
      entry = (async () => {
        const lang = languageFromPrefix(key)!
        const sep = localeSeparator(lang)
        const ui = JSON.parse(fs.readFileSync('packages/web/messages/' + lang + '.json', 'utf8'))
        await mods.loadUi(lang)
        return { lang, sep, ui }
      })()
      uiCache.set(key, entry)
    }
    return entry
  }

  function getLocaleData(key: LocaleKey) {
    let entry = localeDataCache.get(key)
    if (!entry) {
      entry = (async () => {
        const { lang, sep, ui } = await getUi(key)
        const [nodeIndex, steamMenus] = await Promise.all([mods.loadNodeIndex(lang), mods.loadMenuTable(lang)])
        return { key, lang, sep, ui, nodeIndex, steamMenus }
      })()
      localeDataCache.set(key, entry)
    }
    return entry
  }

  function getChapter(key: LocaleKey, sectionId: string) {
    const cacheKey = `${key}:${sectionId}`
    let entry = chapterCache.get(cacheKey)
    if (!entry) {
      entry = (async () => {
        const { lang } = await getUi(key)
        const { section, content: chapter } = await mods.loadChapter(sectionId, lang)
        assert.equal(mods.getCachedChapter(sectionId, lang), chapter)
        const attribution = buildOptionAttribution(section, eventMarks)
        const byId = new Map(chapter.nodes.map((node) => [node.id, node]))
        const cards = new Map(section.nodes.map((node) => [node.id, node]))
        return { sectionId, section, content: chapter, attribution, byId, cards }
      })()
      chapterCache.set(cacheKey, entry)
    }
    return entry
  }

  function getReadingHtml(key: LocaleKey, sectionId: string) {
    const cacheKey = `${key}:${sectionId}`
    let entry = readingCache.get(cacheKey)
    if (!entry) {
      entry = (async () => {
        const [{ lang }, chapter] = await Promise.all([getUi(key), getChapter(key, sectionId)])
        return renderSurface(mods.ChapterReading, { chapter: chapter.content, lang, sectionId, open: true })
      })()
      readingCache.set(cacheKey, entry)
    }
    return entry
  }

  function getMarkdownHttp(key: LocaleKey, sectionId: string) {
    const cacheKey = `${key}:${sectionId}`
    let entry = markdownCache.get(cacheKey)
    if (!entry) {
      entry = (async () => {
        await getUi(key)
        const response = await mods.chapterMarkdown(key, sectionId)
        assert.equal(response.status, 200)
        return response.text()
      })()
      markdownCache.set(cacheKey, entry)
    }
    return entry
  }

  function getDrawerHtml(key: LocaleKey, sectionId: string, nodeId: string) {
    const cacheKey = `${key}:${sectionId}:${nodeId}`
    let entry = drawerCache.get(cacheKey)
    if (!entry) {
      entry = (async () => {
        const [{ lang, nodeIndex, steamMenus }, chapter] = await Promise.all([
          getLocaleData(key),
          getChapter(key, sectionId),
        ])
        return renderSurface(mods.NodeDetailPanel, {
          data: chapter.section,
          node: chapter.cards.get(nodeId)!,
          attribution: chapter.attribution,
          nodeIndex,
          lang,
          steamMenus,
          chapterHeading: chapter.section.title,
        })
      })()
      drawerCache.set(cacheKey, entry)
    }
    return entry
  }

  function getNodeFacts(key: LocaleKey, sectionId: string, nodeId: string) {
    const cacheKey = `${key}:${sectionId}:${nodeId}`
    let entry = factsCache.get(cacheKey)
    if (!entry) {
      entry = (async () => {
        const [{ lang, nodeIndex, steamMenus }, chapter] = await Promise.all([
          getLocaleData(key),
          getChapter(key, sectionId),
        ])
        return nodeFacts(chapter.section, chapter.cards.get(nodeId)!, lang, {
          attribution: chapter.attribution,
          steamMenus,
          nodeIndex,
          skipExplanation: mods.skipExplanation,
        })
      })()
      factsCache.set(cacheKey, entry)
    }
    return entry
  }

  return {
    mods,
    getUi,
    getLocaleData,
    getChapter,
    getReadingHtml,
    getMarkdownHttp,
    getDrawerHtml,
    getNodeFacts,
    close: () => server.close(),
  }
}

let sharedFixturePromise: Promise<PresentationFixture> | undefined
let teardownRegistered = false

export function getSharedPresentationFixture(): Promise<PresentationFixture> {
  if (!sharedFixturePromise) {
    sharedFixturePromise = createPresentationFixture()
    if (!teardownRegistered) {
      teardownRegistered = true
      process.once('beforeExit', () => {
        const current = sharedFixturePromise
        sharedFixturePromise = undefined
        if (current) void current.then((fixture) => fixture.close())
      })
    }
  }
  return sharedFixturePromise
}
