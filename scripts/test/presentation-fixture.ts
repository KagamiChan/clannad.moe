import { languageFromPrefix, localeSeparator } from '@clannad/core/language'
import { buildOptionAttribution } from '@clannad/core/option-events'
import type { NodeIndexEntry, Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { presentationServer, renderSurface } from '../../packages/web/presentation-test.ts'
import type { ChapterContent } from '../../packages/web/src/chapter-types.ts'
import type { ActiveSavePoints } from '../../packages/web/src/save-points.ts'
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

type LocaleKey = (typeof searchLocales)[number]
type Lang = NonNullable<ReturnType<typeof languageFromPrefix>>
type SurfaceComponent = Parameters<typeof renderSurface<Record<string, unknown>>>[0]
type SkipExplanationFn = NonNullable<Parameters<typeof nodeFacts>[3]>['skipExplanation']

type PlannerDomain = {
  pathPlanner: { requirements: (progress: string[], school?: unknown) => { missing: Map<string, unknown[]> } }
  plannerData: { savePoints: Array<{ menu: string }> }
  plannerTargets: Array<{ id: string }>
  schoolOrder: number[]
  completionKeys: (target: unknown) => string[]
  clearRequirementLabel: (flag: number, lang: Lang, title: (id: string) => string, target?: unknown) => string
  buildActivePlan: (
    id: string,
    progress: string[],
    history: { school?: Record<string, string | null> },
    replay: boolean,
  ) => { recovery: () => { nextOrb?: { id: string } } } | undefined
  savePointsForGuide: (
    progress: ReadonlySet<string>,
    nodeIndex: ReadonlyMap<string, NodeIndexEntry>,
    lang: Lang,
  ) => ActiveSavePoints
}

type PresentationMods = {
  negotiateChapter: (request: Request, params: { lang: string; route: string }) => Promise<Response> | undefined
  DangoSvg: SurfaceComponent
  m: Record<string, (inputs: Record<string, number>, options: { locale: Lang }) => string>
  chapterMarkdown: (prefix: string, id: string) => Promise<Response>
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
  EventBadge: SurfaceComponent
  FlowchartNodeCard: SurfaceComponent
  NodeDetailPanel: SurfaceComponent
  ChapterReading: SurfaceComponent
  CommentBody: SurfaceComponent
  loadUi: (lang: Lang) => Promise<void>
  loadCore: (lang: Lang) => Promise<Readonly<Record<string, string>>>
  resetCoreForTest: (lang?: Lang) => void
  loadPlannerDomain: () => Promise<PlannerDomain>
}

type ChapterEntry = {
  section: Section
  content: ChapterContent
  attribution: ReturnType<typeof buildOptionAttribution>
  byId: Map<string, ChapterContent['nodes'][number]>
  cards: Map<string, Section['nodes'][number]>
}

type LocaleData = {
  lang: Lang
  sep: string
  ui: Record<string, string>
  nodeIndex: Map<string, NodeIndexEntry>
  steamMenus: SteamMenus
}

type PresentationFixture = {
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

async function createPresentationFixture(): Promise<PresentationFixture> {
  const server = await presentationServer()
  const [http, brand, content, data, skip, card, panel, reading, comment, i18n, domain] = await Promise.all([
    server.ssrLoadModule('/src/chapter-http.server.ts'),
    server.ssrLoadModule('/src/brand.tsx'),
    server.ssrLoadModule('/src/chapter-content.ts'),
    server.ssrLoadModule('/src/data.ts'),
    server.ssrLoadModule('/src/skip-explanation.ts'),
    server.ssrLoadModule('/src/flowchart-node-card.tsx'),
    server.ssrLoadModule('/src/node-detail-panel.tsx'),
    server.ssrLoadModule('/src/chapter-reading.tsx'),
    server.ssrLoadModule('/src/comment-body.tsx'),
    server.ssrLoadModule('/src/i18n.ts'),
    server.ssrLoadModule('/src/planner-domain.ts'),
  ])
  const mods: PresentationMods = {
    negotiateChapter: http.negotiateChapter,
    DangoSvg: brand.DangoSvg,
    m: i18n.m,
    chapterMarkdown: http.chapterMarkdown,
    loadChapter: content.loadChapter,
    getCachedChapter: content.getCachedChapter,
    buildChapter: content.buildChapter,
    loadNodeIndex: data.loadNodeIndex,
    loadMenuTable: data.loadMenuTable,
    loadSteamMenus: data.loadSteamMenus,
    sliceNodeIndex: data.sliceNodeIndex,
    skipExplanation: skip.skipExplanation,
    EventBadge: card.EventBadge,
    FlowchartNodeCard: card.FlowchartNodeCard,
    NodeDetailPanel: panel.NodeDetailPanel,
    ChapterReading: reading.ChapterReading,
    CommentBody: comment.CommentBody,
    loadUi: i18n.loadUi,
    loadCore: i18n.loadCore,
    resetCoreForTest: i18n.resetCoreForTest,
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
        return { lang, sep, ui, nodeIndex, steamMenus }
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
        return { section, content: chapter, attribution, byId, cards }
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
