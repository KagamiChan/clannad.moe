import { languageFromPrefix, localeSeparator } from '@clannad/core/language'
import { buildOptionAttribution } from '@clannad/core/option-events'
import type { NodeIndexEntry, Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { presentationServer, renderSurface } from '../../packages/web/presentation-test.ts'
import { renderChapterMarkdown } from '../../packages/web/src/chapter-markdown.ts'
import type { ChapterContent } from '../../packages/web/src/chapter-types.ts'
import type { SteamMenus } from '../../packages/web/src/localize-guide.ts'
import type { nodeFacts } from '../../packages/web/src/presentation.ts'
import type { searchLocales } from '../../packages/web/src/search-types.ts'
import { eventMarks, sections } from './guide-fixture.ts'

export const count = (text: string, token: string) => text.split(token).length - 1
export const esc = (s: string) => s.replaceAll('&', '&amp;').replaceAll("'", '&#x27;').replaceAll('"', '&quot;')
export const sliceHtml = (full: string, id: string) => full.split('<li id="' + id + '"')[1].split('<li id="')[0]
export const sliceMd = (md: string, id: string) => md.split('<a id="' + id + '"></a>')[1].split('\n## ')[0]
export const repeatedDate = /(\d{2})日の?\s*\[?4月\1日(?: · |・)|April (\d+)\s*\[?April \2 · /i

type Lang = NonNullable<ReturnType<typeof languageFromPrefix>>
type SurfaceComponent = Parameters<typeof renderSurface<Record<string, unknown>>>[0]
type SkipExplanationFn = NonNullable<Parameters<typeof nodeFacts>[3]>['skipExplanation']

type PlannerDomain = {
  plannerTargets: unknown[]
  completionKeys: (target: unknown) => string[]
  savePointsForGuide: (
    progress: ReadonlySet<string>,
    nodeIndex: ReadonlyMap<string, NodeIndexEntry>,
    lang: Lang,
  ) => unknown
}

export type PresentationMods = {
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
  FlowchartNodeCard: SurfaceComponent
  NodeDetailPanel: SurfaceComponent
  ChapterReading: SurfaceComponent
  CommentBody: SurfaceComponent
  loadUi: (lang: Lang) => Promise<void>
  saveImportNote: (props: { lang: Lang }) => string
  loadPlannerDomain: () => Promise<PlannerDomain>
}

export type ChapterBundle = {
  sectionId: string
  section: Section
  content: ChapterContent
  attribution: ReturnType<typeof buildOptionAttribution>
  full: string
  output: string
  markdown: string
  byId: Map<string, ChapterContent['nodes'][number]>
  cards: Map<string, Section['nodes'][number]>
  drawers: Map<string, string>
}

export type LocaleBundle = {
  key: (typeof searchLocales)[number]
  lang: Lang
  sep: string
  ui: Record<string, string>
  nodeIndex: Map<string, NodeIndexEntry>
  steamMenus: SteamMenus
  chapters: ChapterBundle[]
}

export async function createPresentationFixture() {
  const server = await presentationServer()
  const [http, content, data, skip, card, panel, reading, comment, i18n, progress, domain] = await Promise.all([
    server.ssrLoadModule('/src/chapter-http.server.ts'),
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
    loadChapter: content.loadChapter,
    getCachedChapter: content.getCachedChapter,
    buildChapter: content.buildChapter,
    loadNodeIndex: data.loadNodeIndex,
    loadMenuTable: data.loadMenuTable,
    loadSteamMenus: data.loadSteamMenus,
    sliceNodeIndex: data.sliceNodeIndex,
    skipExplanation: skip.skipExplanation,
    FlowchartNodeCard: card.FlowchartNodeCard,
    NodeDetailPanel: panel.NodeDetailPanel,
    ChapterReading: reading.ChapterReading,
    CommentBody: comment.CommentBody,
    loadUi: i18n.loadUi,
    saveImportNote: progress.saveImportNote,
    loadPlannerDomain: domain.loadPlannerDomain,
  }
  const localeCache = new Map<string, LocaleBundle>()

  async function getLocale(key: (typeof searchLocales)[number], includeDrawers = true): Promise<LocaleBundle> {
    const cacheKey = `${key}:${includeDrawers ? 'full' : 'lite'}`
    const existing = localeCache.get(cacheKey) ?? localeCache.get(`${key}:full`)
    if (existing) return existing
    const lang = languageFromPrefix(key)!
    const sep = localeSeparator(lang)
    const ui = JSON.parse(fs.readFileSync('packages/web/messages/' + lang + '.json', 'utf8'))
    await mods.loadUi(lang)
    const [nodeIndex, steamMenus] = await Promise.all([mods.loadNodeIndex(lang), mods.loadMenuTable(lang)])
    const chapters: ChapterBundle[] = []
    for (const { sectionId } of sections) {
      const { section, content: chapter } = await mods.loadChapter(sectionId, lang)
      const attribution = buildOptionAttribution(section, eventMarks)
      const full = renderSurface(mods.ChapterReading, { chapter, lang, sectionId, open: true })
      assert.equal(mods.getCachedChapter(sectionId, lang), chapter)
      const response = await mods.chapterMarkdown(key, sectionId)
      assert.equal(response.status, 200)
      const output = await response.text()
      const markdown = renderChapterMarkdown(chapter, [])
      const byId = new Map(chapter.nodes.map((entry) => [entry.id, entry]))
      const cards = new Map(section.nodes.map((node) => [node.id, node]))
      const drawers = new Map<string, string>()
      if (includeDrawers) {
        for (const entry of chapter.nodes) {
          drawers.set(
            entry.id,
            renderSurface(mods.NodeDetailPanel, {
              data: section,
              node: cards.get(entry.id)!,
              attribution,
              nodeIndex,
              lang,
              steamMenus,
              chapterHeading: section.title,
            }),
          )
        }
      }
      chapters.push({ sectionId, section, content: chapter, attribution, full, output, markdown, byId, cards, drawers })
    }
    const bundle: LocaleBundle = { key, lang, sep, ui, nodeIndex, steamMenus, chapters }
    localeCache.set(cacheKey, bundle)
    return bundle
  }

  return {
    mods,
    getLocale,
    close: () => server.close(),
  }
}
