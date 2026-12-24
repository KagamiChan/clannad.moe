import assert from 'node:assert/strict'
import { afterAll, beforeAll, onTestFinished, test } from 'vitest'
import { presentationServer } from '../../packages/web/presentation-test.ts'
import type { ChapterContent } from '../../packages/web/src/chapter-types.ts'

let defaultServer: Awaited<ReturnType<typeof presentationServer>>

beforeAll(async () => {
  defaultServer = await presentationServer()
})

afterAll(async () => {
  await defaultServer.close()
})

test('SSR guide loader includes chapter content and slices the node index only for deep links', async () => {
  const { loadGuideRoute } = await defaultServer.ssrLoadModule('/src/routes/$lang/guide/-guide-page.tsx')

  const chapterOnly = await loadGuideRoute('en', 'nagisa', undefined, '')
  assert.ok(chapterOnly.content && chapterOnly.content.nodes.length > 0)
  assert.equal(chapterOnly.nodeIndex, null)

  const deepLink = await loadGuideRoute('en', 'nagisa', undefined, 'nagisa_0010')
  assert.ok(deepLink.content && deepLink.content.nodes.length > 0)
  assert.ok(deepLink.nodeIndex)
  const sliceKeys = Object.keys(deepLink.nodeIndex)
  assert.ok(sliceKeys.includes('nagisa_0010'))
  assert.ok(sliceKeys.length < 50)
})

test('client loadGuideRoute skips presentChapter and reuses cached chapters while SSR populates content', async () => {
  const calls = { presentChapter: 0, computeLayout: 0 }
  const instrumented = { presentation: false, layout: false, clientEnv: false }
  const key = '__clannadLoaderTestCalls'
  ;(globalThis as Record<string, unknown>)[key] = calls
  onTestFinished(() => {
    delete (globalThis as Record<string, unknown>)[key]
  })
  const instrumentPlugin = {
    name: 'test-instrument-presentation',
    transform(code: string, id: string) {
      if (id.endsWith('/packages/web/src/presentation.ts')) {
        const needle = 'const attribution = buildOptionAttribution(section, eventMarks)'
        assert.ok(code.includes(needle))
        instrumented.presentation = true
        return code.replace(needle, `globalThis.${key}.presentChapter++;\n  ${needle}`)
      }
      if (id.endsWith('/packages/web/src/layout.ts')) {
        const needle = 'return prepareLayout(input)(options)'
        assert.ok(code.includes(needle))
        instrumented.layout = true
        return code.replace(needle, `globalThis.${key}.computeLayout++;\n  ${needle}`)
      }
      return null
    },
  }
  const clientEnvPlugin = {
    name: 'test-client-ssr-false',
    enforce: 'pre' as const,
    transform(code: string, id: string) {
      if (id.endsWith('/packages/web/src/routes/$lang/guide/-guide-page.tsx')) {
        assert.ok(code.includes('import.meta.env.SSR'))
        instrumented.clientEnv = true
        return code.replaceAll('import.meta.env.SSR', 'false')
      }
      return null
    },
  }

  const clientServer = await presentationServer([clientEnvPlugin, instrumentPlugin])
  onTestFinished(() => clientServer.close())
  const { loadGuideRoute: loadClientGuideRoute } = await clientServer.ssrLoadModule(
    '/src/routes/$lang/guide/-guide-page.tsx',
  )
  const {
    cacheChapter,
    getCachedChapter,
    loadChapter: loadClientChapter,
  } = await clientServer.ssrLoadModule('/src/chapter-content.ts')
  const { isNotFound } = await clientServer.ssrLoadModule('@tanstack/react-router')

  const uncached = await loadClientGuideRoute('en', 'fuuko', undefined, '')
  assert.equal(instrumented.clientEnv, true)
  assert.equal(instrumented.presentation, true)
  assert.equal(instrumented.layout, true)
  assert.equal(uncached.section.sectionId, 'fuuko')
  assert.equal(uncached.content, null)
  assert.equal(getCachedChapter('fuuko', 'en'), undefined)
  assert.equal(calls.presentChapter, 0, 'client loadGuideRoute must not call presentChapter')
  assert.equal(calls.computeLayout, 0, 'client loadGuideRoute must not call computeLayout')

  // Cached ready entry is reused without invoking presentChapter.
  const sentinelSection = { ...uncached.section }
  const sentinelContent: ChapterContent = {
    lang: 'en',
    sectionId: 'fuuko',
    title: uncached.section.title,
    route: uncached.section.route,
    nodes: [],
  }
  cacheChapter(sentinelSection, sentinelContent)
  const fromCache = await loadClientGuideRoute('en', 'fuuko', undefined, '')
  assert.equal(fromCache.section, sentinelSection)
  assert.equal(fromCache.content, sentinelContent)
  assert.equal(calls.presentChapter, 0)
  assert.equal(calls.computeLayout, 0)

  // Missing chapter still throws TanStack Router notFound().
  await assert.rejects(() => loadClientGuideRoute('en', 'nonexistent-route', undefined, ''), isNotFound)

  // On-demand reading mode loadChapter still computes presentation and caches content.
  const loaded = await loadClientChapter('nagisa', 'en')
  assert.ok(loaded?.content.nodes.length)
  assert.equal(calls.presentChapter, 1)
  assert.equal(calls.computeLayout, 1)

  // SSR loadGuideRoute still invokes loadChapter and populates both section and content.
  const ssrServer = await presentationServer([instrumentPlugin])
  onTestFinished(() => ssrServer.close())
  const { loadGuideRoute: loadSsrGuideRoute } = await ssrServer.ssrLoadModule('/src/routes/$lang/guide/-guide-page.tsx')
  calls.presentChapter = 0
  calls.computeLayout = 0
  const ssrResult = await loadSsrGuideRoute('en', 'fuuko', undefined, '')
  assert.equal(ssrResult.section.sectionId, 'fuuko')
  assert.ok(ssrResult.content && ssrResult.content.nodes.length > 0)
  assert.equal(calls.presentChapter, 1)
  assert.equal(calls.computeLayout, 1)
})
