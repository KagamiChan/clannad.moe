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
  const { loadGuideRoute } = await defaultServer.ssrLoadModule('/src/routes/$lang/guide/-guide-page.tsx')
  const { cacheChapter, getCachedChapter, loadChapter } = await defaultServer.ssrLoadModule('/src/chapter-content.ts')
  const { getPresentChapterCallCount, resetPresentChapterCallCount } =
    await defaultServer.ssrLoadModule('/src/presentation.ts')
  const { getComputeLayoutCallCount, resetComputeLayoutCallCount } = await defaultServer.ssrLoadModule('/src/layout.ts')
  const { isNotFound } = await defaultServer.ssrLoadModule('@tanstack/react-router')

  const resetCounts = () => {
    resetPresentChapterCallCount()
    resetComputeLayoutCallCount()
  }
  resetCounts()
  onTestFinished(resetCounts)

  const uncached = await loadGuideRoute('en', 'fuuko', undefined, '', false)
  assert.equal(uncached.section.sectionId, 'fuuko')
  assert.equal(uncached.content, null)
  assert.equal(getCachedChapter('fuuko', 'en'), undefined)
  assert.equal(getPresentChapterCallCount(), 0, 'client loadGuideRoute must not call presentChapter')
  assert.equal(getComputeLayoutCallCount(), 0, 'client loadGuideRoute must not call computeLayout')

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
  const fromCache = await loadGuideRoute('en', 'fuuko', undefined, '', false)
  assert.equal(fromCache.section, sentinelSection)
  assert.equal(fromCache.content, sentinelContent)
  assert.equal(getPresentChapterCallCount(), 0)
  assert.equal(getComputeLayoutCallCount(), 0)

  // Missing chapter still throws TanStack Router notFound().
  await assert.rejects(() => loadGuideRoute('en', 'nonexistent-route', undefined, '', false), isNotFound)

  // On-demand reading mode loadChapter still computes presentation and caches content.
  const loaded = await loadChapter('misae', 'en')
  assert.ok(loaded?.content.nodes.length)
  assert.equal(getPresentChapterCallCount(), 1)
  assert.equal(getComputeLayoutCallCount(), 1)

  // SSR loadGuideRoute still invokes loadChapter and populates both section and content.
  resetCounts()
  const ssrResult = await loadGuideRoute('en', 'kotomi', undefined, '', true)
  assert.equal(ssrResult.section.sectionId, 'kotomi')
  assert.ok(ssrResult.content && ssrResult.content.nodes.length > 0)
  assert.equal(getPresentChapterCallCount(), 1)
  assert.equal(getComputeLayoutCallCount(), 1)
})
