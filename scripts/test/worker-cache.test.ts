import assert from 'node:assert/strict'
import { test } from 'vitest'
import { BLOCKED_CONTENT_SIGNAL, CONTENT_SIGNAL } from '../../packages/web/src/agent-http.ts'
import { SOCIAL_CARD_CACHE_CONTROL } from '../../packages/web/src/social-card-cache.ts'
import {
  DEFAULT_PUBLIC_CACHE_CONTROL,
  buildWorkerCacheKey,
  createWorkerHandler,
  isCacheableResponse,
  isLegacyRedirectPath,
  varyIncludesCookie,
  type WorkerCacheStore,
  type WorkerExecutionContext,
} from '../../packages/web/src/worker-cache.ts'

function makeFakeCache() {
  const store = new Map<string, { method: string; response: Response }>()
  const matchKeys: string[] = []
  const putKeys: string[] = []
  const cache: WorkerCacheStore = {
    async match(request) {
      matchKeys.push(request.url)
      const hit = store.get(request.url)
      return hit ? hit.response.clone() : undefined
    },
    async put(request, response) {
      putKeys.push(request.url)
      store.set(request.url, { method: request.method, response: response.clone() })
    },
  }
  return { cache, store, matchKeys, putKeys }
}

function makeContext() {
  const pending: Promise<unknown>[] = []
  const ctx: WorkerExecutionContext = {
    waitUntil(promise) {
      pending.push(promise)
    },
  }
  return {
    ctx,
    pending,
    async flush() {
      await Promise.all(pending)
    },
  }
}

const notFoundAsset = async () => new Response('Not found', { status: 404 })

test('repeat GET requests to SSR, Markdown, sitemap, and llms.txt hit caches.default and bypass start.fetch', async () => {
  const { cache, matchKeys, putKeys } = makeFakeCache()
  const { ctx, flush } = makeContext()
  const startCalls: string[] = []

  const handler = createWorkerHandler({
    fetchAsset: notFoundAsset,
    getCache: () => cache,
    buildVersion: 'build-sha-1',
    async fetchStart(request) {
      const { pathname } = new URL(request.url)
      startCalls.push(pathname)
      if (pathname === '/sitemap.xml') {
        return new Response('<urlset/>', { headers: { 'Content-Type': 'application/xml; charset=utf-8' } })
      }
      if (pathname === '/llms.txt') {
        return new Response('# clannad.moe', {
          headers: {
            'Content-Type': 'text/plain; charset=utf-8',
            'Content-Signal': CONTENT_SIGNAL,
            'x-markdown-tokens': '4',
          },
        })
      }
      if (pathname.includes('/guide-markdown/')) {
        return new Response('# Nagisa\n', {
          headers: {
            'Content-Type': 'text/markdown; charset=utf-8',
            'Content-Signal': CONTENT_SIGNAL,
            'x-markdown-tokens': '12',
            Link: '<https://clannad.moe/en/guide/nagisa>; rel="canonical"',
          },
        })
      }
      return new Response('<!doctype html><html><body>' + pathname + '</body></html>', {
        headers: {
          'Content-Type': 'text/html; charset=utf-8',
          'Content-Signal': CONTENT_SIGNAL,
          Vary: 'Accept',
        },
      })
    },
  })

  const routes = [
    '/en/',
    '/en/guide/intro',
    '/en/guide/nagisa',
    '/en/guide/after-story',
    '/en/guide-markdown/nagisa',
    '/sitemap.xml',
    '/llms.txt',
  ]

  for (const path of routes) {
    const first = await handler(new Request('https://clannad.moe' + path), ctx)
    await flush()
    assert.equal(first.status, 200, path)
    assert.equal(first.headers.get('cache-control'), DEFAULT_PUBLIC_CACHE_CONTROL, path)
    assert.equal(first.headers.get('x-content-type-options'), 'nosniff', path)
    const firstBody = await first.text()

    const second = await handler(new Request('https://clannad.moe' + path), ctx)
    assert.equal(second.status, 200, path + ' hit')
    assert.equal(second.headers.get('cache-control'), DEFAULT_PUBLIC_CACHE_CONTROL, path + ' hit')
    assert.equal(second.headers.get('x-content-type-options'), 'nosniff', path + ' hit')
    assert.equal(await second.text(), firstBody, path + ' body')
  }

  assert.deepEqual(startCalls, routes)
  assert.equal(putKeys.length, routes.length)
  assert.equal(matchKeys.length, routes.length * 2)
})

test('Accept negotiation stores distinct HTML and Markdown entries with preserved discovery headers', async () => {
  const { cache, putKeys } = makeFakeCache()
  const { ctx, flush } = makeContext()
  let startCalls = 0

  const handler = createWorkerHandler({
    fetchAsset: notFoundAsset,
    getCache: () => cache,
    buildVersion: 'build-sha-1',
    async fetchStart(request) {
      startCalls++
      const accept = request.headers.get('accept') ?? ''
      if (accept.includes('text/markdown')) {
        return new Response('# Nagisa Markdown\n', {
          headers: {
            'Content-Type': 'text/markdown; charset=utf-8',
            Vary: 'Accept',
            Link: '<https://clannad.moe/en/guide/nagisa>; rel="canonical"',
            'Content-Signal': CONTENT_SIGNAL,
            'x-markdown-tokens': '55',
          },
        })
      }
      return new Response('<!doctype html><h1>Nagisa</h1>', {
        headers: {
          'Content-Type': 'text/html; charset=utf-8',
          Vary: 'Accept',
          Link: '<https://clannad.moe/en/guide-markdown/nagisa>; rel="alternate"; type="text/markdown"',
          'Content-Signal': CONTENT_SIGNAL,
        },
      })
    },
  })

  const htmlFirst = await handler(
    new Request('https://clannad.moe/en/guide/nagisa', { headers: { Accept: 'text/html' } }),
    ctx,
  )
  await flush()
  const mdFirst = await handler(
    new Request('https://clannad.moe/en/guide/nagisa', { headers: { Accept: 'text/markdown' } }),
    ctx,
  )
  await flush()

  const htmlSecond = await handler(
    new Request('https://clannad.moe/en/guide/nagisa', { headers: { Accept: 'text/html' } }),
    ctx,
  )
  const mdSecond = await handler(
    new Request('https://clannad.moe/en/guide/nagisa', { headers: { Accept: 'text/markdown' } }),
    ctx,
  )

  assert.equal(startCalls, 2)
  assert.equal(putKeys.length, 2)
  assert.notEqual(putKeys[0], putKeys[1])

  assert.equal(htmlFirst.headers.get('content-type'), 'text/html; charset=utf-8')
  assert.equal(htmlSecond.headers.get('content-type'), 'text/html; charset=utf-8')
  assert.equal(htmlSecond.headers.get('vary'), 'Accept')
  assert.equal(
    htmlSecond.headers.get('link'),
    '<https://clannad.moe/en/guide-markdown/nagisa>; rel="alternate"; type="text/markdown"',
  )
  assert.equal(htmlSecond.headers.get('content-signal'), CONTENT_SIGNAL)
  assert.equal(await htmlSecond.text(), '<!doctype html><h1>Nagisa</h1>')

  assert.equal(mdFirst.headers.get('content-type'), 'text/markdown; charset=utf-8')
  assert.equal(mdSecond.headers.get('content-type'), 'text/markdown; charset=utf-8')
  assert.equal(mdSecond.headers.get('vary'), 'Accept')
  assert.equal(mdSecond.headers.get('link'), '<https://clannad.moe/en/guide/nagisa>; rel="canonical"')
  assert.equal(mdSecond.headers.get('content-signal'), CONTENT_SIGNAL)
  assert.equal(mdSecond.headers.get('x-markdown-tokens'), '55')
  assert.equal(await mdSecond.text(), '# Nagisa Markdown\n')
})

test('guide node query uses a distinct cache key while arbitrary marketing params coalesce', async () => {
  const { cache } = makeFakeCache()
  const { ctx, flush } = makeContext()
  const seenUrls: string[] = []

  const handler = createWorkerHandler({
    fetchAsset: notFoundAsset,
    getCache: () => cache,
    buildVersion: 'build-sha-1',
    async fetchStart(request) {
      seenUrls.push(request.url)
      const node = new URL(request.url).searchParams.get('node') ?? 'none'
      return new Response('node=' + node, {
        headers: { 'Content-Type': 'text/html; charset=utf-8' },
      })
    },
  })

  const base = await handler(new Request('https://clannad.moe/en/guide/nagisa'), ctx)
  await flush()
  const withUtm = await handler(new Request('https://clannad.moe/en/guide/nagisa?utm_source=twitter&fbclid=123'), ctx)
  const withNode = await handler(new Request('https://clannad.moe/en/guide/nagisa?node=nagisa_0450'), ctx)
  await flush()
  const withNodeAndUtm = await handler(
    new Request('https://clannad.moe/en/guide/nagisa?node=nagisa_0450&utm_medium=social'),
    ctx,
  )

  assert.equal(await base.text(), 'node=none')
  assert.equal(await withUtm.text(), 'node=none')
  assert.equal(await withNode.text(), 'node=nagisa_0450')
  assert.equal(await withNodeAndUtm.text(), 'node=nagisa_0450')
  assert.equal(seenUrls.length, 2)
})

test('timeline category query uses distinct cache keys for valid filters while unknown, all, and marketing params coalesce', async () => {
  const { cache } = makeFakeCache()
  const { ctx, flush } = makeContext()
  const seenUrls: string[] = []

  const handler = createWorkerHandler({
    fetchAsset: notFoundAsset,
    getCache: () => cache,
    buildVersion: 'build-sha-1',
    async fetchStart(request) {
      seenUrls.push(request.url)
      const category = new URL(request.url).searchParams.get('category') ?? 'all'
      return new Response('category=' + category, {
        headers: { 'Content-Type': 'text/html; charset=utf-8' },
      })
    },
  })

  const base = await handler(new Request('https://clannad.moe/en/timeline'), ctx)
  await flush()
  const unknown = await handler(new Request('https://clannad.moe/en/timeline?category=unknown'), ctx)
  const explicitAll = await handler(new Request('https://clannad.moe/en/timeline?category=all'), ctx)
  const withUtm = await handler(new Request('https://clannad.moe/en/timeline?utm_source=twitter'), ctx)
  const games = await handler(new Request('https://clannad.moe/en/timeline?category=games'), ctx)
  await flush()
  const gamesWithUtm = await handler(
    new Request('https://clannad.moe/en/timeline?category=games&utm_medium=social'),
    ctx,
  )
  const anime = await handler(new Request('https://clannad.moe/en/timeline?category=anime'), ctx)
  await flush()

  assert.equal(await base.text(), 'category=all')
  assert.equal(await unknown.text(), 'category=all')
  assert.equal(await explicitAll.text(), 'category=all')
  assert.equal(await withUtm.text(), 'category=all')
  assert.equal(await games.text(), 'category=games')
  assert.equal(await gamesWithUtm.text(), 'category=games')
  assert.equal(await anime.text(), 'category=anime')
  assert.equal(seenUrls.length, 3)
})

test('cache keys follow router decoding for quoted and repeated search parameters', () => {
  function key(path: string) {
    const request = buildWorkerCacheKey(new Request('https://clannad.moe' + path), 'build')
    assert.ok(request)
    return request.url
  }

  const timeline = key('/en/timeline')
  const games = key('/en/timeline?category=games')
  assert.notEqual(games, timeline)
  assert.equal(key('/en/timeline?category=%22games%22'), games)
  assert.equal(key('/en/timeline?category=games&category=anime'), timeline)

  const guide = key('/en/guide/nagisa')
  const node = key('/en/guide/nagisa?node=apr14_0010')
  assert.notEqual(node, guide)
  assert.equal(key('/en/guide/nagisa?node=%22apr14_0010%22'), node)
  assert.equal(key('/en/guide/nagisa?node=a&node=b'), guide)
})

test('new __BUILD_SHA__ rotates cache keys automatically without manual purge', async () => {
  const { cache } = makeFakeCache()
  const { ctx, flush } = makeContext()
  let version = 'v1'

  const makeHandler = (buildVersion: string) =>
    createWorkerHandler({
      fetchAsset: notFoundAsset,
      getCache: () => cache,
      buildVersion,
      async fetchStart() {
        return new Response('body-' + version, {
          headers: { 'Content-Type': 'text/html; charset=utf-8' },
        })
      },
    })

  const firstBuild = makeHandler('sha-1111111')
  const first = await firstBuild(new Request('https://clannad.moe/en/guide/nagisa'), ctx)
  await flush()
  assert.equal(await first.text(), 'body-v1')

  version = 'v2'
  const cachedFromFirstBuild = await firstBuild(new Request('https://clannad.moe/en/guide/nagisa'), ctx)
  assert.equal(await cachedFromFirstBuild.text(), 'body-v1')

  const secondBuild = makeHandler('sha-2222222')
  const freshFromSecondBuild = await secondBuild(new Request('https://clannad.moe/en/guide/nagisa'), ctx)
  await flush()
  assert.equal(await freshFromSecondBuild.text(), 'body-v2')
})

test('legacy redirect paths bypass caches.default and preserve private no-store headers', async () => {
  const { cache, matchKeys, putKeys } = makeFakeCache()
  const { ctx, flush } = makeContext()
  let startCalls = 0

  const handler = createWorkerHandler({
    fetchAsset: notFoundAsset,
    getCache: () => cache,
    buildVersion: 'build-sha-1',
    async fetchStart(request) {
      startCalls++
      const { pathname } = new URL(request.url)
      return new Response(null, {
        status: 307,
        headers: {
          Location: '/en' + pathname,
          Vary: 'Cookie, Accept-Language',
          'Cache-Control': 'private, no-store',
        },
      })
    },
  })

  for (const path of ['/', '/about', '/guide/nagisa', '/guide/public/apr-20']) {
    assert.equal(isLegacyRedirectPath(path), true, path)
    const response = await handler(new Request('https://clannad.moe' + path), ctx)
    await flush()
    assert.equal(response.status, 307, path)
    assert.equal(response.headers.get('vary'), 'Cookie, Accept-Language', path)
    assert.equal(response.headers.get('cache-control'), 'private, no-store', path)
  }

  assert.equal(startCalls, 4)
  assert.deepEqual(matchKeys, [])
  assert.deepEqual(putKeys, [])
})

test('responses with Vary: Cookie or non-200 status are never cached or given public Cache-Control', async () => {
  const { cache, putKeys } = makeFakeCache()
  const { ctx, flush } = makeContext()

  const cases: { path: string; response: () => Response }[] = [
    {
      path: '/en/cookie-dependent',
      response: () =>
        new Response('personalized', {
          status: 200,
          headers: { 'Content-Type': 'text/html; charset=utf-8', Vary: 'Accept-Language, Cookie' },
        }),
    },
    {
      path: '/en/missing',
      response: () =>
        new Response('Not found', {
          status: 404,
          headers: { 'Content-Type': 'text/html; charset=utf-8' },
        }),
    },
    {
      path: '/en/error',
      response: () =>
        new Response('Server error', {
          status: 500,
          headers: { 'Content-Type': 'text/plain; charset=utf-8' },
        }),
    },
    {
      path: '/en/guide/public',
      response: () =>
        new Response(null, {
          status: 307,
          headers: { Location: '/en/guide/public/apr-14' },
        }),
    },
  ]

  let index = 0
  const handler = createWorkerHandler({
    fetchAsset: notFoundAsset,
    getCache: () => cache,
    buildVersion: 'build-sha-1',
    async fetchStart() {
      return cases[index++].response()
    },
  })

  for (const item of cases) {
    const res = await handler(new Request('https://clannad.moe' + item.path), ctx)
    await flush()
    assert.equal(res.headers.get('cache-control'), null, item.path)
  }

  assert.deepEqual(putKeys, [])
  assert.equal(varyIncludesCookie('Cookie, Accept-Language'), true)
  assert.equal(varyIncludesCookie('Accept'), false)
  assert.equal(
    isCacheableResponse(new Response('ok', { status: 200, headers: { 'Cache-Control': 'private, no-store' } })),
    false,
  )
})

test('blocked User-Agent always receives 403 even when a cached 200 entry exists', async () => {
  const { cache } = makeFakeCache()
  const { ctx, flush } = makeContext()
  let startCalls = 0

  const handler = createWorkerHandler({
    fetchAsset: notFoundAsset,
    getCache: () => cache,
    buildVersion: 'build-sha-1',
    async fetchStart() {
      startCalls++
      return new Response('<!doctype html><html>OK</html>', {
        headers: { 'Content-Type': 'text/html; charset=utf-8' },
      })
    },
  })

  const warm = await handler(new Request('https://clannad.moe/en/guide/nagisa'), ctx)
  await flush()
  assert.equal(warm.status, 200)
  assert.equal(startCalls, 1)

  const blocked = await handler(
    new Request('https://clannad.moe/en/guide/nagisa', { headers: { 'User-Agent': 'ClaudeBot/1.0' } }),
    ctx,
  )
  assert.equal(blocked.status, 403)
  assert.equal(await blocked.text(), 'Forbidden')
  assert.equal(blocked.headers.get('content-signal'), BLOCKED_CONTENT_SIGNAL)
  assert.equal(blocked.headers.get('x-robots-tag'), 'noindex, noai, noimageai')
  assert.equal(blocked.headers.get('x-content-type-options'), 'nosniff')
  assert.equal(startCalls, 1)
})

test('static assets from env.ASSETS are served first and preserve _headers Cache-Control', async () => {
  const { cache, matchKeys, putKeys } = makeFakeCache()
  const { ctx, flush } = makeContext()
  let startCalls = 0

  const handler = createWorkerHandler({
    getCache: () => cache,
    buildVersion: 'build-sha-1',
    async fetchAsset(request) {
      const { pathname } = new URL(request.url)
      if (pathname === '/sw.js') {
        return new Response('self.addEventListener("fetch", () => {})', {
          headers: { 'Content-Type': 'text/javascript; charset=utf-8', 'Cache-Control': 'no-cache' },
        })
      }
      if (pathname.startsWith('/assets/')) {
        return new Response('console.log(1)', {
          headers: {
            'Content-Type': 'text/javascript; charset=utf-8',
            'Cache-Control': 'public, max-age=31536000, immutable',
          },
        })
      }
      return new Response('Not found', { status: 404 })
    },
    async fetchStart() {
      startCalls++
      return new Response('unexpected')
    },
  })

  const sw = await handler(new Request('https://clannad.moe/sw.js'), ctx)
  const asset = await handler(new Request('https://clannad.moe/assets/app.js'), ctx)
  await flush()

  assert.equal(sw.status, 200)
  assert.equal(sw.headers.get('cache-control'), 'no-cache')
  assert.equal(asset.status, 200)
  assert.equal(asset.headers.get('cache-control'), 'public, max-age=31536000, immutable')
  assert.equal(startCalls, 0)
  assert.deepEqual(matchKeys, [])
  assert.deepEqual(putKeys, [])
})

test('social card routes preserve their existing Cache-Control and bypass cache when query string is present', async () => {
  const { cache } = makeFakeCache()
  const { ctx, flush } = makeContext()
  let startCalls = 0

  const handler = createWorkerHandler({
    fetchAsset: notFoundAsset,
    getCache: () => cache,
    buildVersion: 'build-sha-1',
    async fetchStart(request) {
      startCalls++
      const url = new URL(request.url)
      if (url.search) {
        return new Response(null, {
          status: 308,
          headers: { Location: url.pathname, 'Cache-Control': SOCIAL_CARD_CACHE_CONTROL },
        })
      }
      return new Response(new Uint8Array([0x89, 0x50, 0x4e, 0x47]), {
        headers: { 'Content-Type': 'image/png', 'Cache-Control': SOCIAL_CARD_CACHE_CONTROL },
      })
    },
  })

  const first = await handler(new Request('https://clannad.moe/en/og/home.png'), ctx)
  await flush()
  assert.equal(first.status, 200)
  assert.equal(first.headers.get('cache-control'), SOCIAL_CARD_CACHE_CONTROL)

  const second = await handler(new Request('https://clannad.moe/en/og/home.png'), ctx)
  assert.equal(second.status, 200)
  assert.equal(second.headers.get('cache-control'), SOCIAL_CARD_CACHE_CONTROL)
  assert.equal(startCalls, 1)

  const queryRedirect = await handler(new Request('https://clannad.moe/en/og/home.png?cachebust=1'), ctx)
  assert.equal(queryRedirect.status, 308)
  assert.equal(queryRedirect.headers.get('location'), '/en/og/home.png')
  assert.equal(queryRedirect.headers.get('cache-control'), SOCIAL_CARD_CACHE_CONTROL)
  assert.equal(startCalls, 2)
})

test('HEAD hits cached GET entry without body and HEAD miss does not poison GET cache', async () => {
  const { cache, putKeys } = makeFakeCache()
  const { ctx, flush } = makeContext()
  let startCalls = 0

  const handler = createWorkerHandler({
    fetchAsset: notFoundAsset,
    getCache: () => cache,
    buildVersion: 'build-sha-1',
    async fetchStart(request) {
      startCalls++
      return new Response(request.method === 'HEAD' ? null : '<!doctype html><h1>Intro</h1>', {
        headers: { 'Content-Type': 'text/html; charset=utf-8' },
      })
    },
  })

  const headMiss = await handler(new Request('https://clannad.moe/en/guide/intro', { method: 'HEAD' }), ctx)
  await flush()
  assert.equal(headMiss.status, 200)
  assert.equal(headMiss.headers.get('cache-control'), DEFAULT_PUBLIC_CACHE_CONTROL)
  assert.equal(await headMiss.text(), '')
  assert.deepEqual(putKeys, [])

  const getMiss = await handler(new Request('https://clannad.moe/en/guide/intro'), ctx)
  await flush()
  assert.equal(getMiss.status, 200)
  assert.equal(await getMiss.text(), '<!doctype html><h1>Intro</h1>')
  assert.equal(putKeys.length, 1)

  const headHit = await handler(new Request('https://clannad.moe/en/guide/intro', { method: 'HEAD' }), ctx)
  assert.equal(headHit.status, 200)
  assert.equal(headHit.headers.get('cache-control'), DEFAULT_PUBLIC_CACHE_CONTROL)
  assert.equal(await headHit.text(), '')
  assert.equal(startCalls, 2)
})

test('falls back cleanly to start.fetch when caches.default is absent or throws', async () => {
  const { ctx, flush } = makeContext()
  let startCalls = 0

  const noCacheHandler = createWorkerHandler({
    fetchAsset: notFoundAsset,
    getCache: () => undefined,
    buildVersion: 'build-sha-1',
    async fetchStart() {
      startCalls++
      return new Response('ok', { headers: { 'Content-Type': 'text/html; charset=utf-8' } })
    },
  })

  const res1 = await noCacheHandler(new Request('https://clannad.moe/en/'), ctx)
  assert.equal(res1.status, 200)
  assert.equal(res1.headers.get('cache-control'), DEFAULT_PUBLIC_CACHE_CONTROL)

  const throwingHandler = createWorkerHandler({
    fetchAsset: notFoundAsset,
    getCache: () => ({
      async match() {
        throw new Error('cache match unsupported')
      },
      async put() {
        throw new Error('cache put unsupported')
      },
    }),
    buildVersion: 'build-sha-1',
    async fetchStart() {
      startCalls++
      return new Response('ok-after-error', { headers: { 'Content-Type': 'text/html; charset=utf-8' } })
    },
  })

  const res2 = await throwingHandler(new Request('https://clannad.moe/en/'), ctx)
  await flush()
  assert.equal(res2.status, 200)
  assert.equal(await res2.text(), 'ok-after-error')
  assert.equal(startCalls, 2)
  assert.equal(buildWorkerCacheKey(new Request('https://clannad.moe/en/', { method: 'POST' }), 'sha'), null)
})
