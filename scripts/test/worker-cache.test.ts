import assert from 'node:assert/strict'
import { test } from 'vitest'
import { BLOCKED_CONTENT_SIGNAL } from '../../packages/web/src/agent-http.ts'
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
import { makeFakeCache } from './fake-cache.ts'

const notFoundAsset = async () => new Response('Not found', { status: 404 })

function makeHarness(
  fetchStart: (request: Request) => Promise<Response> | Response,
  options: {
    cache?: WorkerCacheStore
    fetchAsset?: (request: Request) => Promise<Response> | Response
    buildVersion?: string
  } = {},
) {
  const fake = makeFakeCache()
  const pending: Promise<unknown>[] = []
  const ctx: WorkerExecutionContext = { waitUntil: (promise) => void pending.push(promise) }
  const handler = createWorkerHandler({
    fetchAsset: options.fetchAsset ?? notFoundAsset,
    getCache: () => ('cache' in options ? options.cache : fake.cache),
    buildVersion: options.buildVersion ?? 'build-sha-1',
    fetchStart,
  })
  return { ...fake, ctx, flush: () => Promise.all(pending), handler }
}

const req = (path: string, init?: RequestInit) => new Request('https://clannad.moe' + path, init)

test('repeat GET requests hit caches.default, bypass fetchStart, and add default public headers', async () => {
  const startCalls: string[] = []
  const { matchKeys, putKeys, ctx, flush, handler } = makeHarness((request) => {
    const { pathname } = new URL(request.url)
    startCalls.push(pathname)
    return new Response('body:' + pathname, { headers: { 'Content-Type': 'text/html; charset=utf-8' } })
  })

  const routes = ['/en/', '/en/guide/nagisa', '/en/guide-markdown/nagisa', '/sitemap.xml', '/llms.txt']
  for (const path of routes) {
    const first = await handler(req(path), ctx)
    await flush()
    assert.equal(first.status, 200, path)
    assert.equal(first.headers.get('cache-control'), DEFAULT_PUBLIC_CACHE_CONTROL, path)
    assert.equal(first.headers.get('x-content-type-options'), 'nosniff', path)

    const second = await handler(req(path), ctx)
    assert.equal(second.status, 200, path + ' hit')
    assert.equal(await second.text(), await first.text(), path + ' body')
  }
  assert.deepEqual(startCalls, routes)
  assert.equal(putKeys.length, routes.length)
  assert.equal(matchKeys.length, routes.length * 2)
})

test('Accept negotiation stores distinct HTML and Markdown cache entries', async () => {
  let startCalls = 0
  const { putKeys, ctx, flush, handler } = makeHarness((request) => {
    startCalls++
    const isMd = (request.headers.get('accept') ?? '').includes('text/markdown')
    return new Response(isMd ? '# Nagisa\n' : '<h1>Nagisa</h1>')
  })

  await handler(req('/en/guide/nagisa', { headers: { Accept: 'text/html' } }), ctx)
  await flush()
  await handler(req('/en/guide/nagisa', { headers: { Accept: 'text/markdown' } }), ctx)
  await flush()

  const htmlHit = await handler(req('/en/guide/nagisa', { headers: { Accept: 'text/html' } }), ctx)
  const mdHit = await handler(req('/en/guide/nagisa', { headers: { Accept: 'text/markdown' } }), ctx)
  assert.equal(startCalls, 2)
  assert.equal(putKeys.length, 2)
  assert.notEqual(putKeys[0], putKeys[1])
  assert.equal(await htmlHit.text(), '<h1>Nagisa</h1>')
  assert.equal(await mdHit.text(), '# Nagisa\n')
})

test('buildWorkerCacheKey coalesces noise params while keeping valid guide/timeline filters distinct', async () => {
  const key = (path: string) => {
    const k = buildWorkerCacheKey(req(path), 'build')
    assert.ok(k)
    return k.url
  }

  const timeline = key('/en/timeline')
  const games = key('/en/timeline?category=games')
  assert.notEqual(games, timeline)
  assert.notEqual(key('/en/timeline?category=anime'), games)
  for (const p of [
    '/en/timeline?category=unknown',
    '/en/timeline?category=all',
    '/en/timeline?utm_source=twitter',
    '/en/timeline?category=games&category=anime',
  ])
    assert.equal(key(p), timeline)
  assert.equal(key('/en/timeline?category=games&utm_medium=social'), games)
  assert.equal(key('/en/timeline?category=%22games%22'), games)

  const guide = key('/en/guide/nagisa')
  const node = key('/en/guide/nagisa?node=apr14_0010')
  assert.notEqual(node, guide)
  assert.equal(key('/en/guide/nagisa?utm_source=twitter&fbclid=123'), guide)
  assert.equal(key('/en/guide/nagisa?node=apr14_0010&utm_medium=social'), node)
  assert.equal(key('/en/guide/nagisa?node=%22apr14_0010%22'), node)
  assert.equal(key('/en/guide/nagisa?node=a&node=b'), guide)

  const seenUrls: string[] = []
  const { ctx, flush, handler } = makeHarness((request) => {
    seenUrls.push(request.url)
    return new Response('node=' + (new URL(request.url).searchParams.get('node') ?? 'none'))
  })
  const base = await handler(req('/en/guide/nagisa'), ctx)
  await flush()
  const coalesced = await handler(req('/en/guide/nagisa?utm_source=twitter'), ctx)
  const focused = await handler(req('/en/guide/nagisa?node=nagisa_0450'), ctx)
  await flush()
  assert.equal(await base.text(), 'node=none')
  assert.equal(await coalesced.text(), 'node=none')
  assert.equal(await focused.text(), 'node=nagisa_0450')
  assert.equal(seenUrls.length, 2)
})

test('new __BUILD_SHA__ rotates cache keys automatically without manual purge', async () => {
  const { cache } = makeFakeCache()
  let version = 'v1'
  const first = makeHarness(() => new Response('body-' + version), { cache, buildVersion: 'sha-1111111' })
  const second = makeHarness(() => new Response('body-' + version), { cache, buildVersion: 'sha-2222222' })
  assert.equal(await (await first.handler(req('/en/guide/nagisa'), first.ctx)).text(), 'body-v1')
  await first.flush()
  version = 'v2'
  assert.equal(await (await first.handler(req('/en/guide/nagisa'), first.ctx)).text(), 'body-v1')
  assert.equal(await (await second.handler(req('/en/guide/nagisa'), second.ctx)).text(), 'body-v2')
})

test('Vary: Cookie, non-200 responses, and private/no-store responses are never cached', async () => {
  const cases = [
    ['/en/cookie', () => new Response('ok', { status: 200, headers: { Vary: 'Accept-Language, Cookie' } })],
    ['/en/missing', () => new Response('Not found', { status: 404 })],
    ['/en/error', () => new Response('Server error', { status: 500 })],
    ['/en/guide/public', () => new Response(null, { status: 307, headers: { Location: '/en/guide/public/apr-14' } })],
  ] as const
  let i = 0
  const { putKeys, ctx, flush, handler } = makeHarness(() => cases[i++][1]())

  for (const [path] of cases) {
    const res = await handler(req(path), ctx)
    await flush()
    assert.equal(res.headers.get('cache-control'), null, path)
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
  let startCalls = 0
  const { ctx, flush, handler } = makeHarness(() => {
    startCalls++
    return new Response('<html>OK</html>')
  })
  assert.equal((await handler(req('/en/guide/nagisa'), ctx)).status, 200)
  await flush()

  const blocked = await handler(req('/en/guide/nagisa', { headers: { 'User-Agent': 'ClaudeBot/1.0' } }), ctx)
  assert.equal(blocked.status, 403)
  assert.equal(await blocked.text(), 'Forbidden')
  assert.equal(blocked.headers.get('content-signal'), BLOCKED_CONTENT_SIGNAL)
  assert.equal(blocked.headers.get('x-robots-tag'), 'noindex, noai, noimageai')
  assert.equal(blocked.headers.get('x-content-type-options'), 'nosniff')
  assert.equal(startCalls, 1)
})

test('legacy redirects, static assets, and social card query strings bypass caches.default', async () => {
  let startCalls = 0
  const { matchKeys, putKeys, ctx, flush, handler } = makeHarness(
    (request) => {
      startCalls++
      return new Response(null, { status: 307, headers: { Location: '/en' + new URL(request.url).pathname } })
    },
    {
      fetchAsset: (request) => {
        const { pathname } = new URL(request.url)
        return pathname === '/sw.js' || pathname.startsWith('/assets/') ? new Response('asset') : notFoundAsset()
      },
    },
  )

  for (const path of ['/sw.js', '/assets/app.js']) assert.equal((await handler(req(path), ctx)).status, 200)
  assert.equal(startCalls, 0)
  for (const path of ['/', '/about', '/guide/nagisa', '/guide/public/apr-20']) {
    assert.equal(isLegacyRedirectPath(path), true, path)
    assert.equal((await handler(req(path), ctx)).status, 307, path)
  }
  await handler(req('/en/og/home.png?cachebust=1'), ctx)
  await flush()
  assert.equal(startCalls, 5)
  assert.deepEqual(matchKeys, [])
  assert.deepEqual(putKeys, [])
})

test('HEAD hits cached GET entry without body and HEAD miss does not poison GET cache', async () => {
  let startCalls = 0
  const { putKeys, ctx, flush, handler } = makeHarness((request) => {
    startCalls++
    return new Response(request.method === 'HEAD' ? null : '<h1>Intro</h1>')
  })

  const headMiss = await handler(req('/en/guide/intro', { method: 'HEAD' }), ctx)
  await flush()
  assert.equal(headMiss.status, 200)
  assert.equal(await headMiss.text(), '')
  assert.deepEqual(putKeys, [])

  const getMiss = await handler(req('/en/guide/intro'), ctx)
  await flush()
  assert.equal(await getMiss.text(), '<h1>Intro</h1>')
  assert.equal(putKeys.length, 1)

  const headHit = await handler(req('/en/guide/intro', { method: 'HEAD' }), ctx)
  assert.equal(headHit.status, 200)
  assert.equal(await headHit.text(), '')
  assert.equal(startCalls, 2)
})

test('falls back cleanly to fetchStart when caches.default is absent or throws, and skips POST keys', async () => {
  let startCalls = 0
  const noCache = makeHarness(() => (++startCalls, new Response('ok')), { cache: undefined })
  const res1 = await noCache.handler(req('/en/'), noCache.ctx)
  assert.equal(res1.status, 200)
  assert.equal(res1.headers.get('cache-control'), DEFAULT_PUBLIC_CACHE_CONTROL)

  const throwing = makeHarness(() => (++startCalls, new Response('ok-after-error')), {
    cache: {
      match: () => Promise.reject(new Error('cache match unsupported')),
      put: () => Promise.reject(new Error('cache put unsupported')),
    },
  })
  const res2 = await throwing.handler(req('/en/'), throwing.ctx)
  await throwing.flush()
  assert.equal(res2.status, 200)
  assert.equal(await res2.text(), 'ok-after-error')
  assert.equal(startCalls, 2)
  assert.equal(buildWorkerCacheKey(req('/en/', { method: 'POST' }), 'sha'), null)
})
