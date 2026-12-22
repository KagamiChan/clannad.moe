import assert from 'node:assert/strict'
import { test } from 'vitest'
import {
  createSocialCardHandler,
  SOCIAL_CARD_CACHE_CONTROL,
  type SocialCardCacheStore,
} from '../../packages/web/src/social-card-cache.ts'

const PNG_SIG = new Uint8Array([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a])

function makePng(tag: number, size = PNG_SIG.length) {
  const bytes = new Uint8Array(Math.max(size, PNG_SIG.length))
  bytes.set(PNG_SIG)
  bytes[bytes.length - 1] = tag
  return bytes
}

function makeFakeCache() {
  const store = new Map<string, { method: string; response: Response }>()
  const matchKeys: string[] = []
  const putKeys: string[] = []
  const cache: SocialCardCacheStore = {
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

test('unknown social card paths return 404 before any query redirect', async () => {
  let renders = 0
  const handler = createSocialCardHandler({
    cards: new Map([['/zh/og/home.png', { id: 'home' }]]),
    getCache: () => undefined,
    async render() {
      renders++
      return makePng(1)
    },
  })

  for (const url of ['https://clannad.moe/en/og/unknown.png?title=Hello', 'https://clannad.moe/fr/og/home.png']) {
    const response = await handler(new Request(url))
    assert.equal(response.status, 404)
  }
  assert.equal(renders, 0)
})

test('requests with query strings redirect permanently to canonical pathname without rendering', async () => {
  let renders = 0
  const { cache, matchKeys, putKeys } = makeFakeCache()
  const handler = createSocialCardHandler({
    cards: new Map([['/zh/og/home.png', { id: 'home' }]]),
    getCache: () => cache,
    async render() {
      renders++
      return makePng(1)
    },
  })

  for (const url of [
    'https://clannad.moe/zh/og/home.png?cachebust=1',
    'https://clannad.moe/zh/og/home.png?cachebust=2&foo=bar',
    'https://clannad.moe/zh/og/home.png?',
  ]) {
    const response = await handler(new Request(url))
    assert.equal(response.status, 308)
    assert.equal(response.headers.get('location'), '/zh/og/home.png')
    assert.equal(response.headers.get('cache-control'), SOCIAL_CARD_CACHE_CONTROL)
  }
  assert.equal(renders, 0)
  assert.deepEqual(matchKeys, [])
  assert.deepEqual(putKeys, [])
})

test('canonical requests render once and serve subsequent hits from isolate memory cache', async () => {
  let renders = 0
  const png = makePng(42, 32)
  const handler = createSocialCardHandler({
    cards: new Map([['/zh/og/home.png', { id: 'home' }]]),
    getCache: () => undefined,
    async render() {
      renders++
      return png
    },
  })

  const first = await handler(new Request('https://clannad.moe/zh/og/home.png'))
  assert.equal(first.status, 200)
  assert.equal(first.headers.get('content-type'), 'image/png')
  assert.equal(first.headers.get('cache-control'), SOCIAL_CARD_CACHE_CONTROL)
  assert.deepEqual(new Uint8Array(await first.arrayBuffer()), png)

  const second = await handler(new Request('https://clannad.moe/zh/og/home.png'))
  assert.equal(second.status, 200)
  assert.equal(second.headers.get('content-type'), 'image/png')
  assert.equal(second.headers.get('cache-control'), SOCIAL_CARD_CACHE_CONTROL)
  assert.deepEqual(new Uint8Array(await second.arrayBuffer()), png)

  assert.equal(renders, 1)
})

test('uses Cloudflare Cache API with canonical GET key on cold isolate', async () => {
  const { cache, matchKeys, putKeys } = makeFakeCache()
  const png = makePng(7, 24)
  let coldRenders = 0
  let warmRenders = 0

  const firstIsolate = createSocialCardHandler({
    cards: new Map([['/zh/og/home.png', { id: 'home' }]]),
    getCache: () => cache,
    async render() {
      coldRenders++
      return png
    },
  })

  const rendered = await firstIsolate(new Request('https://clannad.moe/zh/og/home.png'))
  assert.equal(rendered.status, 200)
  assert.equal(coldRenders, 1)
  assert.deepEqual(matchKeys, ['https://clannad.moe/zh/og/home.png'])
  assert.deepEqual(putKeys, ['https://clannad.moe/zh/og/home.png'])

  const secondIsolate = createSocialCardHandler({
    cards: new Map([['/zh/og/home.png', { id: 'home' }]]),
    getCache: () => cache,
    async render() {
      warmRenders++
      return makePng(99, 24)
    },
  })

  const fromEdge = await secondIsolate(new Request('https://clannad.moe/zh/og/home.png'))
  assert.equal(fromEdge.status, 200)
  assert.equal(fromEdge.headers.get('content-type'), 'image/png')
  assert.equal(fromEdge.headers.get('cache-control'), SOCIAL_CARD_CACHE_CONTROL)
  assert.deepEqual(new Uint8Array(await fromEdge.arrayBuffer()), png)
  assert.equal(warmRenders, 0)
})

test('concurrent requests for the same uncached pathname coalesce onto a single render', async () => {
  let renders = 0
  let releaseRender!: () => void
  const gate = new Promise<void>((resolve) => {
    releaseRender = resolve
  })
  const png = makePng(11, 40)

  const handler = createSocialCardHandler({
    cards: new Map([['/zh/og/home.png', { id: 'home' }]]),
    getCache: () => undefined,
    async render() {
      renders++
      await gate
      return png
    },
  })

  const reqA = handler(new Request('https://clannad.moe/zh/og/home.png'))
  const reqB = handler(new Request('https://clannad.moe/zh/og/home.png'))
  const reqC = handler(new Request('https://clannad.moe/zh/og/home.png'))

  releaseRender()
  const responses = await Promise.all([reqA, reqB, reqC])
  assert.equal(renders, 1)
  for (const response of responses) {
    assert.equal(response.status, 200)
    assert.equal(response.headers.get('cache-control'), SOCIAL_CARD_CACHE_CONTROL)
    assert.deepEqual(new Uint8Array(await response.arrayBuffer()), png)
  }
})

test('failed render clears in-flight state so a subsequent request can succeed', async () => {
  let attempts = 0
  const png = makePng(5, 16)
  const handler = createSocialCardHandler({
    cards: new Map([['/zh/og/home.png', { id: 'home' }]]),
    getCache: () => undefined,
    async render() {
      attempts++
      if (attempts === 1) throw new Error('transient font fetch failure')
      return png
    },
  })

  await assert.rejects(() => handler(new Request('https://clannad.moe/zh/og/home.png')), /transient font fetch failure/)
  const recovered = await handler(new Request('https://clannad.moe/zh/og/home.png'))
  assert.equal(recovered.status, 200)
  assert.deepEqual(new Uint8Array(await recovered.arrayBuffer()), png)
  assert.equal(attempts, 2)
})

test('bounded in-memory cache evicts least-recently-used entries by entry count and byte budget', async () => {
  const renders: string[] = []
  const handler = createSocialCardHandler({
    cards: new Map([
      ['/zh/og/a.png', { id: 'a' }],
      ['/zh/og/b.png', { id: 'b' }],
      ['/zh/og/c.png', { id: 'c' }],
    ]),
    getCache: () => undefined,
    maxEntries: 2,
    maxBytes: 40,
    async render(card) {
      renders.push(card.id)
      return makePng(card.id.charCodeAt(0), 20)
    },
  })

  await handler(new Request('https://clannad.moe/zh/og/a.png'))
  await handler(new Request('https://clannad.moe/zh/og/b.png'))
  // Touch 'a' so 'b' becomes least-recently used.
  await handler(new Request('https://clannad.moe/zh/og/a.png'))
  await handler(new Request('https://clannad.moe/zh/og/c.png'))
  // 'a' and 'c' should remain cached; 'b' should have been evicted.
  await handler(new Request('https://clannad.moe/zh/og/a.png'))
  await handler(new Request('https://clannad.moe/zh/og/c.png'))
  await handler(new Request('https://clannad.moe/zh/og/b.png'))

  assert.deepEqual(renders, ['a', 'b', 'c', 'b'])
})
