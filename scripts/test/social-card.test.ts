import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { pathToFileURL } from 'node:url'
import { test } from 'vitest'
import {
  createSocialCardHandler,
  SOCIAL_CARD_CACHE_CONTROL,
  type SocialCardCacheStore,
} from '../../packages/web/src/social-card-cache.ts'
import { socialCards, type SocialCardsOptions } from '../../packages/web/vite-social-plugin.ts'

const PNG_SIG = new Uint8Array([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a])
const WOFF_SIG = 'wOFF'
const requireFromWeb = createRequire(new URL('../../packages/web/package.json', import.meta.url))

type SubsetFn = NonNullable<SocialCardsOptions['subset']>

interface SocialCardEntry {
  category: string
  title: string
  subtitle: string
  route?: string
  body: string
  caption?: string
}

interface SatoriModule {
  default: (
    element: unknown,
    options: {
      width: number
      height: number
      fonts: Array<{ name: string; weight: number; data: Buffer }>
    },
  ) => Promise<string>
}

function readFullWoffFont(family: string, weight: string) {
  const suffix = family ? '-' + family.toLowerCase() : ''
  const path =
    '../../packages/web/node_modules/@ibm/plex-sans' +
    suffix +
    '/fonts/complete/woff/' +
    (family ? 'hinted/' : '') +
    'IBMPlexSans' +
    family +
    '-' +
    weight +
    '.woff'
  return readFileSync(new URL(path, import.meta.url))
}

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

test('socialCards plugin pre-subsets each font once to SFNT, deduplicates Stage 2, emits valid WOFF1 assets, and matches baseline Satori SVG output', async () => {
  const { default: realSubsetFont } = (await import(pathToFileURL(requireFromWeb.resolve('subset-font')).href)) as {
    default: SubsetFn
  }
  const satori = (requireFromWeb('satori') as SatoriModule).default

  const calls: Array<{ source: Buffer; text: string; targetFormat: string | undefined; result: Buffer }> = []
  const spySubset: SubsetFn = async (source, text, options) => {
    const result = await realSubsetFont(source, text, options)
    calls.push({ source, text, targetFormat: options?.targetFormat, result })
    return result
  }

  const plugin = socialCards({ subset: spySubset })
  const resolveId = plugin.resolveId as (id: string) => string | undefined
  const load = plugin.load as (id: string) => Promise<string> | undefined
  const generateBundle = plugin.generateBundle as (this: {
    environment: { name: string }
    emitFile: (file: { type: 'asset'; fileName: string; source: Buffer }) => void
  }) => Promise<void>
  const configureServer = plugin.configureServer as (server: {
    middlewares: {
      use: (
        route: string,
        handler: (
          req: { url?: string },
          res: { setHeader: (name: string, value: string) => void; end: (body: Buffer) => void },
          next: () => void,
        ) => void,
      ) => void
    }
  }) => void

  const virtualId = resolveId('virtual:social-cards')
  assert.equal(virtualId, '\0virtual:social-cards')

  const code = await load(virtualId)
  assert.ok(code)

  // Non-client environments must not emit font assets.
  const ssrEmitted: string[] = []
  await generateBundle.call({
    environment: { name: 'ssr' },
    emitFile(file) {
      ssrEmitted.push(file.fileName)
    },
  })
  assert.deepEqual(ssrEmitted, [])

  const assets = new Map<string, Buffer>()
  await generateBundle.call({
    environment: { name: 'client' },
    emitFile(file) {
      assert.equal(file.type, 'asset')
      assets.set('/' + file.fileName, file.source)
    },
  })

  // Parse the generated virtual:social-cards module.
  const mod = (await import('data:text/javascript;base64,' + Buffer.from(code).toString('base64'))) as {
    brand: string
    default: Map<string, SocialCardEntry>
  }
  const cards = mod.default
  assert.equal(cards.size, 90)

  // Verify Stage 1 vs brand vs Stage 2 calls.
  const stage1Calls = calls.filter((c) => c.targetFormat === 'sfnt')
  const woffCalls = calls.filter((c) => c.targetFormat === 'woff')
  const brandCalls = woffCalls.filter((c) => c.source.toString('ascii', 0, 4) === WOFF_SIG)
  const stage2Calls = woffCalls.filter((c) => c.source.toString('ascii', 0, 4) !== WOFF_SIG)

  // Brand font (IBMPlexSans-Light.woff) is subsetted once directly to WOFF1.
  assert.equal(brandCalls.length, 1)
  assert.equal(brandCalls[0].text, 'CLANNAD.MOE')

  // Stage 1 pre-subsets each of the 6 card (family, weight) full WOFF1 fonts once to SFNT.
  assert.equal(stage1Calls.length, 6)
  const stage1UnionBuffers = new Set<Buffer>()
  for (const call of stage1Calls) {
    assert.equal(call.source.toString('ascii', 0, 4), WOFF_SIG)
    assert.notEqual(call.result.toString('ascii', 0, 4), WOFF_SIG)
    assert.ok(call.result.length < call.source.length)
    stage1UnionBuffers.add(call.result)
  }

  // Stage 2 subsets only from compact Stage 1 SFNT union buffers and deduplicates identical requests.
  const totalCardFontSlots = [...cards.values()].reduce((sum, card) => sum + 1 + (card.caption ? 1 : 0), 0)
  assert.ok(stage2Calls.length < totalCardFontSlots, 'expected Stage 2 to deduplicate shared character sets')
  const seenStage2Keys = new Set<string>()
  const bufferIds = new Map<Buffer, number>()
  let nextBufferId = 0
  for (const call of stage2Calls) {
    assert.ok(stage1UnionBuffers.has(call.source), 'Stage 2 must read from a Stage 1 SFNT union buffer')
    let id = bufferIds.get(call.source)
    if (id === undefined) {
      id = nextBufferId++
      bufferIds.set(call.source, id)
    }
    const dedupeKey = id + '\0' + call.text
    assert.ok(!seenStage2Keys.has(dedupeKey), 'duplicate Stage 2 subsetFont call for ' + call.text)
    seenStage2Keys.add(dedupeKey)
  }

  // Verify every emitted asset is valid WOFF1 with matching SHA-256 hash16 path.
  function assertValidWoffAsset(assetPath: string) {
    const bytes = assets.get(assetPath)
    assert.ok(bytes && bytes.length > 0, 'missing asset ' + assetPath)
    assert.equal(bytes.toString('ascii', 0, 4), WOFF_SIG, 'invalid WOFF1 signature for ' + assetPath)
    const expectedPath = '/og-fonts/' + createHash('sha256').update(bytes).digest('hex').slice(0, 16) + '.woff'
    assert.equal(assetPath, expectedPath)
    return bytes
  }

  const brandBytes = assertValidWoffAsset(mod.brand)
  for (const [cardPath, card] of cards) {
    assertValidWoffAsset(card.body)
    if (card.subtitle) {
      assert.ok(card.caption, 'expected caption font for ' + cardPath)
      assertValidWoffAsset(card.caption)
    } else {
      assert.equal(card.caption, undefined, 'expected undefined caption for empty subtitle on ' + cardPath)
    }
  }

  // Verify dev server middleware serves /og-fonts assets with font/woff Content-Type.
  let middleware:
    | ((
        req: { url?: string },
        res: { setHeader: (name: string, value: string) => void; end: (body: Buffer) => void },
        next: () => void,
      ) => void)
    | undefined
  configureServer({
    middlewares: {
      use(route, handler) {
        assert.equal(route, '/og-fonts')
        middleware = handler
      },
    },
  })
  assert.ok(middleware)
  let servedHeader = ''
  let servedBody: Buffer | undefined
  let calledNext = false
  middleware(
    { url: mod.brand.replace('/og-fonts', '') },
    {
      setHeader(name, value) {
        if (name === 'Content-Type') servedHeader = value
      },
      end(body) {
        servedBody = body
      },
    },
    () => {
      calledNext = true
    },
  )
  assert.equal(calledNext, false)
  assert.equal(servedHeader, 'font/woff')
  assert.ok(servedBody?.equals(brandBytes))

  middleware(
    { url: '/nonexistent.woff' },
    {
      setHeader() {},
      end() {},
    },
    () => {
      calledNext = true
    },
  )
  assert.equal(calledNext, true)

  // Verify Satori SVG rendering matches direct one-stage WOFF1 subsetting across zh, en, and ja.
  const samplePaths = [
    '/zh/og/home.png',
    '/en/og/home.png',
    '/ja/og/home.png',
    '/zh/og/guide/nagisa.png',
    '/en/og/guide/nagisa.png',
    '/ja/og/guide/nagisa.png',
  ]
  for (const cardPath of samplePaths) {
    const card = cards.get(cardPath)
    assert.ok(card, 'missing sample card ' + cardPath)
    const prefix = cardPath.split('/')[1]
    const family = prefix === 'zh' ? 'SC' : prefix === 'ja' ? 'JP' : ''
    const twoStageBody = assertValidWoffAsset(card.body)
    const twoStageCaption = card.caption ? assertValidWoffAsset(card.caption) : undefined
    const baselineBody = await realSubsetFont(readFullWoffFont(family, 'SemiBold'), card.category + card.title, {
      targetFormat: 'woff',
    })
    const baselineCaption = card.subtitle
      ? await realSubsetFont(readFullWoffFont(family, 'Regular'), card.subtitle, { targetFormat: 'woff' })
      : undefined

    const renderSvg = (bodyBuf: Buffer, captionBuf: Buffer | undefined) =>
      satori(
        {
          type: 'div',
          props: {
            style: {
              width: '100%',
              height: '100%',
              display: 'flex',
              flexDirection: 'column',
              fontFamily: 'Plex',
              fontWeight: 600,
            },
            children: [
              card.category ? { type: 'div', props: { style: { fontSize: 36 }, children: card.category } } : null,
              { type: 'div', props: { style: { fontSize: 64 }, children: card.title } },
              card.subtitle
                ? { type: 'div', props: { style: { fontWeight: 400, fontSize: 28 }, children: card.subtitle } }
                : null,
            ].filter(Boolean),
          },
        },
        {
          width: 1200,
          height: 630,
          fonts: [
            { name: 'Plex', weight: 300, data: brandBytes },
            ...(captionBuf ? [{ name: 'Plex', weight: 400, data: captionBuf }] : []),
            { name: 'Plex', weight: 600, data: bodyBuf },
          ],
        },
      )

    const twoStageSvg = await renderSvg(twoStageBody, twoStageCaption)
    const baselineSvg = await renderSvg(baselineBody, baselineCaption)
    assert.equal(twoStageSvg, baselineSvg, 'Satori SVG mismatch for ' + cardPath)
  }
})
