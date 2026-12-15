import assert from 'node:assert/strict'
import { test } from 'node:test'
import vm from 'node:vm'

import { createGuidePacks, type GuideConfig } from '../web/src/sw-guide-packs.ts'
import { bundleWorker } from '../web/vite-offline-plugin.ts'

const origin = 'https://guide.test'
const guide = { pages: [], markdown: [], assets: [] }
function createWorker(guides: GuideConfig['guides'], caches: object, fetcher: typeof fetch = async () => {
  throw new Error('Offline')
}) {
  return createGuidePacks({ ...config, guides }, {
    origin, caches: caches as CacheStorage, fetch: fetcher,
  }, async () => undefined)
}

const entry = '/assets/index-current.js'
const stylesheet = '/assets/guide-current.css'
const config = {
  version: 'new',
  entries: [entry],
  immutable: [entry, stylesheet],
  guides: {},
}

test('complete packs survive activation until a refresh or clear replaces their records', async () => {
  const en = 'https://guide.test/_offline/en'
  const ja = 'https://guide.test/_offline/ja'
  const metadata = 'clannad-offline:metadata'
  const oldEnglish = 'clannad-offline:old:guide:en:1'
  const oldJapanese = 'clannad-offline:older:guide:ja:0'
  const english = { version: 'old', slot: 1, savedAt: 20 }
  const japanese = { version: 'older', slot: 0, savedAt: 10 }
  const storage = new Map<string, Map<string, unknown>>([
    [metadata, new Map([[ja, japanese]])],
    ['clannad-offline:old:metadata', new Map([[en, { slot: english.slot, savedAt: english.savedAt }]])],
    ['clannad-offline:older:metadata', new Map([[en, { slot: 0, savedAt: 9 }]])],
    ['clannad-offline:interrupted:metadata', new Map([[en, { slot: 1, savedAt: 30 }]])],
    [oldEnglish, new Map()],
    [oldJapanese, new Map()],
    ['clannad-offline:older:guide:en:0', new Map()],
    ['clannad-offline:old:assets', new Map()],
    ['clannad-offline:old:visited:en', new Map()],
    ['clannad-offline:new:guide:en:0', new Map()],
    ['clannad-offline:new:assets', new Map()],
    ['another-app', new Map()],
  ])
  const retained = [metadata, oldEnglish, oldJapanese, 'clannad-offline:new:assets', 'another-app']
  const worker = createWorker({ en: guide, ja: guide }, {
    keys: () => [...storage.keys()],
    delete: async (name: string) => storage.delete(name),
    match: (url: string, { cacheName }: { cacheName: string }) => {
      const value = storage.get(cacheName)?.get(url)
      return value ? Response.json(value) : undefined
    },
    open: (name: string) => {
      const entries = storage.get(name) ?? new Map<string, unknown>()
      storage.set(name, entries)
      return {
        put: async (url: string, response: Response) => entries.set(url, await response.json()),
        delete: (url: string) => entries.delete(url),
      }
    },
  })
  await worker.cleanUpVersion()
  assert.deepEqual([...storage.keys()], retained)
  assert.deepEqual(storage.get(metadata)?.get(en), english)
  assert.deepEqual(storage.get(metadata)?.get(ja), japanese)
  const replacement = await worker.saveGuide('en', () => {})
  const refreshed = 'clannad-offline:new:guide:en:0'
  assert.equal(storage.has(oldEnglish), false)
  assert.ok(storage.has(refreshed))
  assert.deepEqual(storage.get(metadata)?.get(en), { version: 'new', slot: 0, savedAt: replacement.savedAt })
  assert.ok(storage.has(oldJapanese))
  await worker.clearGuide('ja')
  assert.equal(storage.has(oldJapanese), false)
  assert.equal(storage.get(metadata)?.has(ja), false)
  assert.ok(storage.has(refreshed))
})

test('only HTML with the current client entry and known assets can be cached', async () => {
  const { isCurrentHtml } = createWorker({}, {})
  const html = (script: string, style = stylesheet, type = 'text/html') => new Response(
    `<head><link rel="stylesheet" href="${style}"></head><script type="module" src="${script}"></script>`,
    { headers: { 'Content-Type': type } },
  )
  assert.equal(await isCurrentHtml(html(entry)), true)
  assert.equal(await isCurrentHtml(html('/assets/index-deleted.js')), false)
  assert.equal(await isCurrentHtml(html(entry, '/assets/guide-deleted.css')), false)
  assert.equal(await isCurrentHtml(html(entry, stylesheet, 'text/plain')), false)
})

test('offline chapter lookup normalizes bookmarks and ignores evicted packs', async () => {
  const chapter = '/en/guide/misae'
  const packName = 'clannad-offline:new:guide:en:0'
  let saved = true
  const worker = createWorker({ en: { ...guide, pages: [chapter] } }, {
    has: (name: string) => saved && name === packName,
    match(url: string, { cacheName }: { cacheName: string }) {
      if (url === origin + '/_offline/en') return Response.json({ version: 'new', slot: 0, savedAt: 42 })
      if (saved && cacheName === packName && url === origin + chapter) return new Response('<head></head>chapter')
    },
  })
  const navigate = (url: string) => worker.networkFirst({ url, mode: 'navigate' } as Request, 'en', 'document')
  for (const suffix of ['/', '?utm_source=bookmark', '/?utm_source=link&node=misae_0140']) {
    const response = await navigate(origin + chapter + suffix)
    assert.equal(response.status, 200)
    assert.match(await response.text(), /clannadCachedChapter.*chapter/)
  }
  assert.equal((await navigate(origin + chapter + '-other/')).status, 503)
  assert.equal((await worker.startOffline()).headers.get('location'), origin + chapter)
  saved = false
  assert.equal(await worker.availablePack('en'), null)
  assert.equal((await worker.startOffline()).status, 503)
})

function messageWorker(fetch: (url: string) => Response) {
  const saved = 'clannad-offline:new:guide:en:0'
  const metadata = 'clannad-offline:metadata'
  const record = Response.json({ version: 'new', slot: 0, savedAt: 42 })
  const storage = new Map([
    [metadata, new Map([['https://guide.test/_offline/en', record]])],
    [saved, new Map([['https://guide.test/en', new Response('saved chapter')]])],
  ])
  const worker = createWorker({ en: { ...guide, pages: ['/en'] } }, {
    match: (url: string, { cacheName }: { cacheName: string }) => storage.get(cacheName)?.get(url)?.clone(),
    has: (name: string) => storage.has(name),
    delete: (name: string) => storage.delete(name),
    open(name: string) {
      const entries = storage.get(name) ?? new Map<string, Response>()
      storage.set(name, entries)
      return { put: (url: string, response: Response) => entries.set(url, response) }
    },
  }, async input => fetch(String(input)))
  return {
    storage,
    async assertPackPreserved() {
      assert.deepEqual([...storage.keys()], [metadata, saved])
      assert.equal(storage.get(metadata)?.get('https://guide.test/_offline/en'), record)
      assert.equal(await storage.get(saved)?.get('https://guide.test/en')?.text(), 'saved chapter')
    },
    async send(data: { type: string; lang?: string }) {
      let task: Promise<void> | undefined
      let reply: unknown
      worker.message({
        data,
        ports: [{ postMessage(value: unknown) { reply = structuredClone(value) }, close() {} }],
        waitUntil(value: Promise<void>) { task = value },
      }, async () => {})
      assert.ok(task)
      await task
      return reply
    },
  }
}

for (const [status, contentType] of [[200, 'text/html'], [503, 'text/html'], [200, 'text/plain'], [0, 'offline']] as const) {
  test(`offline save preserves the pack and distinguishes stale HTML from failures (${status} ${contentType})`, async () => {
    const worker = messageWorker(url => {
      if (!status) throw new Error('Offline')
      const response = new Response('<script src="/assets/index-next.js"></script>', {
        status, headers: { 'Content-Type': contentType },
      })
      return Object.defineProperty(response, 'url', { value: url })
    })
    const reply = await worker.send({ type: 'save', lang: 'en' })
    const error = { type: 'error', lang: 'en', savedAt: 42 }
    assert.deepEqual(reply, status === 200 && contentType === 'text/html' ? { ...error, reason: 'stale' } : error)
    await worker.assertPackPreserved()
  })
}

test('a successful refresh switches slots before retiring the previous pack', async () => {
  const worker = messageWorker(url => {
    assert.ok(worker.storage.has('clannad-offline:new:guide:en:0'))
    const response = new Response(`<script src="${entry}"></script>`, { headers: { 'Content-Type': 'text/html' } })
    return Object.defineProperty(response, 'url', { value: url })
  })
  await worker.send({ type: 'save', lang: 'en' })
  assert.equal(worker.storage.has('clannad-offline:new:guide:en:0'), false)
  assert.ok(worker.storage.get('clannad-offline:new:guide:en:1')?.has(origin + '/en'))
  const record = worker.storage.get('clannad-offline:metadata')?.get(origin + '/_offline/en')
  assert.ok(record)
  assert.equal((await record.json()).slot, 1)
})

test('only explicit activation skips the waiting phase', async () => {
  // Exercise the actual Serwist listener without requiring a prior application build.
  let skips = 0
  const listeners: Array<(event: { data: { type: string } }) => void> = []
  const self = {
    location: new URL(origin),
    __SW_MANIFEST: [],
    fetch,
    skipWaiting: () => { skips++ },
    addEventListener(type: string, listener: typeof listeners[number]) {
      if (type === 'message') listeners.push(listener)
    },
  }
  vm.runInNewContext(await bundleWorker(), { config, self, caches: {}, URL, Request, Response })
  assert.equal(skips, 0)
  for (const listener of listeners) listener({ data: { type: 'SKIP_WAITING' } })
  assert.equal(skips, 1)
})
