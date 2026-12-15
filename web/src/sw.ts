import { CacheFirst, NetworkOnly, Serwist, type PrecacheEntry, type RouteMatchCallbackOptions } from 'serwist'
import { createGuidePacks, type GuideConfig } from './sw-guide-packs'

declare const self: ServiceWorkerGlobalScope & { __SW_MANIFEST: PrecacheEntry[] }
declare const config: GuideConfig

const serwist = new Serwist({
  skipWaiting: false,
  clientsClaim: true,
  precacheEntries: self.__SW_MANIFEST,
  precacheOptions: { cleanupOutdatedCaches: true, cleanURLs: false },
})
const packs = createGuidePacks(config, {
  origin: self.location.origin, caches, fetch: self.fetch.bind(self),
}, () => serwist.matchPrecache('/offline.html'))

const assets = new CacheFirst({
  cacheName: packs.staticCache,
  matchOptions: { ignoreVary: true },
  plugins: [{
    cachedResponseWillBeUsed: async ({ cachedResponse, request }) =>
      cachedResponse ?? await packs.savedAsset(request.url) ?? null,
    cacheWillUpdate: async ({ request, response }) => packs.cacheableAsset(request, response) ? response : null,
    handlerDidError: async () => new Response(null, { status: 503 }),
  }],
})

const eligible = ({ sameOrigin, request }: RouteMatchCallbackOptions) => sameOrigin && !request.headers.has('range')
const discovery = new Set(['/sitemap.xml', '/llms.txt', '/robots.txt'])
const publicAssets = new Set(Object.values(config.guides).flatMap(guide => guide.assets))
function locale(url: URL) {
  const lang = url.pathname.split('/')[1]
  return Object.hasOwn(config.guides, lang) ? lang : undefined
}

serwist.registerCapture(
  ctx => eligible(ctx) && ctx.url.pathname.startsWith('/assets/') && !ctx.url.search,
  assets,
)
// A 5xx may fall back to a complete pack before incidental visits. A 4xx stays authoritative.
serwist.registerCapture(
  ctx => eligible(ctx) && (discovery.has(ctx.url.pathname) ||
    (!!locale(ctx.url) && ctx.url.pathname.split('/')[2] === 'guide-markdown')),
  ({ request, url, event }) => packs.networkFirst(request, locale(url), 'text', task => event.waitUntil(task)),
)
serwist.registerCapture(
  ctx => eligible(ctx) && ctx.request.mode === 'navigate',
  ({ request, url, event }) => packs.networkFirst(request, locale(url), 'document', task => event.waitUntil(task)),
)
serwist.registerCapture(
  ctx => eligible(ctx) && !ctx.url.search && publicAssets.has(ctx.url.pathname),
  new NetworkOnly({
    plugins: [{ handlerDidError: async ({ request }) => await packs.savedAsset(request.url) ?? Response.error() }],
  }),
)

self.addEventListener('activate', event => event.waitUntil(packs.cleanUpVersion()))
self.addEventListener('message', event => {
  // Already open pages from the previous release still send this message.
  if (event.data?.type === 'activate') event.waitUntil(self.skipWaiting())
  else packs.message(event, async request => {
    const [response, done] = assets.handleAll({ event, request })
    void (await response).body?.cancel()
    await done
  })
})
serwist.addEventListeners()
