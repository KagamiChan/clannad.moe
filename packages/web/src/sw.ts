import { CacheFirst, NetworkFirst, Serwist, type PrecacheEntry } from 'serwist'

declare const self: ServiceWorkerGlobalScope & { __SW_MANIFEST: PrecacheEntry[] }

const serwist = new Serwist({
  skipWaiting: true,
  clientsClaim: true,
  navigationPreload: true,
  precacheEntries: self.__SW_MANIFEST,
  precacheOptions: { cleanupOutdatedCaches: true, cleanURLs: false },
  runtimeCaching: [
    {
      matcher: ({ sameOrigin, url }) => sameOrigin && url.pathname.startsWith('/assets/'),
      handler: new CacheFirst(),
    },
    {
      matcher: ({ sameOrigin, request, url }) =>
        sameOrigin &&
        (request.mode === 'navigate' ||
          url.pathname.includes('/guide-markdown/') ||
          ['/sitemap.xml', '/llms.txt', '/robots.txt', '/manifest.webmanifest'].includes(url.pathname) ||
          request.destination === 'image'),
      handler: new NetworkFirst(),
    },
  ],
  fallbacks: {
    entries: [{ url: '/offline.html', matcher: ({ request }) => request.mode === 'navigate' }],
  },
})

self.addEventListener('activate', (event) => {
  event.waitUntil(
    caches
      .keys()
      .then((names) =>
        Promise.all(names.filter((name) => name.startsWith('clannad-offline:')).map((name) => caches.delete(name))),
      ),
  )
})

serwist.addEventListeners()
