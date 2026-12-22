export const SOCIAL_CARD_CACHE_CONTROL = 'public, max-age=86400, s-maxage=604800'

const DEFAULT_MAX_ENTRIES = 128
const DEFAULT_MAX_BYTES = 4 * 1024 * 1024

export interface SocialCardCacheStore {
  match(request: Request): Promise<Response | undefined>
  put(request: Request, response: Response): Promise<void>
}

interface DefaultCacheStorage {
  default?: SocialCardCacheStore
}

export interface SocialCardHandlerOptions<TCard> {
  cards: ReadonlyMap<string, TCard>
  render: (card: TCard, url: URL) => Promise<Uint8Array<ArrayBuffer>>
  getCache?: () => SocialCardCacheStore | undefined
  maxEntries?: number
  maxBytes?: number
}

export function getDefaultCache(): SocialCardCacheStore | undefined {
  if (typeof caches === 'undefined') return undefined
  return (caches as unknown as DefaultCacheStorage).default
}

function pngResponse(bytes: Uint8Array<ArrayBuffer>) {
  return new Response(bytes, {
    headers: {
      'Content-Type': 'image/png',
      'Cache-Control': SOCIAL_CARD_CACHE_CONTROL,
    },
  })
}

class BoundedPngCache {
  private readonly entries = new Map<string, Uint8Array<ArrayBuffer>>()
  private totalBytes = 0
  private readonly maxEntries: number
  private readonly maxBytes: number

  constructor(maxEntries: number, maxBytes: number) {
    this.maxEntries = maxEntries
    this.maxBytes = maxBytes
  }

  get(key: string): Uint8Array<ArrayBuffer> | undefined {
    const value = this.entries.get(key)
    if (!value) return undefined
    // Refresh insertion order for LRU eviction.
    this.entries.delete(key)
    this.entries.set(key, value)
    return value
  }

  set(key: string, value: Uint8Array<ArrayBuffer>) {
    if (this.maxEntries <= 0 || value.byteLength > this.maxBytes) return
    const existing = this.entries.get(key)
    if (existing) {
      this.totalBytes -= existing.byteLength
      this.entries.delete(key)
    }
    this.entries.set(key, value)
    this.totalBytes += value.byteLength
    while (this.entries.size > this.maxEntries || this.totalBytes > this.maxBytes) {
      const oldestKey = this.entries.keys().next().value
      if (oldestKey === undefined) break
      const oldest = this.entries.get(oldestKey)
      this.entries.delete(oldestKey)
      if (oldest) this.totalBytes -= oldest.byteLength
    }
  }
}

export function createSocialCardHandler<TCard>({
  cards,
  render,
  getCache = getDefaultCache,
  maxEntries = DEFAULT_MAX_ENTRIES,
  maxBytes = DEFAULT_MAX_BYTES,
}: SocialCardHandlerOptions<TCard>) {
  const memoryCache = new BoundedPngCache(maxEntries, maxBytes)
  const inFlight = new Map<string, Promise<Uint8Array<ArrayBuffer>>>()

  return async function socialCard(request: Request): Promise<Response> {
    const url = new URL(request.url)
    const card = cards.get(url.pathname)
    if (!card) return new Response('Not found', { status: 404 })

    if (url.search || request.url.split('#')[0].includes('?')) {
      return new Response(null, {
        status: 308,
        headers: {
          Location: url.pathname,
          'Cache-Control': SOCIAL_CARD_CACHE_CONTROL,
        },
      })
    }

    const cachedMemory = memoryCache.get(url.pathname)
    if (cachedMemory) return pngResponse(cachedMemory)

    const existingFlight = inFlight.get(url.pathname)
    if (existingFlight) return pngResponse(await existingFlight)

    const cache = getCache()
    const cacheKey = new Request(new URL(url.pathname, url.origin), { method: 'GET' })
    if (cache) {
      try {
        const cachedEdge = await cache.match(cacheKey)
        if (cachedEdge) return cachedEdge
      } catch {
        // Fall back to isolate rendering when the runtime Cache API is unavailable.
      }
    }

    const afterEdgeMemory = memoryCache.get(url.pathname)
    if (afterEdgeMemory) return pngResponse(afterEdgeMemory)

    const afterEdgeFlight = inFlight.get(url.pathname)
    if (afterEdgeFlight) return pngResponse(await afterEdgeFlight)

    const renderPromise = render(card, url)
      .then(async (bytes) => {
        memoryCache.set(url.pathname, bytes)
        if (cache) {
          try {
            await cache.put(cacheKey, pngResponse(bytes))
          } catch {
            // Ignore Cache API write errors in environments where writes are unsupported.
          }
        }
        return bytes
      })
      .finally(() => {
        inFlight.delete(url.pathname)
      })

    inFlight.set(url.pathname, renderPromise)
    return pngResponse(await renderPromise)
  }
}
