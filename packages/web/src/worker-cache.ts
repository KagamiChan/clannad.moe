import { defaultParseSearch } from '@tanstack/react-router'
import { BLOCKED_CONTENT_SIGNAL, isBlockedAgent, prefersMarkdown } from './agent-http.ts'
import { validateTimelineSearch } from './content/timeline-filters.ts'
import { validateGuideSearch } from './routes/$lang/guide/-guide-search.ts'
import { withSecurityHeaders } from './security-headers.ts'
import { getDefaultCache, type SocialCardCacheStore } from './social-card-cache.ts'

export const DEFAULT_PUBLIC_CACHE_CONTROL = 'public, max-age=300, s-maxage=86400, stale-while-revalidate=604800'

export type WorkerCacheStore = SocialCardCacheStore

export interface WorkerExecutionContext {
  waitUntil(promise: Promise<unknown>): void
}

export interface WorkerHandlerOptions {
  fetchAsset: (request: Request) => Promise<Response> | Response
  fetchStart: (request: Request) => Promise<Response> | Response
  getCache?: () => WorkerCacheStore | undefined
  buildVersion: string
}

const LOCALIZED_GUIDE_PATH_RE = /^\/[^/]+\/guide\//
const LOCALIZED_TIMELINE_PATH_RE = /^\/[^/]+\/timeline\/?$/
const SOCIAL_CARD_PATH_RE = /^\/[^/]+\/og\//
const UNCACHEABLE_DIRECTIVE_RE = /(?:^|,)\s*(?:private|no-store)\b/i

export function isLegacyRedirectPath(pathname: string): boolean {
  return (
    pathname === '/' ||
    pathname === '/about' ||
    pathname === '/about/' ||
    pathname === '/guide' ||
    pathname.startsWith('/guide/')
  )
}

export function varyIncludesCookie(vary: string | null): boolean {
  if (!vary) return false
  return vary.split(',').some((token) => token.trim().toLowerCase() === 'cookie')
}

export function isCacheableResponse(response: Response): boolean {
  if (response.status !== 200) return false
  if (varyIncludesCookie(response.headers.get('vary'))) return false
  const cacheControl = response.headers.get('cache-control')
  if (cacheControl && UNCACHEABLE_DIRECTIVE_RE.test(cacheControl)) return false
  return true
}

export function withDefaultCacheControl(response: Response): Response {
  if (response.headers.has('cache-control')) return response
  const headers = new Headers(response.headers)
  headers.set('Cache-Control', DEFAULT_PUBLIC_CACHE_CONTROL)
  return new Response(response.body, {
    status: response.status,
    statusText: response.statusText,
    headers,
  })
}

export function buildWorkerCacheKey(request: Request, buildVersion: string): Request | null {
  if (request.method !== 'GET' && request.method !== 'HEAD') return null

  const url = new URL(request.url)
  if (isLegacyRedirectPath(url.pathname)) return null

  // Social card requests with a query string redirect (308) to the canonical pathname;
  // bypass the Worker cache so a cached 200 never masks the redirect.
  if (SOCIAL_CARD_PATH_RE.test(url.pathname) && (url.search || request.url.split('#')[0].includes('?'))) {
    return null
  }

  const format = prefersMarkdown(request.headers.get('accept')) ? 'md' : 'html'
  const version = buildVersion.trim() || 'dev'
  const cacheUrl = new URL(url.origin)
  cacheUrl.pathname = '/__worker_cache__/' + encodeURIComponent(version) + '/' + format + url.pathname

  if (LOCALIZED_GUIDE_PATH_RE.test(url.pathname) && !url.pathname.endsWith('/intro')) {
    const { node } = validateGuideSearch(defaultParseSearch(url.search))
    if (node) cacheUrl.searchParams.set('node', node)
  } else if (LOCALIZED_TIMELINE_PATH_RE.test(url.pathname)) {
    const { category } = validateTimelineSearch(defaultParseSearch(url.search))
    if (category) cacheUrl.searchParams.set('category', category)
  }

  return new Request(cacheUrl.toString(), { method: 'GET' })
}

function toHeadResponse(response: Response): Response {
  void response.body?.cancel()
  return new Response(null, {
    status: response.status,
    statusText: response.statusText,
    headers: response.headers,
  })
}

export function createWorkerHandler({
  fetchAsset,
  fetchStart,
  getCache = getDefaultCache,
  buildVersion,
}: WorkerHandlerOptions) {
  return async function handleRequest(request: Request, ctx?: WorkerExecutionContext): Promise<Response> {
    if (isBlockedAgent(request.headers.get('user-agent'))) {
      return withSecurityHeaders(
        new Response('Forbidden', {
          status: 403,
          headers: {
            'Content-Type': 'text/plain; charset=utf-8',
            'Content-Signal': BLOCKED_CONTENT_SIGNAL,
            'X-Robots-Tag': 'noindex, noai, noimageai',
          },
        }),
      )
    }

    if (request.method === 'GET' || request.method === 'HEAD') {
      const asset = await fetchAsset(request)
      if (asset.status !== 404) return withSecurityHeaders(asset)
    }

    const cacheKey = buildWorkerCacheKey(request, buildVersion)
    const cache = cacheKey ? getCache() : undefined
    if (cache && cacheKey) {
      try {
        const cached = await cache.match(cacheKey)
        if (cached) return request.method === 'HEAD' ? toHeadResponse(cached) : cached
      } catch {
        // Fall back to origin SSR when the runtime Cache API is unavailable.
      }
    }

    const response = await fetchStart(request)
    if (!cacheKey || !isCacheableResponse(response)) {
      return withSecurityHeaders(response)
    }

    const finalResponse = withSecurityHeaders(withDefaultCacheControl(response))
    if (cache && request.method === 'GET') {
      const write = Promise.resolve()
        .then(() => cache.put(cacheKey, finalResponse.clone()))
        .catch(() => {
          // Ignore Cache API write errors in environments where writes are unsupported.
        })
      if (ctx) ctx.waitUntil(write)
      else void write
    }

    return finalResponse
  }
}
