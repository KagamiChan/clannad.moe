import type { SocialCardCacheStore } from '../../packages/web/src/social-card-cache.ts'

export function makeFakeCache() {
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
