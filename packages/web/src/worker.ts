import start from '@tanstack/react-start/server-entry'
import { BLOCKED_CONTENT_SIGNAL, isBlockedAgent } from './agent-http'
import { withSecurityHeaders } from './security-headers'

interface Env {
  ASSETS: { fetch(request: Request): Promise<Response> }
}

export default {
  async fetch(request: Request, env: Env) {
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
      const asset = await env.ASSETS.fetch(request)
      if (asset.status !== 404) return withSecurityHeaders(asset)
    }
    return withSecurityHeaders(await start.fetch(request))
  },
}
