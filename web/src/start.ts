import { createMiddleware, createStart } from '@tanstack/react-start'
import { BLOCKED_CONTENT_SIGNAL, isBlockedAgent } from './agent-http'

const blockAnthropicAgents = createMiddleware().server(({ request, next }) => {
  if (isBlockedAgent(request.headers.get('user-agent'))) {
    return new Response('Forbidden', {
      status: 403,
      headers: {
        'Content-Type': 'text/plain; charset=utf-8',
        'Content-Signal': BLOCKED_CONTENT_SIGNAL,
        'X-Robots-Tag': 'noindex, noai, noimageai',
      },
    })
  }
  return next()
})

export const startInstance = createStart(() => ({
  requestMiddleware: [blockAnthropicAgents],
}))
