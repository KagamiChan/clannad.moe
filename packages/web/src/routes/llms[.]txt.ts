import { createFileRoute } from '@tanstack/react-router'
import { CONTENT_SIGNAL, estimateMarkdownTokens } from '../agent-http'
import { renderLlms } from '../public-discovery'

export const Route = createFileRoute('/llms.txt')({
  server: {
    handlers: {
      GET: async () => {
        const text = await renderLlms()
        return new Response(text, {
          headers: {
            'Content-Type': 'text/plain; charset=utf-8',
            'Content-Signal': CONTENT_SIGNAL,
            'x-markdown-tokens': String(estimateMarkdownTokens(text)),
          },
        })
      },
    },
  },
})
