import { createFileRoute } from '@tanstack/react-router'

export const Route = createFileRoute('/$lang/og/$')({
  server: {
    handlers: {
      GET: async ({ request }) => {
        const { socialCard } = await import('../../../social-card.server')
        return socialCard(request)
      },
    },
  },
})
