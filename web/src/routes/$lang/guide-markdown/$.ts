import { createFileRoute } from '@tanstack/react-router'
import { chapterMarkdown } from '../../../chapter-http.server'

export const Route = createFileRoute('/$lang/guide-markdown/$')({
  server: {
    handlers: {
      GET: ({ params }) => chapterMarkdown(params.lang, params._splat ?? ''),
    },
  },
})
