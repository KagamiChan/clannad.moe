import { createFileRoute } from '@tanstack/react-router'
import { negotiateChapter } from '../../../../chapter-http.server'
import { chapterHeaders, varyByAccept } from '../../../../chapter-headers'
import { chapterHead } from '../../../../seo'
import {
  GuideLoadErrorPage,
  loadGuideRoute,
  GuideChapter,
  GuideChapterPending,
} from '../-guide-page'
import { validateGuideSearch } from '../-guide-search'

export const Route = createFileRoute('/$lang/guide/$route/')({
  validateSearch: validateGuideSearch,
  loaderDeps: ({ search }) => ({ node: search.node ?? '' }),
  loader: ({ params, context, deps }) => loadGuideRoute(context.lang, params.route, undefined, deps.node),
  server: {
    middleware: [varyByAccept],
    handlers: { GET: ({ request, params, next }) => negotiateChapter(request, params) ?? next() },
  },
  headers: chapterHeaders,
  head: chapterHead,
  errorComponent: GuideLoadErrorPage,
  pendingComponent: GuideChapterPending,
  component: GuideChapter,
})
