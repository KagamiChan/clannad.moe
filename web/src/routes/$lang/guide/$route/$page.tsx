import { createFileRoute } from '@tanstack/react-router'
import { chapterHead } from '../../../../seo'
import {
  GuideLoadErrorPage,
  loadGuideRoute,
  GuideChapter,
  GuideChapterPending,
} from '../-guide-page'
import { validateGuideSearch } from '../-guide-search'

export const Route = createFileRoute('/$lang/guide/$route/$page')({
  validateSearch: validateGuideSearch,
  loaderDeps: ({ search }) => ({ node: search.node ?? '' }),
  loader: ({ params, context, deps }) => loadGuideRoute(context.lang, params.route, params.page, deps.node),
  head: chapterHead,
  errorComponent: GuideLoadErrorPage,
  pendingComponent: GuideChapterPending,
  component: GuideChapter,
})
