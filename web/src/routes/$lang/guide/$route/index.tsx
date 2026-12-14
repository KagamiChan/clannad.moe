import { createFileRoute } from '@tanstack/react-router'
import { chapterHead } from '../../../../seo'
import {
  GuideLoadErrorPage,
  loadGuideRoute,
  GuideChapter,
  validateGuideSearch,
} from '../-guide-page'

export const Route = createFileRoute('/$lang/guide/$route/')({
  validateSearch: validateGuideSearch,
  loaderDeps: ({ search }) => ({ node: search.node ?? '' }),
  loader: ({ params, context, deps }) => loadGuideRoute(context.lang, params.route, undefined, deps.node),
  head: chapterHead,
  errorComponent: GuideLoadErrorPage,
  component: GuideChapter,
})
