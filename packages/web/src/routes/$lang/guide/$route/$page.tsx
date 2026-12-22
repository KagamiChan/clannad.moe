import { createFileRoute } from '@tanstack/react-router'
import { chapterServer } from '../../../../chapter-http.server'
import { chapterHeaders } from '../../../../chapter-headers'
import { chapterHead } from '../../../../seo'
import { GuideLoadErrorPage, loadGuideChapter, GuideChapter, GuideChapterPending } from '../-guide-page'
import { guideChapterLoaderDeps, validateGuideSearch } from '../-guide-search'

export const Route = createFileRoute('/$lang/guide/$route/$page')({
  validateSearch: validateGuideSearch,
  loaderDeps: guideChapterLoaderDeps,
  loader: loadGuideChapter,
  server: chapterServer,
  headers: chapterHeaders,
  head: chapterHead,
  errorComponent: GuideLoadErrorPage,
  pendingComponent: GuideChapterPending,
  component: GuideChapter,
})
