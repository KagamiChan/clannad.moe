import { createFileRoute } from '@tanstack/react-router'
import { chapterServer } from '../../../../chapter-http.server'
import { chapterHeaders } from '../../../../chapter-headers'
import { guideChapterRouteOptions } from '../-guide-page'

export const Route = createFileRoute('/$lang/guide/$route/$page')({
  ...guideChapterRouteOptions(),
  server: chapterServer,
  headers: chapterHeaders,
})
