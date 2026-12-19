import { createMiddleware } from '@tanstack/react-start'
import { alternateHeaders } from './agent-http'
import type { Lang } from './language'
import { canonicalUrl, markdownPath } from './public-pages'

export const varyByAccept = createMiddleware().server(async ({ next }) => {
  const result = await next()
  result.response.headers.append('Vary', 'Accept')
  return result
})

export function chapterHeaders({ loaderData }: { loaderData?: { lang: Lang; section: { sectionId: string } } }) {
  if (loaderData) return alternateHeaders(canonicalUrl(loaderData.lang, markdownPath(loaderData.section.sectionId)))
}
