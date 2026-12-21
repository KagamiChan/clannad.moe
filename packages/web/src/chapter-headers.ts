import { createMiddleware } from '@tanstack/react-start'
import { discoveryHeaders } from './agent-http'
import type { Lang } from '@clannad/core/language'
import { chapterMarkdownLink } from './public-pages'

export const varyByAccept = createMiddleware().server(async ({ next }) => {
  const result = await next()
  result.response.headers.append('Vary', 'Accept')
  return result
})

export function chapterHeaders({ loaderData }: { loaderData?: { lang: Lang; section: { sectionId: string } } }) {
  if (loaderData) return discoveryHeaders(chapterMarkdownLink(loaderData.lang, loaderData.section.sectionId))
}
