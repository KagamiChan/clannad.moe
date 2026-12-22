import { isDrawnEdge } from '@clannad/core/menu-table'
import { loadChapter } from './chapter-content'
import { renderChapterMarkdown } from './chapter-markdown'
import { CONTENT_SIGNAL, estimateMarkdownTokens, prefersMarkdown } from './agent-http'
import { contractHiddenNodes } from './layout'
import { languageFromPrefix } from '@clannad/core/language'
import { resolveGuideUrl } from './manifest'
import { canonicalUrl, chapterPath, localizedPath } from './public-pages'
import { varyByAccept } from './chapter-headers'

export async function chapterMarkdown(prefix: string, sectionId: string) {
  const lang = languageFromPrefix(prefix)
  const chapter = lang && (await loadChapter(sectionId, lang))
  if (!chapter) return new Response('Chapter not found', { status: 404 })
  const edges = contractHiddenNodes(chapter.section).edges.filter(isDrawnEdge)
  const markdown = renderChapterMarkdown(chapter.content, edges)
  return new Response(markdown, {
    headers: {
      'Content-Type': 'text/markdown; charset=utf-8',
      'Content-Signal': CONTENT_SIGNAL,
      'x-markdown-tokens': String(estimateMarkdownTokens(markdown)),
      Link: '<' + canonicalUrl(chapter.content.lang, chapterPath(sectionId)) + '>; rel="canonical"',
    },
  })
}

export function negotiateChapter(request: Request, params: { lang: string; route: string; page?: string }) {
  if (!prefersMarkdown(request.headers.get('accept'))) return
  const lang = languageFromPrefix(params.lang)
  const resolved = resolveGuideUrl(params.route, params.page)
  if (!lang || !resolved) return new Response('Chapter not found', { status: 404 })
  if (resolved.redirect) {
    const target = localizedPath(lang, chapterPath(resolved.sectionId))
    return new Response(null, { status: 307, headers: { Location: target + new URL(request.url).search } })
  }
  return chapterMarkdown(params.lang, resolved.sectionId)
}

export const chapterServer = {
  middleware: [varyByAccept],
  handlers: {
    GET: <T>({
      request,
      params,
      next,
    }: {
      request: Request
      params: { lang: string; route: string; page?: string }
      next: () => T
    }) => negotiateChapter(request, params) ?? next(),
  },
}
