import type { NodeIndexEntry, Section } from '@clannad/core/types'
import type { ChapterContent } from '../../../chapter-types'
import { LoaderCircle } from 'lucide-react'
import { getRouteApi, notFound, redirect } from '@tanstack/react-router'
import { loadNodeIndex, loadSteamMenus, sliceNodeIndex } from '../../../data'
import { getCachedChapter, loadChapter, loadGuideSection } from '../../../chapter-content'
import { useContext, useState } from 'react'
import { localeSeparator, m, type Lang } from '../../../i18n'
import { resolveGuideUrl, sectionLink } from '../../../manifest'
import { site } from '../../../editorial'
import { GuideChartContext } from '../../../Guide'
import { Chart } from '../../../chart'

type NodeIndex = Record<string, NodeIndexEntry>

export function loadGuideChapter({
  params,
  context,
  deps,
}: {
  params: { route: string; page?: string }
  context: { lang: Lang }
  deps: { node: string }
}) {
  return loadGuideRoute(context.lang, params.route, params.page, deps.node)
}

export async function loadGuideRoute(
  lang: Lang,
  routeId: string,
  page: string | undefined,
  nodeId: string,
  ssr = import.meta.env.SSR,
) {
  const resolved = resolveGuideUrl(routeId, page)
  if (!resolved) throw notFound()
  if (resolved.redirect) {
    const target = sectionLink(resolved.sectionId, lang)
    throw redirect({
      ...target,
      search: nodeId ? { node: nodeId } : {},
      replace: true,
      resetScroll: false,
    })
  }

  const { sectionId } = resolved
  let section: Section
  let content: ChapterContent | null
  if (ssr) {
    const chapter = await loadChapter(sectionId, lang)
    if (!chapter) throw notFound()
    section = chapter.section
    content = chapter.content
  } else {
    const loaded = await loadGuideSection(sectionId, lang)
    if (!loaded) throw notFound()
    section = loaded
    content = getCachedChapter(sectionId, lang) ?? null
  }

  let steamMenus = null
  let nodeIndex: NodeIndex | null = null
  if (nodeId) {
    const node = section.nodes.find((candidate) => candidate.id === nodeId)
    if (node && ssr) {
      const [steam, index] = await Promise.all([loadSteamMenus(node, lang), loadNodeIndex(lang)])
      steamMenus = steam
      nodeIndex = sliceNodeIndex(section, node, steam, index)
    } else if (!node) {
      const owner = (await loadNodeIndex(lang)).get(nodeId)
      if (!owner || owner.sectionId !== section.sectionId) {
        throw redirect({
          ...sectionLink(owner?.sectionId ?? section.sectionId, lang),
          search: owner ? { node: nodeId } : {},
          resetScroll: false,
          replace: true,
        })
      }
    }
  }

  return { lang, section, content, steamMenus, nodeIndex }
}

export function GuideChapterPending() {
  const { lang } = getRouteApi('/$lang').useRouteContext()
  const [index] = useState(() => Math.floor(Math.random() * 4))
  const message = [
    m.ui_chapter_loading_orbs,
    m.ui_chapter_loading_wish,
    m.ui_chapter_loading_dango,
    m.ui_chapter_loading_hill,
  ][index]
  return (
    <div
      role="status"
      aria-busy="true"
      className="flex min-h-64 flex-1 items-center justify-center gap-2.5 px-6 py-12 text-sm text-[var(--ink-muted)]"
    >
      <LoaderCircle aria-hidden className="size-4 animate-spin text-[var(--accent-sky)] motion-reduce:animate-none" />
      {message({}, { locale: lang })}
    </div>
  )
}

export function GuideLoadErrorPage() {
  const { lang } = getRouteApi('/$lang').useRouteContext()
  const message = m.ui_load_failed({}, { locale: lang })
  return (
    <main className="book">
      <title>{`${message}${localeSeparator(lang)}${site}`}</title>
      <div className="load-error" role="alert">
        <span>{message}</span>
        <button type="button" onClick={() => location.reload()}>
          {m.ui_reload_page({}, { locale: lang })}
        </button>
      </div>
    </main>
  )
}

export function GuideChapter() {
  const props = useContext(GuideChartContext)!
  return <Chart key={props.data.sectionId} {...props} />
}
