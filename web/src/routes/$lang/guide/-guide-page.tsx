import { LoaderCircle } from 'lucide-react'
import { getRouteApi, notFound, redirect, useNavigate, useRouterState } from '@tanstack/react-router'
import { loadNodeIndex, loadSteamMenus } from '../../../data'
import { getCachedChapter, loadChapter, loadPresentedSection } from '../../../chapter-content'
import { useContext, useEffect, useState } from 'react'
import { m, type Lang } from '../../../i18n'
import { resolveGuideUrl, sectionLink } from '../../../manifest'
import { GuideChartContext } from '../../../Guide'
import { Chart } from '../../../chart'

type NodeIndex = Record<string, { sectionId: string; text: string }>

export async function loadGuideRoute(
  lang: Lang,
  routeId: string,
  page: string | undefined,
  nodeId: string,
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
  const chapter = import.meta.env.SSR
    ? await loadChapter(sectionId, lang)
    : {
        section: await loadPresentedSection(sectionId, lang),
        content: getCachedChapter(sectionId, lang) ?? null,
      }
  if (!chapter) throw notFound()
  const { section, content } = chapter

  let steamMenus = null
  let nodeIndex: NodeIndex | null = null
  if (nodeId) {
    const node = section.nodes.find((candidate) => candidate.id === nodeId)
    if (node && import.meta.env.SSR) {
      const [steam, index] = await Promise.all([
        loadSteamMenus(node.id, lang),
        loadNodeIndex(lang),
      ])
      steamMenus = steam
      nodeIndex = Object.fromEntries(index)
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
    <div role="status" aria-busy="true"
      className="flex min-h-64 flex-1 items-center justify-center gap-2.5 px-6 py-12 text-sm text-[var(--ink-muted)]">
      <LoaderCircle aria-hidden className="size-4 animate-spin text-[var(--accent-sky)] motion-reduce:animate-none" />
      {message({}, { locale: lang })}
    </div>
  )
}

export function GuideLoadErrorPage() {
  const { lang } = getRouteApi('/$lang').useRouteContext()
  return (
    <main className="book">
      <div className="load-error" role="alert">
        <span>{m.ui_load_failed({}, { locale: lang })}</span>
        <button type="button" onClick={() => location.reload()}>
          {m.ui_reload_page({}, { locale: lang })}
        </button>
      </div>
    </main>
  )
}

export function GuideChapter() {
  const props = useContext(GuideChartContext)!
  const { data, lang, focus } = props
  const navigate = useNavigate()
  // Wait for the destination chapter before upgrading its fragment to a node query.
  const hash = useRouterState({ select: state => state.status === 'idle' ? state.location.hash : '' })
  useEffect(() => {
    if (!hash || hash === 'main') return
    void navigate({
      ...sectionLink(data.sectionId, lang),
      search: { node: focus || hash },
      hash: '',
      replace: true,
      resetScroll: false,
    })
  }, [data.sectionId, lang, navigate, focus, hash])
  return <Chart key={data.sectionId} {...props} />
}
