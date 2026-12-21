import { createFileRoute, notFound, Outlet, useChildMatches } from '@tanstack/react-router'
import { resolveGuideUrl } from '../../manifest'
import { Guide } from '../../Guide'

export const Route = createFileRoute('/$lang/guide')({
  beforeLoad: ({ matches, routeId }) => {
    if (matches.at(-1)?.routeId === routeId) throw notFound()
  },
  component: GuideLayout,
})

function GuideLayout() {
  const { lang } = Route.useRouteContext()
  const page = useChildMatches({ select: (matches) => matches[0] })
  if (!page || page.status === 'error' || page.status === 'notFound') return <Outlet />
  if (page.routeId === '/$lang/guide/intro') {
    return (
      <Guide lang={lang}>
        <Outlet />
      </Guide>
    )
  }
  if (page.routeId === '/$lang/guide/$route/' || page.routeId === '/$lang/guide/$route/$page') {
    if (!page.loaderData) {
      const { params } = page
      const pendingSectionId = resolveGuideUrl(params.route, 'page' in params ? params.page : undefined)?.sectionId
      return (
        <Guide lang={lang} pendingSectionId={pendingSectionId}>
          <Outlet />
        </Guide>
      )
    }
    const { section, content, steamMenus, nodeIndex } = page.loaderData
    return (
      <Guide
        lang={lang}
        section={section}
        chapter={content}
        node={page.search.node}
        steamMenus={steamMenus}
        nodeIndex={nodeIndex}
      >
        <Outlet />
      </Guide>
    )
  }
  return <Outlet />
}
