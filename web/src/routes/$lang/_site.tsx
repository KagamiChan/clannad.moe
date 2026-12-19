import { discoveryHeaders } from '../../agent-http'
import { llmsLink } from '../../public-pages'
import { createFileRoute, Outlet } from '@tanstack/react-router'
import { SiteShell } from '../../SiteShell'

export const Route = createFileRoute('/$lang/_site')({
  headers: () => discoveryHeaders(llmsLink),
  component: SiteLayout,
})

function SiteLayout() {
  const { lang } = Route.useRouteContext()
  return (
    <SiteShell lang={lang}>
      <Outlet />
    </SiteShell>
  )
}
