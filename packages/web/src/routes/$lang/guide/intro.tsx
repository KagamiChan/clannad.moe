import { discoveryHeaders } from '../../../agent-http'
import { llmsLink } from '../../../public-pages'
import { createFileRoute } from '@tanstack/react-router'
import { GuideIntro } from '../../../guide-dialog'
import { loadCore } from '../../../i18n'
import { introHead } from '../../../seo'
import { GuideLoadErrorPage } from './-guide-page'

export const Route = createFileRoute('/$lang/guide/intro')({
  loader: async ({ context }) => {
    await loadCore(context.lang)
  },
  head: introHead,
  errorComponent: GuideLoadErrorPage,
  headers: () => discoveryHeaders(llmsLink),
  component: Introduction,
})

function Introduction() {
  const { lang } = Route.useRouteContext()
  return <GuideIntro lang={lang} />
}
