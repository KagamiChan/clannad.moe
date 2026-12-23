import { createFileRoute, getRouteApi, redirect } from '@tanstack/react-router'
import { sharedMdxComponents } from '../../../content/components'
import { HomeHero } from '../../../content/home-hero'
import { contentLoader, contentPages } from '../../../content/page'
import { editorialHead } from '../../../seo'

export const Route = createFileRoute('/$lang/_site/')({
  loader: contentLoader('home'),
  component: HomePage,
  head: editorialHead('home'),
  beforeLoad: ({ location }) => {
    if (!location.pathname.endsWith('/')) {
      const href = location.href.replace(/^(\/[^/?#]+)(?=[?#]|$)/, '$1/')
      throw redirect({ href, replace: true })
    }
  },
})

function HomePage() {
  const { lang } = getRouteApi('/$lang').useRouteContext()
  const Content = contentPages.home[lang]
  return (
    <HomeHero lang={lang}>
      <Content lang={lang} components={sharedMdxComponents} />
    </HomeHero>
  )
}
