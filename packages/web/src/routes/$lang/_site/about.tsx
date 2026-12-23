import { createFileRoute, getRouteApi } from '@tanstack/react-router'
import { aboutMdxComponents } from '../../../content/about-image'
import { ContentProse } from '../../../content/components'
import { contentLoader, contentPages } from '../../../content/page'
import { editorialHead } from '../../../seo'

export const Route = createFileRoute('/$lang/_site/about')({
  loader: contentLoader('about'),
  component: AboutPage,
  head: editorialHead('about'),
})

function AboutPage() {
  const { lang } = getRouteApi('/$lang').useRouteContext()
  return <ContentProse Content={contentPages.about[lang]} lang={lang} components={aboutMdxComponents} />
}
