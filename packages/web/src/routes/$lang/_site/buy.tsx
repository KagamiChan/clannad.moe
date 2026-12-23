import { createFileRoute, getRouteApi } from '@tanstack/react-router'
import { ContentProse } from '../../../content/components'
import { EditionCard, RelatedReleases } from '../../../content/edition-card'
import { contentLoader, contentPages } from '../../../content/page'
import { editorialHead } from '../../../seo'

const buyMdxComponents = {
  EditionCard,
  RelatedReleases,
}

export const Route = createFileRoute('/$lang/_site/buy')({
  loader: contentLoader('buy'),
  component: BuyPage,
  head: editorialHead('buy'),
})

function BuyPage() {
  const { lang } = getRouteApi('/$lang').useRouteContext()
  return <ContentProse Content={contentPages.buy[lang]} lang={lang} components={buyMdxComponents} />
}
