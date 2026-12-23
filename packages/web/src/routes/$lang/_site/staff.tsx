import { createFileRoute, getRouteApi } from '@tanstack/react-router'
import { ContentProse } from '../../../content/components'
import { contentLoader, contentPages } from '../../../content/page'
import { editorialHead } from '../../../seo'

export const Route = createFileRoute('/$lang/_site/staff')({
  loader: contentLoader('staff'),
  component: StaffPage,
  head: editorialHead('staff'),
})

function StaffPage() {
  const { lang } = getRouteApi('/$lang').useRouteContext()
  return <ContentProse Content={contentPages.staff[lang]} lang={lang} />
}
