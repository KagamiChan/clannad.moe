import { createFileRoute } from '@tanstack/react-router'
import { contentRoute } from '../../../content/page'
import { editorialHead } from '../../../seo'

export const Route = createFileRoute('/$lang/_site/staff')({
  ...contentRoute('staff'),
  head: editorialHead('staff'),
})
