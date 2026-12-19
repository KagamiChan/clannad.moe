import { createFileRoute } from '@tanstack/react-router'
import { contentRoute } from '../../../content/page'
import { timelineFilters } from '../../../content/timeline'
import { editorialHead } from '../../../seo'

export const Route = createFileRoute('/$lang/_site/timeline')({
  ...contentRoute('timeline'),
  validateSearch: (search: Record<string, unknown>): { category?: (typeof timelineFilters)[number] } => ({
    category: timelineFilters.find(key => key !== 'all' && key === search.category),
  }),
  head: editorialHead('timeline'),
})
