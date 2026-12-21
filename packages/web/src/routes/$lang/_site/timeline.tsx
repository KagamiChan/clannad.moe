import { createFileRoute } from '@tanstack/react-router'
import { contentRoute } from '../../../content/page'
import { timelineFilters } from '../../../content/timeline'
import { TimelineFilterContext, type TimelineFilter } from '../../../content/timeline-list'
import { editorialHead } from '../../../seo'

const { loader, component: TimelineContent } = contentRoute('timeline')

export const Route = createFileRoute('/$lang/_site/timeline')({
  loader,
  component: TimelinePage,
  validateSearch: (search: Record<string, unknown>): { category?: TimelineFilter } => ({
    category: timelineFilters.find((key) => key !== 'all' && key === search.category),
  }),
  head: editorialHead('timeline'),
})

function TimelinePage() {
  const { category: filter = 'all' } = Route.useSearch()
  const navigate = Route.useNavigate()
  function setFilter(category: TimelineFilter) {
    if (category === filter) return
    void navigate({
      search: (previous) => ({ ...previous, category: category === 'all' ? undefined : category }),
      hash: true,
      resetScroll: false,
    })
  }

  return (
    <TimelineFilterContext value={[filter, setFilter]}>
      <TimelineContent />
    </TimelineFilterContext>
  )
}
