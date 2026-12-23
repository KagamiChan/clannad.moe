import { createFileRoute, getRouteApi } from '@tanstack/react-router'
import { ContentProse } from '../../../content/components'
import { contentLoader, contentPages } from '../../../content/page'
import { validateTimelineSearch } from '../../../content/timeline-filters'
import { TimelineFilterContext, TimelineList, type TimelineFilter } from '../../../content/timeline-list'
import { editorialHead } from '../../../seo'

const timelineMdxComponents = {
  TimelineList,
}

export const Route = createFileRoute('/$lang/_site/timeline')({
  loader: contentLoader('timeline'),
  component: TimelinePage,
  validateSearch: validateTimelineSearch,
  head: editorialHead('timeline'),
})

function TimelinePage() {
  const { lang } = getRouteApi('/$lang').useRouteContext()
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
      <ContentProse Content={contentPages.timeline[lang]} lang={lang} components={timelineMdxComponents} />
    </TimelineFilterContext>
  )
}
