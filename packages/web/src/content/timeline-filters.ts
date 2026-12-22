export const timelineFilters = ['all', 'games', 'anime', 'audio', 'print'] as const

export function validateTimelineSearch(search: Record<string, unknown>): { category?: (typeof timelineFilters)[number] } {
  return { category: timelineFilters.find((key) => key !== 'all' && key === search.category) }
}
