export type GuideSearch = { node?: string }

export function validateGuideSearch(search: Record<string, unknown>): GuideSearch {
  return {
    node: typeof search.node === 'string' && search.node ? search.node : undefined,
  }
}
