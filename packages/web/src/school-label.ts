export const SCHOOL_TITLE_FLAGS = [1, 4, 15, 30, 31] as const

export function schoolClearLabel(
  id: string,
  clears: Readonly<Record<number, string>> | undefined,
  sectionOf: ((id: string) => string) | undefined,
  routeLabel: (section: string) => string,
  displayTitle: (id: string) => string,
): string {
  if (!clears || !sectionOf || SCHOOL_TITLE_FLAGS.some((flag) => clears[flag] === id)) return displayTitle(id)
  return routeLabel(sectionOf(id))
}
