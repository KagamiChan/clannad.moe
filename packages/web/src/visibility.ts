export type Visibility = 'public' | 'spoilerProtected'
export type Purpose = 'display' | 'search'

export function permitted(visibility: Visibility, shield: boolean, purpose: Purpose | 'unlockedAchievement') {
  return visibility === 'public' || !shield || purpose === 'unlockedAchievement'
}

export function achievementVisibility(hidden: boolean): Visibility {
  return hidden ? 'spoilerProtected' : 'public'
}

export function endingNote(
  meta: { guideNote?: string; spoilerNote?: string } | undefined,
  shield: boolean,
  purpose: Purpose = 'display',
) {
  return meta?.guideNote ?? (permitted('spoilerProtected', shield, purpose) ? meta?.spoilerNote : undefined)
}

export function visibleText(item: { text: string; spoiler?: boolean }, shield: boolean, hidden: string) {
  return shield && item.spoiler ? hidden : item.text
}

export function visibleBadge(badge: { label: string; spoiler?: boolean }, shield: boolean, hidden: string) {
  return shield && badge.spoiler ? hidden : badge.label
}
