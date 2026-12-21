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

export function maskedBadgeLabel(
  key: string | undefined,
  shield: boolean,
  character: string,
  sectionId: string,
  purpose: Purpose = 'display',
) {
  if (permitted('spoilerProtected', shield, purpose)) return
  if (key === 'naoyuki') return character + ' A'
  if (key === 'ushio') return character + ' B'
  if (sectionId === 'after-story') {
    if (key === 'fuko') return character + ' C'
    if (key === 'kouko') return character + ' D'
  }
}
