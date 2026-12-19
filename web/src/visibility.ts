export type Visibility = 'public' | 'spoilerProtected'
export type Purpose = 'display' | 'search'

export function permitted(visibility: Visibility, shield: boolean, purpose: Purpose | 'unlockedAchievement') {
  return visibility === 'public' || !shield || purpose === 'unlockedAchievement'
}

export function achievementVisibility(hidden: boolean): Visibility {
  return hidden ? 'spoilerProtected' : 'public'
}
