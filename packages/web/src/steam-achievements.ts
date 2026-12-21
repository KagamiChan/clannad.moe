import { achievementKey } from '@clannad/core/progress-keys'
import { catalogFor } from './catalog.ts'
import { achievementVisibility, permitted } from './visibility.ts'
import catalog from '../../../data/steam-achievements.json' with { type: 'json' }
import type { Lang } from '@clannad/core/language'
import { countOrbs, endingFlags, eventKeys, FUKO_ENDINGS, orbKeys, plannerClearKey } from '@clannad/core/save'

export { SIGLUS_ACHIEVEMENT_FLAG_KEYS } from '@clannad/core/save'

export type SteamAchievementId = `ACH_${string}`
export type SteamAchievement = {
  id: SteamAchievementId
  flag: number
  hidden: boolean
} & (
  | { kind: 'target'; targetId: string; independent?: true }
  | { kind: 'prologue'; nodeId: string }
  | { kind: 'orbs'; requiredOrbs: 1 | 13 }
  | { kind: 'all-achievements' }
)

// The repository validator checks the JSON and its planner references.
export const STEAM_ACHIEVEMENTS = catalog as readonly SteamAchievement[]
const hidden = STEAM_ACHIEVEMENTS.filter((a) => a.hidden)
export const getSteamAchievement = (id: string) => STEAM_ACHIEVEMENTS.find((a) => a.id === id)
export const isSteamAchievementId = (v: unknown): v is SteamAchievementId =>
  typeof v === 'string' && Boolean(getSteamAchievement(v))
export { achievementKey }
export const steamAchievementTitle = (a: SteamAchievement, lang: Lang) => catalogFor(lang).achievements[a.id].title
export const steamAchievementDescription = (a: SteamAchievement, lang: Lang) =>
  catalogFor(lang).achievements[a.id].description

export { orbKeys }

export function achievementTargetKey(a: SteamAchievement & { kind: 'target' }) {
  if (a.independent) return achievementKey(a.id)
  const flag = endingFlags.get(a.targetId)
  return flag ? plannerClearKey(flag) : (eventKeys.get(a.targetId) ?? a.targetId)
}

export function isAchievementUnlocked(a: SteamAchievement, progress: readonly string[]): boolean {
  if (progress.includes(achievementKey(a.id))) return true
  switch (a.kind) {
    case 'prologue':
      return false
    case 'target':
      return (
        progress.includes(achievementTargetKey(a)) ||
        (FUKO_ENDINGS.has(a.targetId) && progress.some((key) => FUKO_ENDINGS.has(key)))
      )
    case 'orbs':
      return countOrbs(progress) >= a.requiredOrbs || (a.requiredOrbs === 1 && progress.some((key) => orbKeys.has(key)))
    case 'all-achievements':
      return otherAchievementsProgress(progress) === STEAM_ACHIEVEMENTS.length - 1
  }
}

export function otherAchievementsProgress(progress: readonly string[]): number {
  return STEAM_ACHIEVEMENTS.filter((a) => a.kind !== 'all-achievements' && isAchievementUnlocked(a, progress)).length
}

export function unlockedAchievementCount(progress: readonly string[]) {
  return STEAM_ACHIEVEMENTS.filter((a) => isAchievementUnlocked(a, progress)).length
}

export function presentAchievement(a: SteamAchievement, lang: Lang, shield: boolean, progress: readonly string[]) {
  const unlocked = isAchievementUnlocked(a, progress)
  const masked = !permitted(achievementVisibility(a.hidden), shield, unlocked ? 'unlockedAchievement' : 'display')
  if (!masked)
    return {
      masked,
      unlocked,
      title: steamAchievementTitle(a, lang),
      description: steamAchievementDescription(a, lang),
    }
  const index = hidden.findIndex((item) => item.id === a.id) + 1
  const { title, description } = catalogFor(lang).hiddenAchievement
  return {
    masked,
    unlocked,
    title: title + ' #' + index,
    description,
  }
}
