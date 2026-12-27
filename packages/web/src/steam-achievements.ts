import { achievementKey } from '@clannad/core/progress-keys'
import { catalogFor } from './catalog.ts'
import catalog from '../../../data/steam-achievements.json' with { type: 'json' }
import endingFlags from './generated/ending-flags.json' with { type: 'json' }
import type { Lang } from '@clannad/core/language'
import { countOrbs, eventKeys, FUKO_ENDINGS, orbKeys, plannerClearKey, toggleProgressMark } from '@clannad/core/save'

type SteamAchievementId = `ACH_${string}`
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
export const getSteamAchievement = (id: string) => STEAM_ACHIEVEMENTS.find((a) => a.id === id)
export const isSteamAchievementId = (v: unknown): v is SteamAchievementId =>
  typeof v === 'string' && Boolean(getSteamAchievement(v))
export { achievementKey }
export const steamAchievementTitle = (a: SteamAchievement, lang: Lang) => catalogFor(lang).achievements[a.id].title
const steamAchievementDescription = (a: SteamAchievement, lang: Lang) => catalogFor(lang).achievements[a.id].description

export function achievementTargetKey(a: SteamAchievement & { kind: 'target' }) {
  if (a.independent) return achievementKey(a.id)
  const flag = (endingFlags as Record<string, number>)[a.targetId]
  return flag ? plannerClearKey(flag) : (eventKeys.get(a.targetId) ?? a.targetId)
}

export function toggleGoal(progress: string[], id: string) {
  const achievement = getSteamAchievement(id)
  if (!achievement) return toggleProgressMark(progress, id)
  const manual = achievementKey(id)
  if (achievement.kind !== 'target') return toggleProgressMark(progress, manual)
  const key = achievementTargetKey(achievement)
  const next = progress.filter((item) => item !== manual)
  if (progress.includes(manual) && !next.includes(key)) return next
  return toggleProgressMark(next, key)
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

export function presentAchievement(a: SteamAchievement, lang: Lang, progress: readonly string[]) {
  const unlocked = isAchievementUnlocked(a, progress)
  return {
    unlocked,
    title: steamAchievementTitle(a, lang),
    description: steamAchievementDescription(a, lang),
  }
}
