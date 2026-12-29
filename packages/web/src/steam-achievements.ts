import { catalogFor } from './catalog.ts'
import bindings from './generated/progress-bindings.json' with { type: 'json' }
import type { Lang } from '@clannad/core/language'
import { createProgressRules, type SteamAchievement } from '@clannad/core/progress-rules'
export {
  STEAM_ACHIEVEMENTS,
  getSteamAchievement,
  isSteamAchievementId,
  achievementKey,
  type SteamAchievement,
} from '@clannad/core/progress-rules'

export const {
  describeSave,
  parseSaveFolder,
  isFreshSave,
  projectSaveReview,
  achievementTargetKey,
  toggleGoal,
  isAchievementUnlocked,
  otherAchievementsProgress,
  unlockedAchievementCount,
} = createProgressRules(bindings.marks, bindings.wishes)

export const steamAchievementTitle = (a: SteamAchievement, lang: Lang) => catalogFor(lang).achievements[a.id].title
const steamAchievementDescription = (a: SteamAchievement, lang: Lang) => catalogFor(lang).achievements[a.id].description

export function presentAchievement(a: SteamAchievement, lang: Lang, progress: readonly string[]) {
  const unlocked = isAchievementUnlocked(a, progress)
  return {
    unlocked,
    title: steamAchievementTitle(a, lang),
    description: steamAchievementDescription(a, lang),
  }
}
