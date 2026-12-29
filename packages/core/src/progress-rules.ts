import { achievementKey } from './progress-keys.ts'
import {
  applySaveImport,
  applySchoolHistoryImport,
  reviewedSaveImport,
  type SaveChange,
  type SaveReport,
  countOrbs,
  FUKO_ENDINGS,
  orbKeys,
  STEAM_ACHIEVEMENTS,
  type SteamAchievement,
  type SteamAchievementId,
  describeSave,
  parseSaveFolder,
  isFreshSave,
  fukoClear,
  toggleProgressMark,
  toggleWish,
} from './save.ts'

export { STEAM_ACHIEVEMENTS, type SteamAchievement }
export const getSteamAchievement = (id: string) => STEAM_ACHIEVEMENTS.find((a) => a.id === id)
export const isSteamAchievementId = (v: unknown): v is SteamAchievementId =>
  typeof v === 'string' && Boolean(getSteamAchievement(v))
export { achievementKey }

export function createProgressRules(marks: Record<string, string>, wishes: readonly string[]) {
  const separateAchievements = STEAM_ACHIEVEMENTS.filter(
    (a) => a.kind !== 'target' || marks[a.targetId] === achievementKey(a.id),
  )

  function achievementTargetKey(a: SteamAchievement & { kind: 'target' }) {
    if (FUKO_ENDINGS.has(a.targetId)) return fukoClear
    return marks[a.targetId] ?? a.targetId
  }

  function toggleGoal(progress: string[], id: string) {
    if (wishes.includes(id)) return toggleWish(progress, id, wishes)
    const achievement = getSteamAchievement(id)
    if (!achievement) return toggleProgressMark(progress, marks[id] ?? id)
    const manual = achievementKey(id)
    if (achievement.kind !== 'target') return toggleProgressMark(progress, manual)
    const key = achievementTargetKey(achievement)
    const next = progress.filter((item) => item !== manual)
    if (progress.includes(manual) && !next.includes(key)) return next
    return toggleProgressMark(next, key)
  }

  function isAchievementUnlocked(a: SteamAchievement, progress: readonly string[]): boolean {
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
        return (
          countOrbs(progress) >= a.requiredOrbs || (a.requiredOrbs === 1 && progress.some((key) => orbKeys.has(key)))
        )
      case 'all-achievements':
        return otherAchievementsProgress(progress) === STEAM_ACHIEVEMENTS.length - 1
    }
  }

  function otherAchievementsProgress(progress: readonly string[]): number {
    return STEAM_ACHIEVEMENTS.filter((a) => a.kind !== 'all-achievements' && isAchievementUnlocked(a, progress)).length
  }

  function unlockedAchievementCount(progress: readonly string[]) {
    return STEAM_ACHIEVEMENTS.filter((a) => isAchievementUnlocked(a, progress)).length
  }

  function projectSaveReview(
    current: string[],
    school: SaveReport['import']['schoolHistory'],
    imported: SaveReport['import'],
    changes: SaveChange[],
    accepted: ReadonlySet<string>,
  ) {
    const kept = changes.filter((change) => change.conflict && !accepted.has(change.key))
    const selected = reviewedSaveImport(imported, new Set(kept.map((change) => change.key)))
    const next = applySaveImport(current, selected)
    const inferred = new Set<string>()
    for (const change of changes) {
      if (change.kind !== 'achievement' || change.after || !accepted.has(change.key)) continue
      const achievement = STEAM_ACHIEVEMENTS.find((a) => achievementKey(a.id) === change.key)!
      if (isAchievementUnlocked(achievement, next)) inferred.add(change.key)
    }
    return { kept, next, inferred, selected, school: applySchoolHistoryImport(school, selected) }
  }

  return {
    describeSave: describeSave.bind(null, separateAchievements),
    parseSaveFolder: parseSaveFolder.bind(null, separateAchievements),
    isFreshSave: isFreshSave.bind(null, separateAchievements),
    projectSaveReview,
    achievementTargetKey,
    toggleGoal,
    isAchievementUnlocked,
    otherAchievementsProgress,
    unlockedAchievementCount,
  }
}
