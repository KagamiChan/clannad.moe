import catalog from '../../data/steam-achievements.json' with { type: 'json' }
import type { Lang } from './language.ts'
import { countOrbs, FUKO_ENDINGS, plannerClearKey } from './save.ts'

export { SIGLUS_ACHIEVEMENT_FLAG_KEYS } from './save.ts'

export type SteamAchievementId = `ACH_${string}`
export type SteamAchievement = {
  id: SteamAchievementId
  flag: number
  hidden: boolean
} & Record<Lang, { title: string; description: string }> & (
  | { kind: 'target'; targetId: string; clearFlag?: number }
  | { kind: 'prologue'; nodeId: string }
  | { kind: 'orbs'; requiredOrbs: 1 | 13 }
  | { kind: 'all-achievements' }
)

// The repository validator checks the JSON and its planner references.
export const STEAM_ACHIEVEMENTS = catalog as readonly SteamAchievement[]
const hidden = STEAM_ACHIEVEMENTS.filter(a => a.hidden)
export const getSteamAchievement = (id: string) => STEAM_ACHIEVEMENTS.find(a => a.id === id)
export const isSteamAchievementId = (v: unknown): v is SteamAchievementId =>
  typeof v === 'string' && Boolean(getSteamAchievement(v))
export const achievementKey = (id: SteamAchievementId) => 'ach:' + id
export const steamAchievementTitle = (a: SteamAchievement, lang: Lang) => a[lang].title
export const steamAchievementDescription = (a: SteamAchievement, lang: Lang) => a[lang].description

// Also needed on the home page, where the planner graph is not loaded.
export const TARGET_CLEAR_FLAG: Record<string, number> = {
  nagisa_2010: 1, tomoyo_0950: 3, fujibayashi_0680: 4, kotomi_0950: 5, yukine_0620: 6,
  after_story_0590: 7, sunohara_0560: 9, kappei_0270: 12, misae_0140: 13,
  nagisa_1710: 15, after_story_1740: 43,
}
export const orbKeys = new Set([3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 30, 31, 33].map(plannerClearKey))

export function achievementTargetKey(a: SteamAchievement & { kind: 'target' }) {
  if (a.id === 'ACH_GAMEBOOK' || a.id === 'ACH_JET_SAITOU') return achievementKey(a.id)
  const flag = a.clearFlag ?? TARGET_CLEAR_FLAG[a.targetId]
  if (flag) return plannerClearKey(flag)
  if (a.id === 'ACH_FUKO_MASTER') return 'Master'
  if (a.id === 'ACH_TOMOYO_FINAL_WEAPON') return '64HIT'
  return a.targetId
}

export function isAchievementUnlocked(a: SteamAchievement, progress: readonly string[]): boolean {
  if (progress.includes(achievementKey(a.id))) return true
  switch (a.kind) {
    case 'prologue': return false
    case 'target': return progress.includes(achievementTargetKey(a)) ||
      (a.id === 'ACH_FUKO' && progress.some(key => FUKO_ENDINGS.has(key)))
    case 'orbs': return countOrbs(progress) >= a.requiredOrbs ||
      (a.requiredOrbs === 1 && progress.some(key => orbKeys.has(key)))
    case 'all-achievements': return otherAchievementsProgress(progress) === STEAM_ACHIEVEMENTS.length - 1
  }
}

export function otherAchievementsProgress(progress: readonly string[]): number {
  return STEAM_ACHIEVEMENTS.filter(a => a.kind !== 'all-achievements' && isAchievementUnlocked(a, progress)).length
}

export function unlockedAchievementCount(progress: readonly string[]) {
  return STEAM_ACHIEVEMENTS.filter(a => isAchievementUnlocked(a, progress)).length
}

export function presentAchievement(a: SteamAchievement, lang: Lang, shield: boolean, progress: readonly string[]) {
  const unlocked = isAchievementUnlocked(a, progress)
  const masked = shield && a.hidden && !unlocked
  if (!masked) return {
    masked, unlocked, title: steamAchievementTitle(a, lang), description: steamAchievementDescription(a, lang),
  }
  const index = hidden.findIndex(item => item.id === a.id) + 1
  const title = { 'zh-CN': '隐藏成就', en: 'Hidden Achievement', ja: '隠し実績' }
  const description = {
    'zh-CN': '未解锁的隐藏成就，解锁或关闭防剧透后显示',
    en: 'Locked hidden achievement. Unlock it or turn off Spoiler Shield to reveal.',
    ja: '未解除の隠し実績。解除するかネタバレ防止をオフにすると表示されます。',
  }
  return {
    masked, unlocked,
    title: title[lang] + ' #' + index,
    description: description[lang],
  }
}
