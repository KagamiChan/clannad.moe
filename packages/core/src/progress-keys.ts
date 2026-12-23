export const ORB_PROGRESS_PREFIX = 'orb:'
export const MAX_ORBS = 13
export const achievementKey = (id: string) => 'ach:' + id
export const plannerClearKey = (flag: number) => 'clear:' + flag

export function countOrbs(progress: readonly string[]): number {
  const slots = new Set<string>()
  for (const key of progress) {
    const match = /^orb:([1-9]|1[0-3])$/.exec(key)
    if (match) slots.add(match[1])
  }
  return slots.size
}

export function setOrbCount(progress: readonly string[], count: number): string[] {
  const next = progress.filter((key) => !key.startsWith(ORB_PROGRESS_PREFIX))
  const target = Number.isFinite(count) ? Math.max(0, Math.min(MAX_ORBS, Math.trunc(count))) : 0
  for (let i = 1; i <= target; i++) next.push(ORB_PROGRESS_PREFIX + i)
  return next
}

export function migrateProgress(progress: string[]): string[] {
  return [...new Set(progress.map((key) => key.replace(/^光玉 ([1-9]|1[0-3])$/, 'orb:$1')))]
}
