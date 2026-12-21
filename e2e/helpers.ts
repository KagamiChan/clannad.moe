import { expect, type Page } from '@playwright/test'
import { loadGuide } from '../scripts/planner/guide-loader.ts'

export async function waitForHydration(page: Page) {
  await expect(page.locator('.lang select')).toBeEnabled()
}

let guide: ReturnType<typeof loadGuide> | undefined
export function nodeIndex(locale: string) {
  return (guide ??= loadGuide()).buildNodeIndex(locale)
}
