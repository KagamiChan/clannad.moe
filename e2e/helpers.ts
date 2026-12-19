import { expect, type Page } from '@playwright/test'
import { CompanionPanel } from './pages/companion.ts'
import { readFileSync } from 'node:fs'

export async function waitForHydration(page: Page) {
  await expect(page.locator('.lang select')).toBeEnabled()
}

export function nodeIndex(locale: string): Record<string, { sectionId: string; text: string }> {
  return JSON.parse(readFileSync(new URL('../data/locales/' + locale + '/node-index.json', import.meta.url), 'utf8'))
}

export async function saveOfflineGuide(page: Page, label: string) {
  const section = page.locator('.offline-guide')
  await page.waitForFunction(() => !!navigator.serviceWorker.controller)
  await new CompanionPanel(page).open('progress')
  await section.getByRole('button', { name: label, exact: true }).click()
  await expect(page.locator('.offline-guide').getByRole('progressbar')).toBeAttached()
  await expect(page.locator('.offline-guide[data-saved=true][data-offline-state=available]')).toBeVisible({ timeout: 120_000 })
  await page.locator('.drawer .close').click()
}
