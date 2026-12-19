import { expect, type Page } from '@playwright/test'
import { readFileSync } from 'node:fs'

export async function waitForHydration(page: Page) {
  await expect(page.locator('.lang select')).toBeEnabled()
}

export function nodeIndex(locale: string): Record<string, { sectionId: string; text: string }> {
  return JSON.parse(readFileSync(new URL('../data/locales/' + locale + '/node-index.json', import.meta.url), 'utf8'))
}
