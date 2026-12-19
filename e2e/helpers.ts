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

export async function exportNode(url: string, path: string, nodeId: string): Promise<string> {
  const response = await fetch(url + path)
  expect(response.status, path).toBe(200)
  const markdown = await response.text()
  const from = markdown.indexOf('\n`' + nodeId + '` · ')
  expect(from >= 0, path + ' includes ' + nodeId).toBeTruthy()
  const end = markdown.indexOf('\n## ', from)
  return markdown
    .slice(from, end === -1 ? undefined : end)
    .replace(/\\([\\`*_[\]~|#!])/g, '$1')
    .replaceAll('&lt;', '<')
    .replaceAll('&gt;', '>')
    .replaceAll('&amp;', '&')
}

export function assertWordingInOrder(markdown: string, phrases: string[]) {
  let from = 0
  for (const phrase of phrases) {
    const at = markdown.indexOf(phrase, from)
    expect(at >= 0, 'Expected Markdown wording in guide order: ' + phrase).toBeTruthy()
    from = at + phrase.length
  }
}
