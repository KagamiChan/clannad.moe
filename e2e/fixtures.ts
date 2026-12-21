import { test as base, expect } from '@playwright/test'
import { mkdtemp, rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import path from 'node:path'
import { GuidePage } from './pages/guide.ts'
import { CompanionPanel } from './pages/companion.ts'
import { SearchDialog } from './pages/search.ts'

export { expect }

interface Fixtures {
  origin: string
  guide: GuidePage
  companion: CompanionPanel
  search: SearchDialog
  tempDir: string
  expectedConsoleError: RegExp | undefined
  runtimeErrors: void
}

export const test = base.extend<Fixtures>({
  origin: async ({ baseURL }, use) => {
    if (!baseURL) throw new Error('Worker preview URL is required')
    await use(baseURL)
  },
  guide: async ({ page }, use) => use(new GuidePage(page)),
  companion: async ({ page }, use) => use(new CompanionPanel(page)),
  search: async ({ page }, use) => use(new SearchDialog(page)),
  tempDir: async ({ browserName }, use) => {
    const dir = await mkdtemp(path.join(tmpdir(), 'clannad-test-' + browserName + '-'))
    try {
      await use(dir)
    } finally {
      await rm(dir, { recursive: true, force: true })
    }
  },
  expectedConsoleError: [undefined, { option: true }],
  runtimeErrors: [
    async ({ context, expectedConsoleError }, use) => {
      const errors: string[] = []
      context.on('weberror', (error) => errors.push(error.error().message))
      context.on('console', (message) => {
        if (message.type() === 'warning' && /hydrat/i.test(message.text())) errors.push(message.text())
        if (message.type() === 'error' && !expectedConsoleError?.test(message.text())) errors.push(message.text())
      })
      context.on('request', (request) => {
        if (/fonts\.googleapis\.com|fonts\.gstatic\.com/i.test(request.url())) errors.push(request.url())
      })
      await use()
      expect(errors).toEqual([])
    },
    { auto: true },
  ],
})
