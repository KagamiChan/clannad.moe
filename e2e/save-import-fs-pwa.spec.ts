import fs from 'node:fs'
import path from 'node:path'
import { chromium } from '@playwright/test'
import { syntheticGlobal } from '../scripts/test/save-fixture.ts'
import { test, expect } from './fixtures.ts'
import { CompanionPanel } from './pages/companion.ts'
import { GuidePage } from './pages/guide.ts'
import { populateSteamSaves, sampleGlobalFields } from './save-helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test.describe(() => {
  test.use({ viewport: { width: 1400, height: 1120 } })

  test('save import help details and empty folder fallback leave progress unchanged', async ({
    page,
    guide,
    companion,
    tempDir,
  }) => {
    const dir = path.join(tempDir, 'CLANNAD')
    const saves = path.join(dir, 'savedata_zh')
    fs.mkdirSync(saves, { recursive: true })
    fs.writeFileSync(path.join(saves, 'read.sav'), '')
    fs.writeFileSync(path.join(dir, 'ignore.txt'), 'ignored')
    await guide.gotoChapter('zh', 'after-story')
    await expect(page.locator('.node').first()).toBeVisible()
    await companion.open('progress')
    const help = page.locator('.save-import details').filter({ hasText: 'Proton' })
    await help.locator('summary').click()
    await expect(help).toHaveAttribute('open')
    await expect(help).toContainText('SAVEDATA/save999.sav')
    await expect(help).toContainText('savedata_zh/global.sav')
    const screens = process.env.CLANNAD_SAVE_SCREENSHOTS
    if (screens) {
      fs.mkdirSync(screens, { recursive: true })
      await page.screenshot({ path: path.join(screens, 'folder-import-idle.png') })
    }
    const before = await companion.readProgress()
    await page.evaluate(() =>
      Object.defineProperty(window, 'showDirectoryPicker', { value: undefined, configurable: true }),
    )
    const chooserPromise = page.waitForEvent('filechooser')
    await page.getByRole('button', { name: '选择存档文件夹' }).click()
    const chooser = await chooserPromise
    expect(
      await chooser.element().evaluate((input) => input instanceof HTMLInputElement && input.webkitdirectory),
    ).toBe(true)
    await chooser.setFiles(dir)
    await expect(page.locator('.save-error')).toBeVisible()
    expect(await companion.readProgress()).toEqual(before)
  })

  test('native directory picker traverses savedata read-only and ignores cancellation', async ({
    page,
    guide,
    companion,
  }) => {
    const fields = sampleGlobalFields()
    await guide.gotoChapter('zh', 'after-story')
    await expect(page.locator('.node').first()).toBeVisible()
    await companion.open('progress')
    const result = page.locator('.save-result')
    // A native read-only parent selection includes savedata, never unrelated subfolders.
    await page.evaluate(
      (bytes) => {
        const file = new File([new Uint8Array(bytes)], 'global.sav')
        const entry = { kind: 'file', name: file.name, getFile: async () => file }
        Object.defineProperty(window, 'showDirectoryPicker', {
          configurable: true,
          value: async ({ mode }: { mode: string }) => {
            if (mode !== 'read') throw new Error('Expected read-only picker')
            return {
              name: 'CLANNAD',
              async *values() {
                yield {
                  kind: 'directory',
                  name: 'savedata',
                  async *values() {
                    yield entry
                  },
                }
                yield {
                  kind: 'directory',
                  name: 'backup',
                  async *values() {
                    yield entry
                  },
                }
              },
            }
          },
        })
      },
      Array.from(syntheticGlobal(fields)),
    )
    await page.getByRole('button', { name: '选择存档文件夹' }).click()
    await companion.applySave()
    await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '11')
    await expect(result.locator('> p:has(code)')).toHaveText(/\b1\b/)
    await page.evaluate(() =>
      Object.defineProperty(window, 'showDirectoryPicker', {
        value: async () => {
          throw new DOMException('Canceled', 'AbortError')
        },
      }),
    )
    await page.getByRole('button', { name: '选择存档文件夹' }).click()
    await expect(page.locator('.save-error')).toHaveCount(0)
    await expect(result).toHaveText(/CLANNAD/, { useInnerText: true })
  })

  test('dropping a save directory imports its global record and slots', async ({ page, guide, companion, tempDir }) => {
    const dir = path.join(tempDir, 'CLANNAD')
    const saves = path.join(dir, 'savedata_zh')
    fs.mkdirSync(saves, { recursive: true })
    fs.writeFileSync(path.join(saves, 'read.sav'), '')
    fs.writeFileSync(path.join(dir, 'ignore.txt'), 'ignored')
    const { fields } = populateSteamSaves(saves)
    await guide.gotoChapter('zh', 'after-story')
    await expect(page.locator('.node').first()).toBeVisible()
    await companion.open('progress')
    const result = page.locator('.save-result')
    const slots = result.locator('[data-save-slot]')

    const before = await companion.readProgress()
    // Exercise Chromium's directory entries with a real folder drop.
    const client = await page.context().newCDPSession(page)
    const box = await companion.panel.boundingBox()
    if (!box) throw new Error('Save drop zone is missing')
    for (const type of ['dragEnter', 'dragOver', 'drop'] as const) {
      await client.send('Input.dispatchDragEvent', {
        type,
        x: box.x + 20,
        y: box.y + 20,
        data: { items: [], files: [dir], dragOperationsMask: 1 },
      })
    }
    await expect(result.locator('[data-review-save]')).toBeVisible()
    expect(await companion.readProgress()).toEqual(before)
    await expect(slots).toHaveCount(4)
    await expect(result.locator('> p:has(code)')).toHaveText(/\b6\b/)
    await expect(result.locator('> p code')).toHaveText('CLANNAD')
    await companion.applySave()
    await expect(result.locator('[data-save-school]')).toBeVisible()
    // The same global record has no changes only after the first sync.
    await companion.uploadGlobal('global.sav', fields)
    await expect(result.locator('[data-save-unchanged]')).toBeVisible()
  })
})

test.describe('Installed PWA', () => {
  // CDP installation requires a persistent profile in full Chromium.
  test.use({
    // The optional planner chunks have not been requested before going offline.
    expectedConsoleError: /^Failed to load resource: net::ERR_FAILED$/,
    context: async ({ tempDir, baseURL }, use) => {
      const context = await chromium.launchPersistentContext(tempDir, { channel: 'chromium', baseURL })
      try {
        await use(context)
      } finally {
        await context.close()
      }
    },
  })

  test('standalone launch imports a save offline and persists progress', async ({ context, origin: url }) => {
    const page = context.pages()[0]
    await page.goto('/en/guide/public/apr-14')
    await page.waitForFunction(() => !!navigator.serviceWorker.controller)
    const client = await context.newCDPSession(page)
    const manifestId = url + '/'
    await client.send('PWA.install', { manifestId, installUrlOrBundleUrl: page.url() })
    try {
      await client.send('PWA.changeAppUserSettings', { manifestId, displayMode: 'standalone' })
      const [app] = await Promise.all([context.waitForEvent('page'), client.send('PWA.launch', { manifestId })])
      await app.waitForFunction(() => matchMedia('(display-mode: standalone)').matches)
      await new GuidePage(app).gotoChapter('en', 'after-story')
      const installed = new CompanionPanel(app)
      await context.setOffline(true)
      const chapter = await app.reload()
      expect(await app.evaluate(() => navigator.onLine)).toBe(false)
      expect(chapter?.status()).toBe(200)
      expect(chapter?.fromServiceWorker()).toBe(true)
      await installed.open('progress')
      const fields = new Array<number>(120).fill(0)
      fields[0] = 11
      fields[1] = 1
      fields[22] = 1
      const writes: string[] = []
      app.on('request', (request) => {
        if (request.method() !== 'GET') writes.push(request.url())
      })
      await installed.uploadGlobal('offline.sav', fields)
      await expect(app.locator('.save-result[data-kind=global][data-file="offline.sav"]')).toBeVisible()
      await installed.panel.locator('[data-review-save]').click()
      await installed.panel.locator('[data-review-school] summary').click()
      await expect(installed.panel.locator('[data-review-school] li').first()).toHaveText(/\S/)
      await expect(installed.panel.locator('[data-review-school]')).not.toContainText('nagisa_')
      await installed.panel.locator('[data-apply-sync]').click()
      await expect(installed.orbSummary).toHaveAttribute('data-summary-orbs', '11')
      await test.step('Reload the standalone app without network access', async () => {
        await app.reload()
        await installed.open('progress')
        await expect(installed.orbSummary).toHaveAttribute('data-summary-orbs', '11')
        expect(await installed.readProgress()).toContain('Master')
        expect(writes).toEqual([])
      })
    } finally {
      await client.send('PWA.uninstall', { manifestId })
    }
  })
})
