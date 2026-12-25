import { test, expect } from './fixtures.ts'
import { nodeIndex } from './helpers.ts'
import fs from 'node:fs'
import { GuidePage } from './pages/guide.ts'
import { CompanionPanel } from './pages/companion.ts'
import path from 'node:path'
import { chromium, type Locator, type Page } from '@playwright/test'
import { AFTER_STORY_CLEAR_FLAGS, countOrbs, describeSave, parseSaveBuffer } from '@clannad/core/save'
import type { SaveReport } from '@clannad/core/save'
import {
  makeRealLiveGlobalSave,
  makeRealLiveSlotSave,
  makeRealLiveSystemSave,
  syntheticGlobal,
  syntheticSlot,
} from '../scripts/test/save-fixture.ts'

declare global {
  interface Window {
    __arrayBufferCalls: number
    releaseSaveRead: () => void
  }
}

interface Language {
  prefix: 'zh' | 'en' | 'ja'
  orbLabel: string
  met: string
}

const LANGS: Language[] = [
  { prefix: 'zh', orbLabel: '当前光玉数', met: '游玩进度已确认' },
  { prefix: 'en', orbLabel: 'Current Light Orbs', met: 'Confirmed by your progress' },
  { prefix: 'ja', orbLabel: '現在の光の玉の数', met: 'プレイ記録で確認済み' },
]
const FULL_ORBS = Array.from({ length: 13 }, (_, index) => 'orb:' + (index + 1))

function isSubset(required: readonly string[], actual: readonly string[]): boolean {
  return required.every((key) => actual.includes(key))
}

async function gotoSection(
  guide: GuidePage,
  companion: CompanionPanel,
  sectionId: string,
  lang: Language,
  orbs: number,
  node = '',
): Promise<void> {
  await guide.gotoChapter(lang.prefix, sectionId, node)
  await companion.open('progress')
  await expect(
    guide.page.getByLabel(lang.orbLabel, { exact: true }),
    `localized orb control in ${lang.prefix}`,
  ).toHaveCount(1)
  await expect(companion.orbInput()).toHaveValue(String(orbs))
  await guide.closeDrawer()
}

async function assertNodeMet(page: Page, nodeId: string, expected: boolean, metLabel: string): Promise<void> {
  const node = page.locator(`.node[data-node="${nodeId}"]`)
  await expect(node).toBeVisible()
  if (expected) await expect(node).toHaveAttribute('data-met', 'true')
  else await expect(node).not.toHaveAttribute('data-met')
  if (expected) {
    await expect(node.locator('.node-met-mark'), `localized met indicator on ${nodeId}`).toHaveAttribute(
      'aria-label',
      metLabel,
    )
  } else {
    await expect(node.locator('.node-met-mark')).toHaveCount(0)
  }
}

async function assertFacts(result: Locator, report: SaveReport): Promise<void> {
  for (const fact of report.facts) {
    await expect(result.locator(`[data-fact="${fact.key}"]`), `verified ${fact.key} value`).toHaveAttribute(
      'data-value',
      fact.value,
    )
  }
}

async function instrumentArrayBuffer(page: Page): Promise<void> {
  await page.evaluate(() => {
    const original = File.prototype.arrayBuffer
    window.__arrayBufferCalls = 0
    File.prototype.arrayBuffer = function arrayBuffer() {
      window.__arrayBufferCalls += 1
      return original.call(this)
    }
  })
}

test.use({ viewport: { width: 1440, height: 900 } })

test('Steam upload persists achievement progress', async ({ page, guide, companion }) => {
  const keys = [
    'ach:ACH_PROLOGUE',
    'ach:ACH_SCENARIO_CLEAR',
    'ach:ACH_FIRST_LIGHT',
    'ach:ACH_ALL_LIGHTS',
    'ach:ACH_GAMEBOOK',
    'ach:ACH_JET_SAITOU',
  ]
  await guide.gotoChapter('zh', 'public/apr-14')
  await expect(page.locator('.node').first()).toBeVisible()
  await companion.open('progress')
  const flags = Array.from({ length: 123 }, (_, i) => ([101, 102, 114, 115, 120, 121].includes(i) ? 1 : 0))
  await companion.uploadSaves({
    name: 'global.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from(syntheticGlobal(flags)),
  })
  await expect(page.locator('.save-result[data-file="global.sav"]')).toBeVisible()
  await companion.applySave()
  expect((await companion.readProgress()).sort()).toEqual(keys.sort())
  await page.getByRole('button', { name: '按最新进度推荐下一条路线' }).click()
  const recommendations = companion.panel.locator('[data-smart-next=school]')
  await expect(recommendations.locator('[data-recommend-target]').first()).toBeFocused()
  await expect(recommendations.locator('[data-recommend-target]').first()).toBeInViewport()
})

test.describe(() => {
  test.use({ viewport: { width: 1400, height: 1120 } })

  test('RealLive folder, system file rejection and slot navigation', async ({ page, guide, companion, tempDir }) => {
    const saves = path.join(tempDir, 'SAVEDATA')
    fs.mkdirSync(saves)
    const unlocked = Object.fromEntries(AFTER_STORY_CLEAR_FLAGS.map((flag) => [flag, 1]))
    fs.writeFileSync(
      path.join(saves, 'save999.sav'),
      makeRealLiveGlobalSave({
        ...unlocked,
        0: 11,
        16: 1,
        35: 1,
        42: 1,
        56: 1,
        1010: 64,
        102: 0x21000404,
        117: 1,
        120: 1,
      }),
    )
    fs.writeFileSync(path.join(saves, 'save000.sav'), makeRealLiveSlotSave())
    fs.writeFileSync(path.join(saves, 'SIGLUSENGINE_STEAM.sav'), makeRealLiveSystemSave())
    fs.writeFileSync(path.join(saves, 'read.sav'), '')
    await guide.gotoChapter('zh', 'after-story')
    await expect(page.locator('.node').first()).toBeVisible()
    await companion.open('progress')
    await page.locator('.save-import input[webkitdirectory]').setInputFiles(saves)
    const result = page.locator('.save-result[data-file="save999.sav"]')
    await expect(result.locator('[data-save-slot="save000.sav"] button')).toBeVisible()
    expect(await companion.readProgress()).toEqual([])
    await companion.applySave()
    await expect(result.locator('[data-save-school]')).toBeVisible()
    await expect(companion.orbInput()).toHaveValue('11')
    const progress = await companion.readProgress()
    expect(isSubset(['64HIT', 'fujibayashi_0490', 'after_story_1860', 'gunfight_0760'], progress)).toBeTruthy()
    expect(!progress.includes('Master') && !progress.includes('apr20_0360')).toBeTruthy()
    await expect(result.locator('[data-save-target]')).toHaveCount(3)
    await expect(result).toHaveText(/read\.sav/, { useInnerText: true })
    const slot = result.locator('[data-save-slot="save000.sav"]')
    await expect(slot.getByRole('button')).toBeVisible()
    const screens = process.env.CLANNAD_SAVE_SCREENSHOTS
    if (screens) {
      fs.mkdirSync(screens, { recursive: true })
      await result.evaluate((element) => element.scrollIntoView({ block: 'center' }))
      await page.screenshot({ path: path.join(screens, 'reallive-folder-import.png') })
    }
    await companion.open('plan')
    await companion.openCatalog()
    await page.getByRole('button', { name: /^光玉（/ }).click()
    await companion.pickTarget('after_story_0630')
    await expect(page.locator('.planner-panel[data-plan-status=reachable]')).toBeVisible()
    await expect(page.locator('[data-plan-history=nagisa_1780]')).toHaveCount(0)
    await companion.open('progress')
    await slot.locator('button').click()
    await expect(page).toHaveURL(/guide\/public\/apr-16/)
    await expect(page.locator('.node.focused[data-node="apr16_0010"]')).toBeVisible()
    await companion.open('progress')
    await companion.uploadSaves(path.join(saves, 'SIGLUSENGINE_STEAM.sav'))
    await expect(page.locator('.save-error')).toBeVisible()
    expect(await companion.readProgress()).toEqual(progress)
    await companion.uploadSaves(path.join(saves, 'save000.sav'))
    await expect(page.locator('.save-result[data-kind="slot"] button')).toBeVisible()
    expect(await companion.readProgress()).toEqual(progress)
  })
})

test.describe(() => {
  test.use({ viewport: { width: 1400, height: 1120 } })

  test('dropping loose files asks for a folder and preserves progress', async ({ page, guide, companion }) => {
    await guide.gotoChapter('zh', 'after-story')
    await companion.open('progress')
    await companion.editProgress()
    await companion.orbInput().fill('7')
    const before = await companion.readProgress()
    await companion.panel.evaluate(
      (panel, { english, chinese }) => {
        const dataTransfer = new DataTransfer()
        dataTransfer.items.add(new File([new Uint8Array(english)], 'SAVE999.SAV'))
        dataTransfer.items.add(new File([new Uint8Array(chinese)], 'global.sav'))
        panel.dispatchEvent(new DragEvent('drop', { bubbles: true, dataTransfer }))
      },
      { english: Array.from(makeRealLiveGlobalSave({ 0: 3 })), chinese: Array.from(syntheticGlobal([11])) },
    )
    await expect(page.locator('.save-error')).toHaveText(/\S/)
    await expect(companion.orbInput()).toHaveValue('7')
    expect(await companion.readProgress()).toEqual(before)
  })

  test('a mixed parent requires an explicit edition before syncing progress', async ({
    page,
    guide,
    companion,
    tempDir,
  }) => {
    const root = path.join(tempDir, 'CLANNAD')
    const english = path.join(root, 'savedata')
    const chinese = path.join(root, 'savedata_zh')
    fs.mkdirSync(english, { recursive: true })
    fs.mkdirSync(chinese)
    fs.writeFileSync(path.join(english, 'save999.sav'), makeRealLiveGlobalSave({ 0: 3 }))
    const fields = new Array<number>(123).fill(0)
    fields[0] = 11
    fs.writeFileSync(path.join(chinese, 'global.sav'), syntheticGlobal(fields))

    await guide.gotoChapter('zh', 'after-story')
    await companion.open('progress')
    await companion.editProgress()
    await companion.orbInput().fill('7')
    const before = await companion.readProgress()
    const input = page.locator('.save-import input[webkitdirectory]')
    await input.setInputFiles(root)
    await expect(page.locator('.save-error')).toHaveText(/\S/)
    await expect(page.locator('.save-result')).toHaveCount(0)
    await expect(companion.orbInput()).toHaveValue('7')
    expect(await companion.readProgress()).toEqual(before)

    await input.setInputFiles(english)
    await companion.applySave()
    await expect(companion.orbInput()).toHaveValue('3')
    await expect(page.locator('.save-error')).toHaveCount(0)
    await input.setInputFiles(chinese)
    await companion.applySave()
    await expect(companion.orbInput()).toHaveValue('11')
  })

  function sampleGlobalFields() {
    const fields = new Array<number>(123).fill(0)
    fields[0] = 11
    for (const flag of [...AFTER_STORY_CLEAR_FLAGS, 35, 42, 113, 120, 122, 56, 62]) fields[flag] = 1
    return fields
  }

  function populateSteamSaves(saves: string) {
    const fields = sampleGlobalFields()
    fs.writeFileSync(path.join(saves, 'global.sav'), syntheticGlobal(fields))
    fs.writeFileSync(path.join(saves, '0000.sav'), syntheticSlot(0, 0, 'seen3415', '４月１５日（周二）'))
    const recent = syntheticSlot(0, 0, 'seen0420')
    new DataView(recent.buffer).setInt32(28, 45, true)
    for (const name of ['0001.sav', '0002.sav', '0003.sav']) fs.writeFileSync(path.join(saves, name), recent)
    return { fields, recent }
  }

  test('Steam folder upload validates empty folders, imports saves, jumps to slots, and resets on fresh save', async ({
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
    const input = page.locator('.save-import input[webkitdirectory][multiple]')
    const screens = process.env.CLANNAD_SAVE_SCREENSHOTS
    if (screens) {
      fs.mkdirSync(screens, { recursive: true })
      await page.screenshot({ path: path.join(screens, 'folder-import-idle.png') })
    }
    const before = await companion.readProgress()
    await page.evaluate(() =>
      Object.defineProperty(window, 'showDirectoryPicker', { value: undefined, configurable: true }),
    )
    const chooser = page.waitForEvent('filechooser')
    await page.getByRole('button', { name: '选择存档文件夹' }).click()
    await (await chooser).setFiles(dir)
    await expect(page.locator('.save-error')).toBeVisible()
    expect(await companion.readProgress()).toEqual(before)

    populateSteamSaves(saves)
    await input.setInputFiles(dir)
    const result = page.locator('.save-result')
    await companion.applySave()
    await expect(result.locator('[data-save-school]')).toBeVisible()
    await expect(companion.orbInput()).toHaveValue('11')
    const progress = await companion.readProgress()
    expect(
      isSubset(
        AFTER_STORY_CLEAR_FLAGS.map((flag) => 'clear:' + flag),
        progress,
      ),
    ).toBeTruthy()
    expect(
      isSubset(['after_story_1860', 'gunfight_0760', 'fujibayashi_0490', 'ach:ACH_GAMEBOOK', 'apr23_0560'], progress),
    ).toBeTruthy()
    const school = await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:plannerHistory')!).school)
    expect(Object.keys(school).length).toBe(10)
    expect(school.nagisa_1780).toBe('nagisa_1790')
    expect(school.apr20_0210).toBe('apr20_0230')
    await expect(result.locator('[data-save-target]')).toHaveCount(4)
    const ending = result.locator('[data-save-target="after_story_1860"]')
    await expect(ending).toBeVisible()
    await expect(ending).toHaveText(/\S/)
    await expect(ending).not.toContainText('after_story_1860')
    await expect(result.locator('> p:has(code)')).toHaveText(/\b6\b/)
    await expect(result.locator('> p code')).toHaveText('CLANNAD')
    await expect(result).toHaveText(/read\.sav/, { useInnerText: true })
    const slots = result.locator('[data-save-slot]')
    await expect(slots.locator('button')).toHaveCount(4)
    await expect(slots.last()).toHaveAttribute('data-save-slot', '0000.sav')
    await expect(slots.first()).toHaveText(/seen0420/, { useInnerText: true })
    const april15 = slots.filter({ hasText: 'seen3415' }).locator('button')
    await expect(april15).toBeVisible()
    if (screens) {
      await result.evaluate((element) => element.scrollIntoView({ block: 'center' }))
      await page.screenshot({ path: path.join(screens, 'folder-import-result.png') })
    }
    await companion.open('plan')
    await companion.openCatalog()
    await page.getByRole('button', { name: /^光玉（/ }).click()
    await companion.pickTarget('after_story_0630')
    await expect(page.locator('.planner-panel[data-plan-status=reachable]')).toBeVisible()
    await expect(page.locator('[data-plan-history=nagisa_1780]')).toHaveCount(0)
    await companion.open('progress')
    await april15.click()
    await expect(page).toHaveURL(/guide\/public\/apr-15/)
    // The URL changes before the new chapter replaces the previous drawer and its file input.
    await expect(page.locator('.node.focused[data-node="apr15_0010"]')).toBeVisible()
    await companion.open('progress')
    await companion.uploadSaves({
      name: 'fresh.sav',
      mimeType: 'application/octet-stream',
      buffer: Buffer.from(syntheticGlobal(new Array(123).fill(0))),
    })
    await companion.panel.locator('[data-review-save]').click()
    await expect(result.locator('[data-review-school]')).toHaveCount(1)
    for (const keep of await result.locator('[data-keep-local]').all()) await keep.uncheck()
    await result.locator('[data-apply-sync]').click()
    await expect(result.locator('[data-save-blank="true"]')).toBeVisible()
    await expect(result).toHaveAttribute('data-file', 'fresh.sav')
    await expect(result.locator('[data-save-school]')).toHaveCount(0)
    await expect(companion.orbInput()).toHaveValue('0')
    expect(
      await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:plannerHistory')!).school),
    ).toBeUndefined()
    expect(!(await companion.readProgress()).includes('after_story_1860')).toBeTruthy()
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
    await expect(companion.orbInput()).toHaveValue('11')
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
    await companion.uploadSaves({
      name: 'global.sav',
      mimeType: 'application/octet-stream',
      buffer: Buffer.from(syntheticGlobal(fields)),
    })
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
      await installed.uploadSaves({
        name: 'offline.sav',
        mimeType: 'application/octet-stream',
        buffer: Buffer.from(syntheticGlobal(fields)),
      })
      await expect(app.locator('.save-result[data-kind=global][data-file="offline.sav"]')).toBeVisible()
      await installed.panel.locator('[data-review-save]').click()
      await installed.panel.locator('[data-review-school] summary').click()
      await expect(installed.panel.locator('[data-review-school] li').first()).toHaveText(/\S/)
      await expect(installed.panel.locator('[data-review-school]')).not.toContainText('nagisa_')
      await installed.panel.locator('[data-apply-sync]').click()
      await expect(installed.orbInput()).toHaveValue('11')
      await test.step('Reload the standalone app without network access', async () => {
        await app.reload()
        await installed.open('progress')
        await expect(installed.orbInput()).toHaveValue('11')
        expect((await installed.readProgress()).includes('Master')).toBeTruthy()
        expect(writes).toEqual([])
      })
    } finally {
      await client.send('PWA.uninstall', { manifestId })
    }
  })
})

test('manual orb sources and event marks hydrate', async ({ page, guide, companion }) => {
  const lang = LANGS[0]
  await guide.gotoChapter(lang.prefix, 'public/apr-20')
  const manual = ['apr26_0010', ...FULL_ORBS, 'Master', '64HIT', 'FakeGF']
  await companion.seedProgress(manual)

  await gotoSection(guide, companion, 'after-story', lang, 13)
  await assertNodeMet(page, 'after_story_0460', true, lang.met)
  await assertNodeMet(page, 'after_story_1620', true, lang.met)
  await gotoSection(guide, companion, 'fuuko', lang, 13, 'fuuko_0850')
  await assertNodeMet(page, 'fuuko_0850', true, lang.met)
  await gotoSection(guide, companion, 'tomoyo', lang, 13)
  await assertNodeMet(page, 'tomoyo_0520', true, lang.met)
})

test('invalid input and wrong extension leave progress intact', async ({ page, guide, companion }) => {
  // The directory reader skips unrelated files before reading their contents.
  const fileTestManual = ['apr26_0010', ...FULL_ORBS, 'FakeGF']
  await guide.gotoChapter('en', 'public/apr-20')
  await expect(page.locator('.node').first()).toBeVisible()
  await companion.seedProgress(fileTestManual)
  await companion.open('progress')
  await expect(companion.saveInput).toHaveJSProperty('webkitdirectory', true)
  await instrumentArrayBuffer(page)

  await companion.uploadSaves({
    name: 'broken.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from('not a CLANNAD save'),
  })
  await expect(page.locator('.save-error')).toBeVisible()
  await page.waitForFunction(() => window.__arrayBufferCalls > 0)
  expect(await companion.readProgress(), 'invalid .sav changes nothing').toEqual(fileTestManual)

  await page.reload()
  await expect(page.locator('.node').first()).toBeVisible()
  await companion.open('progress')
  await instrumentArrayBuffer(page)
  await expect(page.locator('.save-error')).toHaveCount(0)
  await companion.uploadSaves({
    name: 'global.txt',
    mimeType: 'text/plain',
    buffer: Buffer.from('not a save extension'),
  })
  await expect(page.locator('.save-error')).toBeVisible()
  expect(
    await page.evaluate(() => window.__arrayBufferCalls),
    'wrong extension is rejected before File.arrayBuffer',
  ).toBe(0)
  expect(await companion.readProgress(), 'wrong extension changes nothing').toEqual(fileTestManual)
})

test('slot facts and chapter jumps leave progress intact', async ({ page, guide, companion }) => {
  const fileTestManual = ['apr26_0010', ...FULL_ORBS, 'FakeGF']
  await guide.gotoChapter('en', 'public/apr-20')
  await expect(page.locator('.node').first()).toBeVisible()
  await companion.seedProgress(fileTestManual)
  await companion.open('progress')
  for (const [index, bytes] of [syntheticSlot(), syntheticSlot(37, 204)].entries()) {
    const name = '000' + index + '.sav'
    await companion.uploadSaves({
      name,
      mimeType: 'application/octet-stream',
      buffer: Buffer.from(bytes),
    })
    const slot = page.locator('.save-result[data-kind="slot"][data-file="' + name + '"]')
    await expect(slot).toBeVisible()
    await expect(slot.locator('[data-save-slot]')).toHaveAttribute('data-save-slot', name)
    await expect(slot.locator('[data-fact="orbs"]'), 'slot shows no orb value').toHaveCount(0)
    await expect(companion.orbInput()).toHaveValue('13')
    expect(await companion.readProgress(), 'slot inspection changes no progress').toEqual(fileTestManual)
  }

  await companion.uploadSaves({
    name: 'unknown.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from(syntheticSlot(0, 0, 'seen9999')),
  })
  await companion.panel.locator('[data-find-scene]').click()
  await expect(page.getByRole('combobox', { name: 'Search the guide' })).toBeFocused()
  await page.keyboard.press('Escape')
  await companion.open('progress')
  await companion.uploadSaves({
    name: 'day.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from(syntheticSlot(0, 0, 'seen0421')),
  })
  const slotJump = page.locator('.save-result[data-file="day.sav"] button')
  await slotJump.click()
  await expect(page).toHaveURL('/en/guide/public/apr-21?node=apr21_0010')
  expect(await companion.readProgress()).toEqual(fileTestManual)
})

test('a folder opens a slot without syncing and preserves an independent local mark by default', async ({
  page,
  guide,
  companion,
  tempDir,
}) => {
  await page.setViewportSize({ width: 390, height: 844 })
  const dir = path.join(tempDir, 'savedata_zh')
  fs.mkdirSync(dir)
  const fields = new Array<number>(123).fill(0)
  fields[0] = 5
  fields[31] = 1 // Misae's first award
  fields[32] = 1 // One Light Orb spent
  fs.writeFileSync(path.join(dir, 'global.sav'), syntheticGlobal(fields))
  fs.writeFileSync(path.join(dir, '0000.sav'), syntheticSlot(0, 0, 'seen0418'))
  await guide.gotoChapter('zh', 'public/apr-15', 'apr15_0140')
  await guide.drawer.locator('[data-reading-bookmark]').click()
  await companion.open()
  await companion.pickTarget('kotomi_0950')
  await companion.seedProgress([...FULL_ORBS, 'Master', 'clear:31', 'clear:32'])
  await companion.open('progress')
  const state = () =>
    page.evaluate(() =>
      ['progress', 'plannerTarget', 'plannerHistory', 'plannerChecklist', 'readingBookmark', 'lastSaveSync'].map(
        (key) => localStorage.getItem('clannad:' + key),
      ),
    )
  const initial = await state()
  await companion.panel.locator('input[webkitdirectory]').setInputFiles(dir)
  const sources = companion.panel.locator('[data-save-orb-sources]')
  await expect(sources.locator('> p')).toHaveText(nodeIndex('zh').tomoyo_0930.text)
  await sources.locator('summary').click()
  await expect(sources.locator('details p')).toContainText(nodeIndex('zh').tomoyo_0940.text)
  await expect(sources.locator('details p')).not.toContainText(nodeIndex('zh').tomoyo_0930.text)
  await companion.panel.locator('[data-save-slot] button').click()
  await expect(guide.chartCard('apr18_0010')).toHaveClass(/focused/)
  expect(await state()).toEqual(initial)
  await companion.open('progress')
  const review = companion.panel.locator('[data-review-save]')
  const keep = companion.panel.locator('[data-keep-local=Master]')
  const apply = companion.panel.locator('[data-apply-sync]')
  await review.click()
  await expect(keep).toBeChecked()
  await expect(apply).toHaveAttribute('data-apply-sync', '1')
  await keep.uncheck()
  await expect(apply).toHaveAttribute('data-apply-sync', '2')
  await companion.panel.locator('[data-cancel-sync]').click()
  await expect(review).toBeFocused()
  expect(await state()).toEqual(initial)
  await companion.applySave()
  await expect(companion.orbInput()).toHaveValue('5')
  expect(await companion.readProgress()).toContain('Master')
  expect((await state()).slice(1, 5)).toEqual(initial.slice(1, 5))
  await expect(companion.panel.locator('[data-save-kept]')).toBeVisible()
  await companion.uploadSaves(path.join(dir, 'global.sav'))
  await review.click()
  await expect(apply).toBeDisabled()
  await keep.uncheck()
  await apply.click()
  expect(await companion.readProgress()).not.toContain('Master')
  await expect(companion.orbInput()).toHaveValue('5')
})

test('a queued storage change cannot be overwritten by a stale review', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-16')
  await companion.open('progress')
  await companion.uploadSaves({
    name: 'save999.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from(makeRealLiveGlobalSave({ 0: 5 })),
  })
  await companion.panel.locator('[data-review-save]').click()
  // Simulate the gap between a second tab's write and the receiving storage event.
  await page.locator('[data-apply-sync]').evaluate((button: HTMLButtonElement) => {
    localStorage.setItem('clannad:progress', JSON.stringify(['Master']))
    button.click()
  })
  await expect(companion.panel.locator('.save-error')).toBeVisible()
  expect(await companion.readProgress()).toEqual(['Master'])
  expect(await page.evaluate(() => localStorage.getItem('clannad:lastSaveSync'))).toBeNull()
})

test('global import syncs tabs, orb thresholds and chart outcomes', async ({ page, context, guide, companion }) => {
  const fileTestManual = ['apr26_0010', ...FULL_ORBS, 'FakeGF']
  await guide.gotoChapter('en', 'public/apr-20')
  await expect(page.locator('.node').first()).toBeVisible()
  await companion.seedProgress(fileTestManual)
  await companion.open('progress')
  const second = await context.newPage()
  const otherTab = new CompanionPanel(second)
  await second.goto('/en/guide/public/apr-14')
  await otherTab.open('progress')
  const lowerG = new Array(120).fill(0)
  lowerG[0] = 4
  lowerG[22] = 1
  lowerG[118] = 1
  const lowerBytes = syntheticGlobal(lowerG)
  const lowerReport = describeSave(parseSaveBuffer(lowerBytes))
  await companion.uploadSaves({
    name: 'lower.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from(lowerBytes),
  })
  const lowerResult = page.locator('.save-result[data-kind="global"][data-file="lower.sav"]')
  await expect(lowerResult).toBeVisible()
  await assertFacts(lowerResult, lowerReport)
  await companion.applySave()
  await expect(companion.orbInput()).toHaveValue('4')
  await expect(otherTab.orbInput()).toHaveValue('4')
  await second
    .locator('[data-orb-source]')
    .first()
    .evaluate((input) => (input.closest('details')!.open = true))
  await companion.editProgress()
  await otherTab.editProgress()
  const syncCount = page.getByRole('button', { name: 'Sync count to checked sources (1)' })
  await second.locator('[data-orb-source]').first().check()
  await expect(syncCount).toBeVisible()
  expect(countOrbs(await companion.readProgress()), 'retrospective checks preserve the imported count').toBe(4)
  await syncCount.click()
  await expect(otherTab.orbInput()).toHaveValue('1')
  await expect(syncCount).toHaveCount(0)
  for (let index = 1; index < 4; index++) await second.locator('[data-orb-source]').nth(index).check()
  await expect(companion.orbInput()).toHaveValue('4')
  await second.locator('[data-plan-clear="32"]').check()
  await expect(companion.orbInput()).toHaveValue('3')
  await second.locator('[data-plan-clear="32"]').uncheck()
  await expect(companion.orbInput()).toHaveValue('4')
  await second.close()
  const orbInput = companion.orbInput()
  await orbInput.clear()
  expect(countOrbs(await companion.readProgress())).toBe(4)
  await orbInput.blur()
  await expect(companion.orbInput()).toHaveValue('4')
  await page.reload()
  await companion.open('progress')
  await expect(page.locator('[data-last-sync]')).toHaveText(/lower.sav/, { useInnerText: true })
  const afterLower = await companion.readProgress()
  expect(countOrbs(afterLower), 'lower verified count replaces the total').toBe(4)
  expect(isSubset(['apr26_0010', 'FakeGF', 'Master', '64HIT'], afterLower)).toBeTruthy()
  expect(countOrbs(afterLower)).toBe(lowerReport.import.orbs)
  await guide.closeDrawer()

  await gotoSection(guide, companion, 'after-story', LANGS[1], 4)
  await assertNodeMet(page, 'after_story_0460', false, LANGS[1].met)
  await assertNodeMet(page, 'after_story_1620', false, LANGS[1].met)

  // The two verified orb thresholds change the chart independently.
  await companion.open('progress')
  await companion.editProgress()
  await page.getByLabel(LANGS[1].orbLabel, { exact: true }).fill('11')
  await expect(companion.orbInput()).toHaveValue('11')
  await guide.closeDrawer()
  await assertNodeMet(page, 'after_story_0460', true, LANGS[1].met)
  await assertNodeMet(page, 'after_story_1620', false, LANGS[1].met)

  await companion.open('progress')
  await companion.editProgress()
  await page.getByLabel(LANGS[1].orbLabel, { exact: true }).fill('13')
  await expect(companion.orbInput()).toHaveValue('13')
  await guide.closeDrawer()
  await assertNodeMet(page, 'after_story_0460', true, LANGS[1].met)
  await assertNodeMet(page, 'after_story_1620', true, LANGS[1].met)

  // Imported events use the same chart outcomes as manual checks.
  await gotoSection(guide, companion, 'fuuko', LANGS[1], 13, 'fuuko_0850')
  await assertNodeMet(page, 'fuuko_0850', true, LANGS[1].met)
  await gotoSection(guide, companion, 'tomoyo', LANGS[1], 13)
  await assertNodeMet(page, 'tomoyo_0520', true, LANGS[1].met)
})

test('global import changes planner eligibility without reloading', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'after-story')
  await companion.seedProgress(FULL_ORBS)
  // A selected target responds to both the checked count and a global import
  // in the same document. A lower save removes its overlay immediately.
  await gotoSection(guide, companion, 'after-story', LANGS[1], 13)
  await companion.open('plan')
  const planTarget = companion.active
  await companion.pickTarget('after_story_0590')
  await expect(page.locator('.planner-panel[data-plan-status=blocked]')).toBeVisible()
  await page.locator('[data-plan-unlock] summary').click()
  await expect(page.locator('[data-plan-pivot=nagisa_2010]')).toBeVisible()
  await page.evaluate(() => {
    document.documentElement.dataset.plannerTestSession = 'current'
  })
  const readyG = new Array<number>(120).fill(0)
  for (const flag of AFTER_STORY_CLEAR_FLAGS) readyG[flag] = 1
  readyG[56] = 2 // Exercise manual answers when carryover is invalid.
  readyG[0] = 11
  await companion.open('progress')
  await companion.uploadSaves({
    name: 'planner-ready.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from(syntheticGlobal(readyG)),
  })
  await companion.applySave()
  await expect(companion.orbInput()).toHaveValue('11')
  await expect(page.locator('[data-planner-node=critical]').first()).toBeVisible()
  await companion.editProgress()
  await page.getByLabel(LANGS[1].orbLabel, { exact: true }).fill('10')
  await expect(companion.orbInput()).toHaveValue('10')
  await expect(page.locator('[data-planner-node]')).toHaveCount(0)
  await page.getByLabel(LANGS[1].orbLabel, { exact: true }).fill('11')
  await expect(page.locator('[data-planner-node=critical]').first()).toBeVisible()
  readyG[0] = 10
  await companion.uploadSaves({
    name: 'planner-lower.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from(syntheticGlobal(readyG)),
  })
  await companion.applySave()
  await expect(companion.orbInput()).toHaveValue('10')
  await expect(page.locator('[data-planner-node]')).toHaveCount(0)
  await companion.open('plan')
  await expect(page.locator('.planner-panel[data-plan-status=blocked]')).toBeVisible()
  await expect(planTarget).toHaveAttribute('data-active-target', 'after_story_0590')
  await expect(page.locator('html')).toHaveAttribute('data-planner-test-session', 'current')

  await companion.open('progress')
  await page.getByRole('button', { name: 'Recommend next route from save' }).click()
  await expect(page.locator('[data-smart-next=orbs]')).toBeVisible()
  await expect(page.locator('[data-recommend-target=after_story_0560]')).toHaveCount(0)
  await page.locator('[data-recommend-target=after_story_0630]').click()
  const question = page.locator('[data-plan-history=nagisa_1780]')
  await question.selectOption('nagisa_1790')
  await page.locator('[data-answer=nagisa_1780]').click()
  await expect(question).toBeVisible()
  await companion.open('progress')
})

test('reset cancels pending imports and blank saves do not report updates', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'after-story')
  await companion.seedProgress(['apr26_0010', '光玉 1'])
  await companion.open('progress')
  const readyG = new Array<number>(120).fill(0)
  readyG[0] = 10
  await page.evaluate(() => {
    const read = File.prototype.arrayBuffer
    File.prototype.arrayBuffer = async function () {
      const bytes = await read.call(this)
      await new Promise<void>((resolve) => {
        window.releaseSaveRead = resolve
      })
      File.prototype.arrayBuffer = read
      return bytes
    }
  })
  await companion.uploadSaves({
    name: 'delayed.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from(syntheticGlobal(readyG)),
  })
  await page.waitForFunction(() => Boolean(window.releaseSaveRead))
  await expect(companion.orbInput()).toHaveValue('1')
  await companion.editProgress()
  const reset = page.getByRole('button', { name: 'Reset progress' })
  await reset.click()
  await page.getByRole('button', { name: 'Confirm reset' }).click()
  await expect(reset).toBeFocused()
  await expect(companion.orbInput()).toHaveValue('0')
  await expect.poll(() => companion.readProgress()).toEqual([])
  await page.evaluate(() => window.releaseSaveRead())
  await expect(companion.orbInput()).toHaveValue('0')
  expect(await companion.readProgress(), 'reset invalidates pending file reads').toEqual([])
  await expect(page.locator('.save-result')).toHaveCount(0)

  // Blank global.sav onto empty progress does not falsely report updated route clears.
  await companion.uploadSaves({
    name: 'blank.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from(syntheticGlobal(new Array<number>(123).fill(0))),
  })
  await expect(page.locator('.save-result[data-file="blank.sav"] [data-save-blank="true"]')).toBeVisible()
  await expect(page.locator('.save-result [data-save-target], .save-result [data-save-school]')).toHaveCount(0)
})

test('copied global.sav preserves manual marks', async ({ page, guide, companion }) => {
  test.skip(!process.env.CLANNAD_SAVE_SAMPLES, 'Set CLANNAD_SAVE_SAMPLES to a copied save directory')
  await guide.gotoChapter('en', 'after-story')
  await companion.seedProgress(['apr26_0010', 'FakeGF'])
  const globalPath = path.join(process.env.CLANNAD_SAVE_SAMPLES!, 'global.sav')
  const globalReport = describeSave(parseSaveBuffer(new Uint8Array(fs.readFileSync(globalPath))))
  await companion.open('progress')
  const beforeGlobal = await companion.readProgress()
  await companion.uploadSaves(globalPath)
  const globalResult = page.locator(`.save-result[data-kind="global"][data-file="${path.basename(globalPath)}"]`)
  await expect(globalResult).toBeVisible()
  await assertFacts(globalResult, globalReport)
  await companion.applySave()
  if (globalReport.import.orbs !== undefined) {
    await expect(companion.orbInput()).toHaveValue(String(globalReport.import.orbs))
  }
  const afterGlobal = await companion.readProgress()
  const currentOrbs = countOrbs(afterGlobal)
  if (globalReport.import.orbs !== undefined) {
    expect(currentOrbs).toBe(globalReport.import.orbs)
  } else {
    expect(currentOrbs, 'an unknown global orb count keeps the current count').toBe(countOrbs(beforeGlobal))
  }
  expect(
    isSubset(
      beforeGlobal.filter((key) => !key.startsWith('orb:')),
      afterGlobal,
    ),
    'global import keeps visited and manual event marks',
  ).toBeTruthy()
  await guide.closeDrawer()
  await gotoSection(guide, companion, 'after-story', LANGS[1], currentOrbs)
  await assertNodeMet(page, 'after_story_0460', currentOrbs >= 11, LANGS[1].met)
  await assertNodeMet(page, 'after_story_1620', currentOrbs === 13, LANGS[1].met)
  expect(
    (await companion.readProgress()).includes('apr26_0010') || (await companion.readProgress()).includes('FakeGF'),
    'visited/event progress survives imports',
  ).toBeTruthy()
})

test('light orb input shows explicit range validation feedback and recovers cleanly', async ({
  page,
  guide,
  companion,
}) => {
  await guide.gotoChapter('en', 'public/apr-14')
  await companion.open('progress')

  await companion.editProgress()
  const orbInput = companion.orbInput()
  const alert = companion.panel.getByRole('alert')

  await expect(orbInput).toHaveValue('0')
  await expect(orbInput).not.toHaveAttribute('aria-invalid')
  await expect(orbInput).toHaveAttribute('aria-describedby', 'orb-count-hint')
  await expect(alert).toHaveCount(0)

  for (const invalid of ['99', '-1', '1.5']) {
    await orbInput.fill(invalid)
    await expect(orbInput).toHaveValue(invalid)
    await expect(orbInput).toHaveAttribute('aria-invalid', 'true')
    await expect(alert).toBeVisible()
    await expect(alert).toHaveText(/\S/)
    const errorId = await alert.getAttribute('id')
    expect(errorId).toBeTruthy()
    await expect(orbInput).toHaveAttribute('aria-describedby', `${errorId} orb-count-hint`)

    // Blurring retains the invalid draft and validation alert without silently reverting.
    await orbInput.blur()
    await expect(orbInput).toHaveValue(invalid)
    await expect(orbInput).toHaveAttribute('aria-invalid', 'true')
    await expect(alert).toBeVisible()
    expect(countOrbs(await companion.readProgress())).toBe(0)
  }

  // Typing a valid value clears the error and updates progress.
  await orbInput.fill('7')
  await expect(orbInput).toHaveValue('7')
  await expect(orbInput).not.toHaveAttribute('aria-invalid')
  await expect(orbInput).toHaveAttribute('aria-describedby', 'orb-count-hint')
  await expect(alert).toHaveCount(0)
  expect(countOrbs(await companion.readProgress())).toBe(7)

  // Step buttons clear an invalid draft and update from the saved count.
  await orbInput.fill('99')
  await expect(orbInput).toHaveAttribute('aria-invalid', 'true')
  await expect(alert).toBeVisible()
  await page.getByRole('button', { name: 'Decrease Light Orbs by 1' }).click()
  await expect(orbInput).toHaveValue('6')
  await expect(orbInput).not.toHaveAttribute('aria-invalid')
  await expect(alert).toHaveCount(0)
  expect(countOrbs(await companion.readProgress())).toBe(6)

  await orbInput.fill('99')
  await expect(orbInput).toHaveAttribute('aria-invalid', 'true')
  await page.getByRole('button', { name: 'Increase Light Orbs by 1' }).click()
  await expect(orbInput).toHaveValue('7')
  await expect(orbInput).not.toHaveAttribute('aria-invalid')
  await expect(alert).toHaveCount(0)
  expect(countOrbs(await companion.readProgress())).toBe(7)

  // Clearing the input does not flash an error and restores the saved count on blur.
  await orbInput.clear()
  await expect(orbInput).toHaveValue('')
  await expect(orbInput).not.toHaveAttribute('aria-invalid')
  await expect(alert).toHaveCount(0)
  await orbInput.blur()
  await expect(orbInput).toHaveValue('7')
  await expect(orbInput).not.toHaveAttribute('aria-invalid')
  await expect(alert).toHaveCount(0)
})
