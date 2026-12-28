import fs from 'node:fs'
import path from 'node:path'
import { AFTER_STORY_CLEAR_FLAGS } from '@clannad/core/save'
import {
  makeRealLiveGlobalSave,
  makeRealLiveSlotSave,
  makeRealLiveSystemSave,
  syntheticGlobal,
} from '../scripts/test/save-fixture.ts'
import { test, expect } from './fixtures.ts'
import { FULL_ORBS, populateSteamSaves } from './save-helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('Steam upload persists achievement progress', async ({ page, guide, companion }) => {
  const keys = [
    'ach:ACH_PROLOGUE',
    'ach:ACH_SCENARIO_CLEAR',
    'ach:ACH_FIRST_LIGHT',
    'ach:ACH_ALL_LIGHTS',
    'ach:ACH_TRUE_END',
    'ach:ACH_GAMEBOOK',
    'ach:ACH_JET_SAITOU',
  ]
  await guide.gotoChapter('zh', 'public/apr-14')
  await expect(page.locator('.node').first()).toBeVisible()
  await companion.open('progress')
  const flags = Array.from({ length: 123 }, (_, i) => ([101, 102, 114, 115, 116, 120, 121].includes(i) ? 1 : 0))
  await companion.uploadGlobal('global.sav', flags)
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
    await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '11')
    const progress = await companion.readProgress()
    expect(progress).toEqual(expect.arrayContaining(['64HIT', 'fujibayashi_0490', 'after_story_1860', 'gunfight_0760']))
    expect(progress).not.toContain('Master')
    expect(progress).not.toContain('apr20_0360')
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

  test('dropping loose files asks for a folder and preserves progress', async ({ page, guide, companion }) => {
    await guide.gotoChapter('zh', 'after-story')
    await companion.seedProgress(FULL_ORBS.slice(0, 7))
    await companion.open('progress')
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
    await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '7')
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
    await companion.seedProgress(FULL_ORBS.slice(0, 7))
    await companion.open('progress')
    const before = await companion.readProgress()
    const input = page.locator('.save-import input[webkitdirectory]')
    await input.setInputFiles(root)
    await expect(page.locator('.save-error')).toHaveText(/\S/)
    await expect(page.locator('.save-result')).toHaveCount(0)
    await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '7')
    expect(await companion.readProgress()).toEqual(before)

    await input.setInputFiles(english)
    await companion.applySave()
    await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '3')
    await expect(page.locator('.save-error')).toHaveCount(0)
    await input.setInputFiles(chinese)
    await companion.applySave()
    await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '11')
  })

  test('Steam folder import syncs school history, slots and planner eligibility', async ({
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
    populateSteamSaves(saves)
    await guide.gotoChapter('zh', 'after-story')
    await expect(page.locator('.node').first()).toBeVisible()
    await companion.open('progress')
    const input = page.locator('.save-import input[webkitdirectory][multiple]')
    await input.setInputFiles(dir)
    const result = page.locator('.save-result')
    await companion.applySave()
    await expect(result.locator('[data-save-school]')).toBeVisible()
    await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '11')
    const progress = await companion.readProgress()
    expect(progress).toEqual(expect.arrayContaining(AFTER_STORY_CLEAR_FLAGS.map((flag) => 'clear:' + flag)))
    expect(progress).toEqual(
      expect.arrayContaining([
        'after_story_1860',
        'gunfight_0760',
        'fujibayashi_0490',
        'ach:ACH_GAMEBOOK',
        'apr23_0560',
      ]),
    )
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
    const screens = process.env.CLANNAD_SAVE_SCREENSHOTS
    if (screens) {
      fs.mkdirSync(screens, { recursive: true })
      await result.evaluate((element) => element.scrollIntoView({ block: 'center' }))
      await page.screenshot({ path: path.join(screens, 'folder-import-result.png') })
    }
    await companion.open('plan')
    await companion.openCatalog()
    await page.getByRole('button', { name: /^光玉（/ }).click()
    await companion.pickTarget('after_story_0630')
    await expect(page.locator('.planner-panel[data-plan-status=reachable]')).toBeVisible()
    await expect(page.locator('[data-plan-history=nagisa_1780]')).toHaveCount(0)
  })

  test('Steam folder slot button jumps to the matching chapter and focuses its opening card', async ({
    page,
    guide,
    companion,
    tempDir,
  }) => {
    const dir = path.join(tempDir, 'CLANNAD')
    const saves = path.join(dir, 'savedata_zh')
    fs.mkdirSync(saves, { recursive: true })
    populateSteamSaves(saves)
    await guide.gotoChapter('zh', 'after-story')
    await expect(page.locator('.node').first()).toBeVisible()
    await companion.open('progress')
    await page.locator('.save-import input[webkitdirectory][multiple]').setInputFiles(dir)
    const april15 = page.locator('.save-result [data-save-slot]').filter({ hasText: 'seen3415' }).locator('button')
    await expect(april15).toBeVisible()
    await april15.click()
    await expect(page).toHaveURL(/guide\/public\/apr-15/)
    await expect(page.locator('.node.focused[data-node="apr15_0010"]')).toBeVisible()
  })

  test('uploading a blank global save clears imported progress and school history', async ({
    page,
    guide,
    companion,
    tempDir,
  }) => {
    const dir = path.join(tempDir, 'CLANNAD')
    const saves = path.join(dir, 'savedata_zh')
    fs.mkdirSync(saves, { recursive: true })
    populateSteamSaves(saves)
    await guide.gotoChapter('zh', 'after-story')
    await expect(page.locator('.node').first()).toBeVisible()
    await companion.open('progress')
    await page.locator('.save-import input[webkitdirectory][multiple]').setInputFiles(dir)
    await companion.applySave()
    const result = page.locator('.save-result')
    await expect(result.locator('[data-save-school]')).toBeVisible()
    await companion.uploadGlobal('fresh.sav', new Array(123).fill(0))
    await companion.panel.locator('[data-review-save]').click()
    await expect(result.locator('[data-review-school]')).toHaveCount(1)
    for (const keep of await result.locator('[data-keep-local]').all()) await keep.uncheck()
    await result.locator('[data-apply-sync]').click()
    await expect(result.locator('[data-save-blank="true"]')).toBeVisible()
    await expect(result).toHaveAttribute('data-file', 'fresh.sav')
    await expect(result.locator('[data-save-school]')).toHaveCount(0)
    await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '0')
    expect(
      await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:plannerHistory')!).school),
    ).toBeUndefined()
    expect(await companion.readProgress()).not.toContain('after_story_1860')
  })
})
