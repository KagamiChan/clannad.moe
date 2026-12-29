import fs from 'node:fs'
import path from 'node:path'
import { AFTER_STORY_CLEAR_FLAGS, countOrbs, parseSaveBuffer } from '@clannad/core/save'
import { describeSave } from '../packages/web/src/steam-achievements.ts'
import { syntheticGlobal } from '../scripts/test/save-fixture.ts'
import { test, expect } from './fixtures.ts'
import { CompanionPanel } from './pages/companion.ts'
import { assertFacts, assertNodeMet, FULL_ORBS, gotoSection, LANGS } from './save-helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('global import syncs across tabs and persists across reload', async ({ page, context, guide, companion }) => {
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
  await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '4')
  await expect(otherTab.orbSummary).toHaveAttribute('data-summary-orbs', '4')
  await second.close()
  await page.reload()
  await companion.open('progress')
  await expect(page.locator('[data-last-sync]')).toHaveText(/lower.sav/, { useInnerText: true })
  const afterLower = await companion.readProgress()
  expect(countOrbs(afterLower), 'lower verified count replaces the total').toBe(4)
  expect(afterLower).toEqual(expect.arrayContaining(['apr26_0010', 'FakeGF', 'Master', '64HIT']))
  expect(countOrbs(afterLower)).toBe(lowerReport.import.orbs)
})

test('imported global save orb thresholds and events update chart outcomes', async ({ page, guide, companion }) => {
  const lowerG = new Array(120).fill(0)
  lowerG[0] = 4
  lowerG[22] = 1
  lowerG[118] = 1
  await guide.gotoChapter('en', 'after-story')
  await expect(page.locator('.node').first()).toBeVisible()
  await companion.open('progress')
  await companion.uploadGlobal('lower.sav', lowerG)
  await companion.applySave()
  await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '4')
  await companion.close()
  await assertNodeMet(page, 'after_story_0460', false, LANGS[1].met)
  await assertNodeMet(page, 'after_story_1620', false, LANGS[1].met)

  // The two verified orb thresholds change the chart independently.
  for (const count of [11, 13]) {
    lowerG[0] = count
    await companion.open('progress')
    await companion.uploadGlobal(`threshold-${count}.sav`, lowerG)
    await companion.applySave()
    await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', String(count))
    await guide.closeDrawer()
    await assertNodeMet(page, 'after_story_0460', true, LANGS[1].met)
    await assertNodeMet(page, 'after_story_1620', count === 13, LANGS[1].met)
  }

  // Imported events affect their chart outcomes too.
  await gotoSection(guide, companion, 'fuuko', LANGS[1], 13, 'fuuko_0850')
  await assertNodeMet(page, 'fuuko_0850', true, LANGS[1].met)
  await gotoSection(guide, companion, 'tomoyo', LANGS[1], 13)
  await assertNodeMet(page, 'tomoyo_0520', true, LANGS[1].met)
})

test('global import changes planner eligibility without reloading', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'after-story')
  await companion.seedProgress(FULL_ORBS)
  // A lower save removes the active overlay without a page reload.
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
  await companion.uploadGlobal('planner-ready.sav', readyG)
  await companion.applySave()
  await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '11')
  await expect(page.locator('[data-planner-node=critical]').first()).toBeVisible()
  readyG[0] = 10
  await companion.uploadGlobal('planner-lower.sav', readyG)
  await companion.applySave()
  await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '10')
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
  await companion.uploadGlobal('delayed.sav', readyG)
  await page.waitForFunction(() => Boolean(window.releaseSaveRead))
  await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '1')
  const reset = page.getByRole('button', { name: 'Reset progress' })
  await reset.click()
  await page.getByRole('button', { name: 'Confirm reset' }).click()
  await expect(reset).toBeFocused()
  await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '0')
  await expect.poll(() => companion.readProgress()).toEqual([])
  await page.evaluate(() => window.releaseSaveRead())
  await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '0')
  expect(await companion.readProgress(), 'reset invalidates pending file reads').toEqual([])
  await expect(page.locator('.save-result')).toHaveCount(0)

  // Blank global.sav onto empty progress does not falsely report updated route clears.
  await companion.uploadGlobal('blank.sav', new Array<number>(123).fill(0))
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
    await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', String(globalReport.import.orbs))
  }
  const afterGlobal = await companion.readProgress()
  const currentOrbs = countOrbs(afterGlobal)
  if (globalReport.import.orbs !== undefined) {
    expect(currentOrbs).toBe(globalReport.import.orbs)
  } else {
    expect(currentOrbs, 'an unknown global orb count keeps the current count').toBe(countOrbs(beforeGlobal))
  }
  expect(afterGlobal, 'global import keeps visited and manual event marks').toEqual(
    expect.arrayContaining(beforeGlobal.filter((key) => !key.startsWith('orb:'))),
  )
  await guide.closeDrawer()
  await gotoSection(guide, companion, 'after-story', LANGS[1], currentOrbs)
  await assertNodeMet(page, 'after_story_0460', currentOrbs >= 11, LANGS[1].met)
  await assertNodeMet(page, 'after_story_1620', currentOrbs === 13, LANGS[1].met)
  const survived = await companion.readProgress()
  expect(
    survived.filter((key) => key === 'apr26_0010' || key === 'FakeGF').length,
    'visited/event progress survives imports',
  ).toBeGreaterThan(0)
})
