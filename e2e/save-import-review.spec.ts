import fs from 'node:fs'
import path from 'node:path'
import { makeRealLiveGlobalSave, syntheticGlobal, syntheticSlot } from '../scripts/test/save-fixture.ts'
import { test, expect } from './fixtures.ts'
import { nodeIndex } from './helpers.ts'
import { assertNodeMet, FULL_ORBS, gotoSection, instrumentArrayBuffer, LANGS } from './save-helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('stored orb counts and event marks hydrate', async ({ page, guide, companion }) => {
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
    await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '13')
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
  await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '5')
  expect(await companion.readProgress()).toContain('Master')
  expect((await state()).slice(1, 5)).toEqual(initial.slice(1, 5))
  await expect(companion.panel.locator('[data-save-kept]')).toBeVisible()
  await companion.uploadSaves(path.join(dir, 'global.sav'))
  await review.click()
  await expect(apply).toBeDisabled()
  await keep.uncheck()
  await apply.click()
  expect(await companion.readProgress()).not.toContain('Master')
  await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '5')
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
