import { test, expect } from './fixtures.ts'
import { makeRealLiveGlobalSave } from '../scripts/test/save-fixture.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('static Alert notices and interactive reset banner omit live roles while LiveAnnouncer stays mounted', async ({
  page,
  guide,
  companion,
}) => {
  await page.goto('/en/buy')
  const buyAlert = page.locator('main .rounded-xl', { hasText: 'Dangopedia' }).first()
  await expect(buyAlert).toBeVisible()
  await expect(buyAlert).not.toHaveAttribute('role')

  const polite = page.locator('[data-live-announcer="polite"]')
  const assertive = page.locator('[data-live-announcer="assertive"]')
  await expect(polite).toHaveAttribute('role', 'status')
  await expect(polite).toHaveAttribute('aria-live', 'polite')
  await expect(polite).toHaveAttribute('aria-atomic', 'true')
  await expect(assertive).toHaveAttribute('role', 'alert')
  await expect(assertive).toHaveAttribute('aria-live', 'assertive')
  await expect(assertive).toHaveAttribute('aria-atomic', 'true')

  await guide.gotoChapter('en', 'public/apr-14')
  await expect(polite).toHaveCount(1)
  await expect(assertive).toHaveCount(1)

  await companion.open('progress')
  const warning = page.locator('[data-save-warning]')
  await expect(warning).toBeVisible()
  await expect(warning).not.toHaveAttribute('role')

  // Interactive reset confirmation banner has no live role; confirming announces politely.
  await page.getByRole('button', { name: 'Reset progress' }).click()
  const confirmButton = page.getByRole('button', { name: 'Confirm reset' })
  await expect(page.getByRole('button', { name: 'Cancel', exact: true })).toBeFocused()
  await expect(polite).toHaveText('Clear all visited marks, Light Orbs, clears, and events?')
  const confirmBanner = page.locator('p', { hasText: 'Clear all visited marks' }).locator('..')
  await expect(confirmBanner).not.toHaveAttribute('role')
  await expect(confirmBanner).not.toHaveAttribute('aria-live')
  await confirmButton.click()
  await expect(polite).toHaveText('Progress cleared')

  // Invalid save import announces assertively without role="alert" on the mounted error box.
  const fileInput = page.locator('input[type="file"][accept=".sav"]')
  const broken = {
    name: 'broken.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from('not a valid save'),
  }
  await fileInput.setInputFiles(broken)
  const saveError = page.locator('.save-error')
  await expect(saveError).toBeVisible()
  await expect(saveError).not.toHaveAttribute('role')
  await expect(assertive).toContainText('No readable saves found')

  // The same error must be published again, even when its final text is unchanged.
  await assertive.evaluate((region) => {
    const observer = new MutationObserver(() => {
      if (region.textContent) {
        region.setAttribute('data-repeated', 'true')
        observer.disconnect()
      }
    })
    observer.observe(region, { childList: true, characterData: true, subtree: true })
  })
  await fileInput.setInputFiles(broken)
  await expect(polite).toHaveText('Reading save…')
  await expect(assertive).toHaveAttribute('data-repeated', 'true')
  await expect(assertive).toContainText('No readable saves found')

  // Valid save import announces completion summary politely.
  const validSave = makeRealLiveGlobalSave({ 0: 3 })
  await fileInput.setInputFiles({
    name: 'save999.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from(validSave),
  })
  await expect(page.locator('.save-result')).toBeVisible()
  await expect(polite).toContainText('Light Orbs 3/13')
})

test('Search Spotlight and Companion Target Picker announce debounced counts and empty states without moving focus', async ({
  page,
  guide,
  companion,
  search,
}) => {
  await guide.gotoChapter('en', 'public/apr-14')
  const polite = page.locator('[data-live-announcer="polite"]')
  const assertive = page.locator('[data-live-announcer="assertive"]')

  // Search Spotlight
  await search.open()
  const searchInput = page.getByRole('combobox', { name: 'Search the guide' })
  await expect(searchInput).toBeFocused()
  // Live regions must remain exposed to assistive technology even while the modal dialog is open.
  await expect(polite).not.toHaveAttribute('aria-hidden', 'true')
  await expect(assertive).not.toHaveAttribute('aria-hidden', 'true')
  expect(await polite.evaluate((el) => Boolean(el.closest('[aria-hidden="true"]')))).toBe(false)
  expect(await assertive.evaluate((el) => Boolean(el.closest('[aria-hidden="true"]')))).toBe(false)

  await searchInput.fill('Nagisa')
  await expect(searchInput).toBeFocused()
  await expect(polite).toHaveText(/\d+ results?/)
  await expect(page.locator('.results small')).not.toHaveAttribute('role')

  await searchInput.fill('zzzzz-no-match-xyz')
  await expect(searchInput).toBeFocused()
  await expect(polite).toHaveText(/No matching|No results/i)
  await expect(page.locator('.results .empty')).not.toHaveAttribute('role')
  await page.keyboard.press('Escape')
  await page.keyboard.press('Escape')

  // Companion Target Picker
  await companion.open('plan')
  const pickerInput = page.locator('[data-plan-target]')
  await pickerInput.focus()
  await pickerInput.fill('Nagisa')
  await expect(pickerInput).toBeFocused()
  await expect(polite).toHaveText(/\d+ matching targets?/)

  await pickerInput.fill('zzzzz-no-match-xyz')
  await expect(pickerInput).toBeFocused()
  await expect(polite).toHaveText('No matching targets')
  await expect(page.locator('.planner-panel p[role="status"]')).toHaveCount(0)

  // Switch to achievements category
  await page.locator('[data-category="achievement"]').click()
  await expect(polite).toHaveText('No matching targets')
  await pickerInput.fill('Nagisa')
  await expect(polite).toHaveText(/\d+ matching targets?/)
})

test('Flowchart zoom, fit, and date jump announce politely without moving focus', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'nagisa')
  const polite = page.locator('[data-live-announcer="polite"]')

  const zoomIn = page.getByRole('button', { name: 'Zoom in' })
  await zoomIn.focus()
  await zoomIn.click()
  await expect(polite).toHaveText('Zoom 125%')
  await expect(zoomIn).toBeFocused()

  const zoomReset = page.locator('.zoom-reset')
  await zoomReset.focus()
  await zoomReset.click()
  await expect(polite).toHaveText('Zoom 100%')
  await expect(zoomReset).toBeFocused()

  const zoomOut = page.getByRole('button', { name: 'Zoom out' })
  await zoomOut.focus()
  await zoomOut.click()
  await expect(polite).toHaveText('Zoom 75%')
  await expect(zoomOut).toBeFocused()

  const zoomFit = page.locator('.zoom-fit')
  await zoomFit.focus()
  await zoomFit.click()
  await expect(polite).toHaveText(/Chart fit to (view|width), \d+%/)
  await expect(zoomFit).toBeFocused()

  const dateSelect = page.getByLabel('Jump to date')
  await expect(dateSelect).toBeVisible()
  const firstDateValue = await dateSelect.locator('option:not([disabled])').first().getAttribute('value')
  const firstDateLabel = (await dateSelect.locator('option:not([disabled])').first().textContent())?.trim()
  expect(firstDateValue).toBeTruthy()
  expect(firstDateLabel).toBeTruthy()
  await dateSelect.focus()
  await dateSelect.selectOption(firstDateValue!)
  await expect(polite).toHaveText(`Jumped to ${firstDateLabel}`)
  await expect(dateSelect).toBeFocused()
})

test('closing search cancels its pending result count', async ({ page, guide, search }) => {
  const start = new Date()
  await page.clock.install({ time: start })
  await guide.gotoChapter('en', 'public/apr-14')
  await search.open()
  await search.query('zzzzz-no-match-xyz')
  const polite = page.locator('[data-live-announcer="polite"]')
  await expect(polite).toHaveText(/No matching|No results/i)
  await page.clock.pauseAt(new Date(start.getTime() + 60_000))
  await search.query('Nagisa')
  await expect(search.options.first()).toBeVisible()
  await page.getByRole('button', { name: 'Close search' }).click()
  await expect(search.input).toBeHidden()
  await page.clock.runFor(400)
  await expect(polite).toHaveText(/No matching|No results/i)
})

test('achievement status updates politely', async ({ guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-16')
  await companion.openAchievements()
  await companion.pickTarget('ACH_PROLOGUE')
  await expect(companion.status).toContainText('Incomplete')
  await companion.panel.locator('[data-plan-completion]').click()
  await expect(companion.status).toContainText('Achieved')
})

test('rewind guidance announces the choices without making the links live', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-18', 'apr18_0260')
  await companion.open()
  await companion.pickTarget('tomoyo_0950')
  await companion.panel.locator('[data-plan-from-card]').click()
  await companion.selectHistory('apr15_0140', 'skip')
  const rewind = companion.panel.locator('[data-plan-rewind]')
  await expect(rewind.getByRole('link').first()).toBeVisible()
  await expect(rewind).not.toHaveAttribute('role')
  await expect(page.locator('[data-live-announcer="polite"]')).toContainText('Load a save before this choice and pick')
})

test.describe('offline planner', () => {
  test.use({ serviceWorkers: 'block', expectedConsoleError: /^Failed to load resource: net::ERR_FAILED$/ })
  test('planner load failures are assertive', async ({ page, guide, companion }) => {
    await page.route(/companion-panel-.*\.js$/, (route) => route.abort())
    await guide.gotoChapter('en', 'public/apr-14')
    await companion.open('plan')
    await expect(companion.panel.getByRole('alert')).toContainText('Planner unavailable')
  })
})
