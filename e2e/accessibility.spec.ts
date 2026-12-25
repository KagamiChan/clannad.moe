import { expect, test } from './fixtures'

const FOCUS_RING_RGB = 'rgb(154, 95, 10)'

test('mobile comparison table is keyboard-focusable, scrollable, and shows a focus-visible ring', async ({ page }) => {
  await page.setViewportSize({ width: 375, height: 812 })
  await page.goto('/en/buy')
  await page.evaluate(() => document.fonts.ready)

  const tableWrapper = page.locator('div.editorial-table').first()
  await expect(tableWrapper).toBeVisible()
  await expect(tableWrapper).toHaveAttribute('tabindex', '0')

  const overflow = await tableWrapper.evaluate((el) => ({
    scrollWidth: el.scrollWidth,
    clientWidth: el.clientWidth,
  }))
  expect(overflow.scrollWidth).toBeGreaterThan(overflow.clientWidth)

  // Mouse click must not show a focus ring
  await tableWrapper.click()
  const mouseOutline = await tableWrapper.evaluate((el) => {
    const style = getComputedStyle(el)
    return {
      matchesFocusVisible: el.matches(':focus-visible'),
      outlineStyle: style.outlineStyle,
      outlineWidth: parseFloat(style.outlineWidth),
    }
  })
  expect(mouseOutline.matchesFocusVisible).toBe(false)

  // Tabbing onto the table wrapper activates :focus-visible and enables ArrowRight scrolling
  await page.evaluate(() => {
    const target = document.querySelector('div.editorial-table')
    const focusables = [
      ...document.querySelectorAll<HTMLElement>(
        'a[href], button:not(:disabled), select:not(:disabled), [tabindex="0"]',
      ),
    ]
    const idx = focusables.indexOf(target as HTMLElement)
    if (idx > 0) focusables[idx - 1].focus()
  })
  await page.keyboard.press('Tab')

  const kbState = await tableWrapper.evaluate((el) => {
    const style = getComputedStyle(el)
    return {
      isActive: document.activeElement === el,
      matchesFocusVisible: el.matches(':focus-visible'),
      outlineStyle: style.outlineStyle,
      outlineWidth: parseFloat(style.outlineWidth),
      outlineColor: style.outlineColor,
      scrollLeft: el.scrollLeft,
    }
  })
  expect(kbState.isActive).toBe(true)
  expect(kbState.matchesFocusVisible).toBe(true)
  expect(kbState.outlineStyle).toBe('solid')
  expect(kbState.outlineWidth).toBeGreaterThanOrEqual(2)
  expect(kbState.outlineColor).toBe(FOCUS_RING_RGB)

  await page.keyboard.press('ArrowRight')
  await expect.poll(() => tableWrapper.evaluate((el) => el.scrollLeft)).toBeGreaterThan(kbState.scrollLeft)
})

for (const width of [375, 1280]) {
  test(`SiteHeader Tab order matches visual reading order at ${width}px`, async ({ page }) => {
    await page.setViewportSize({ width, height: 800 })
    await page.goto('/en/buy')
    await expect(page.locator('.site-header select:enabled')).toBeVisible()
    await page.evaluate(() => document.fonts.ready)

    const navOrder = await page.locator('.site-header nav').evaluate((el) => getComputedStyle(el).order)
    expect(navOrder).toBe('0')

    // Start from the skip link and Tab through all focusable controls inside SiteHeader
    await page.locator('.skip-link').focus()
    const visited: Array<{ tag: string; top: number; left: number }> = []
    for (let i = 0; i < 12; i++) {
      await page.keyboard.press('Tab')
      const active = await page.evaluate(() => {
        const el = document.activeElement as HTMLElement | null
        if (!el || !el.closest('.site-header')) return null
        const rect = el.getBoundingClientRect()
        return { tag: el.tagName, top: Math.round(rect.top), left: Math.round(rect.left) }
      })
      if (!active) break
      visited.push(active)
    }

    // Brand + LocaleSwitcher + 5 nav links = 7 items on /en/buy
    expect(visited.length).toBe(7)
    for (let i = 1; i < visited.length; i++) {
      const prev = visited[i - 1]
      const curr = visited[i]
      const sameRow = Math.abs(curr.top - prev.top) <= 12
      if (sameRow) {
        expect(curr.left, `item ${i} should be to the right of item ${i - 1}`).toBeGreaterThan(prev.left)
      } else {
        expect(curr.top, `item ${i} should be below item ${i - 1}`).toBeGreaterThan(prev.top)
      }
    }
  })
}

test('ResetProgressControl preserves focus across open, cancel, Escape, and confirm', async ({
  page,
  guide,
  companion,
}) => {
  await guide.gotoChapter('en', 'public/apr-14')
  await companion.open()
  await companion.tab('progress').click()

  await companion.editProgress()
  const resetBtn = page.getByRole('button', { name: 'Reset progress' })
  await resetBtn.scrollIntoViewIfNeeded()
  await resetBtn.focus()
  await page.keyboard.press('Enter')

  const cancelBtn = page.getByRole('button', { name: 'Cancel' })
  await expect(cancelBtn).toBeFocused()

  // Cancel returns focus to Reset progress
  await page.keyboard.press('Enter')
  await expect(resetBtn).toBeFocused()

  // Escape dismisses only the topmost layer.
  await page.keyboard.press('Enter')
  await expect(cancelBtn).toBeFocused()
  await cancelBtn.dispatchEvent('keydown', { key: 'Escape', isComposing: true })
  await expect(cancelBtn).toBeFocused()
  await page.keyboard.press('Control+k')
  const search = page.getByRole('combobox', { name: 'Search the guide' })
  await expect(search).toBeFocused()
  await page.keyboard.press('Escape')
  await expect(search).toBeHidden()
  await expect(cancelBtn).toBeVisible()
  await cancelBtn.focus()
  await page.keyboard.press('Escape')
  await expect(resetBtn).toBeFocused()

  // Confirm returns focus to Reset progress
  await page.keyboard.press('Enter')
  await expect(cancelBtn).toBeFocused()
  await page.keyboard.press('Shift+Tab')
  await page.keyboard.press('Enter')
  await expect(resetBtn).toBeFocused()
})

test('TabsContent, DialogContent, and .viewport show unclipped focus-visible rings on keyboard focus only', async ({
  page,
  guide,
  companion,
}) => {
  await guide.gotoChapter('en', 'public/apr-14')

  // 1. .viewport inset focus-visible ring
  const viewport = page.locator('.viewport')
  await expect(viewport).toBeVisible()
  await viewport.click({ position: { x: 20, y: 20 } })
  expect(await viewport.evaluate((el) => el.matches(':focus-visible'))).toBe(false)

  await viewport.locator('.node-main').first().focus()
  await page.keyboard.press('Shift+Tab')
  const vpStyle = await viewport.evaluate((el) => {
    const style = getComputedStyle(el)
    return {
      isActive: document.activeElement === el,
      matchesFocusVisible: el.matches(':focus-visible'),
      outlineStyle: style.outlineStyle,
      outlineWidth: parseFloat(style.outlineWidth),
      outlineOffset: parseFloat(style.outlineOffset),
      outlineColor: style.outlineColor,
    }
  })
  expect(vpStyle.isActive).toBe(true)
  expect(vpStyle.matchesFocusVisible).toBe(true)
  expect(vpStyle.outlineStyle).toBe('solid')
  expect(vpStyle.outlineWidth).toBeGreaterThanOrEqual(2)
  expect(vpStyle.outlineOffset).toBeLessThan(0)
  expect(vpStyle.outlineColor).toBe(FOCUS_RING_RGB)

  // 2. TabsContent focus-visible ring
  await companion.open('progress')
  await companion.tab('progress').focus()
  await page.keyboard.press('Tab')
  const tabPanel = page.locator('[role="tabpanel"][data-state="active"]').first()
  const tabPanelStyle = await tabPanel.evaluate((el) => {
    const style = getComputedStyle(el)
    return {
      isActive: document.activeElement === el,
      matchesFocusVisible: el.matches(':focus-visible'),
      outlineStyle: style.outlineStyle,
      outlineWidth: parseFloat(style.outlineWidth),
      outlineColor: style.outlineColor,
    }
  })
  expect(tabPanelStyle.isActive).toBe(true)
  expect(tabPanelStyle.matchesFocusVisible).toBe(true)
  expect(tabPanelStyle.outlineStyle).toBe('solid')
  expect(tabPanelStyle.outlineWidth).toBeGreaterThanOrEqual(2)
  expect(tabPanelStyle.outlineColor).toBe(FOCUS_RING_RGB)

  // 3. DialogContent focus-visible ring on keyboard open, none on mouse click
  const helpBtn = page.locator('.guide-help-btn')
  await helpBtn.click()
  const dialog = page.locator('.guide-dialog[role="dialog"]')
  await expect(dialog).toBeVisible()
  expect(await dialog.evaluate((el) => el.matches(':focus-visible'))).toBe(false)
  await page.keyboard.press('Escape')
  await expect(dialog).toBeHidden()

  await helpBtn.focus()
  await page.keyboard.press('Enter')
  await expect(dialog).toBeVisible()
  await expect(dialog).toBeFocused()
  await expect
    .poll(() =>
      dialog.evaluate((el) => {
        const style = getComputedStyle(el)
        return {
          matchesFocusVisible: el.matches(':focus-visible'),
          outlineStyle: style.outlineStyle,
          outlineWidth: parseFloat(style.outlineWidth),
          outlineColor: style.outlineColor,
        }
      }),
    )
    .toMatchObject({
      matchesFocusVisible: true,
      outlineStyle: 'solid',
      outlineColor: FOCUS_RING_RGB,
    })
  const dialogOutlineWidth = await dialog.evaluate((el) => parseFloat(getComputedStyle(el).outlineWidth))
  expect(dialogOutlineWidth).toBeGreaterThanOrEqual(2)
})
