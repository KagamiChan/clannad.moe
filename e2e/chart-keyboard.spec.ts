import { test, expect } from './fixtures.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('chart region, tab stops, keyboard pan and drawer focus', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'nagisa')
  const viewport = page.locator('.viewport')
  await expect(viewport).toHaveAttribute('role', 'region')
  await expect(viewport).toHaveAttribute('aria-label')
  expect(
    await viewport.evaluate((element) => {
      const id = element.getAttribute('aria-describedby')
      return id ? (document.getElementById(id)?.textContent ?? '') : ''
    }),
    'The flowchart region describes keyboard navigation',
  ).toMatch(/\S/)
  expect(await page.evaluate(() => document.documentElement.scrollHeight)).toBe(await page.evaluate(() => innerHeight))
  const checkDrawer = async () => {
    await expect(page.locator('div.drawer[role=dialog]')).toBeVisible()
    await expect(page.locator('aside[role=dialog]')).toHaveCount(0)
    await expect(page.locator('header:not(article *, aside *, main *, nav *, section *)')).toHaveCount(1)
    await guide.closeDrawer()
    await expect(guide.drawer).not.toBeAttached()
  }
  await companion.open()
  await expect(companion.panel).toBeVisible()
  await expect(guide.drawer).not.toBeAttached()
  await companion.close()

  const tabStops = await viewport.locator('.node button').evaluateAll((buttons) => {
    const active = buttons.filter((button) => button.tabIndex === 0)
    return {
      cards: new Set(active.map((button) => button.closest('.node'))).size,
      count: active.length,
      skipped: buttons.filter((button) => button.tabIndex === -1).length,
    }
  })
  expect(tabStops.cards).toBe(1)
  expect(tabStops.count).toBeLessThanOrEqual(4)
  expect(tabStops.skipped).toBeGreaterThan(100)
  const activeCard = viewport.locator('.node-main[tabindex="0"]')
  const firstId = await viewport
    .locator('[data-node]')
    .filter({ has: page.locator('.node-main[tabindex="0"]') })
    .getAttribute('data-node')
  const firstCard = guide.chartCard(firstId!).locator('.node-main')
  await viewport.focus()
  await page.keyboard.press('Tab')
  await expect(firstCard).toBeFocused()
  const hintGeometry = await viewport.evaluate((element) => {
    const hint = document.getElementById(element.getAttribute('aria-describedby')!)!
    const rect = hint.getBoundingClientRect()
    const zoom = document.querySelector('.zoom')!.getBoundingClientRect()
    return {
      width: rect.width,
      height: rect.height,
      clip: getComputedStyle(hint).clip,
      hintBottom: rect.bottom,
      zoomTop: zoom.top,
      scrollHeight: document.documentElement.scrollHeight,
      innerHeight,
    }
  })
  expect(hintGeometry.width).toBeGreaterThan(1)
  expect(hintGeometry.height).toBeGreaterThan(1)
  expect(hintGeometry.clip).toBe('auto')
  expect(hintGeometry.hintBottom, 'Tab reveals the keyboard hint above zoom controls').toBeLessThanOrEqual(
    hintGeometry.zoomTop,
  )
  expect(hintGeometry.scrollHeight, 'Keyboard hint does not extend the page').toBe(hintGeometry.innerHeight)
  await page.keyboard.press('ArrowDown')
  await expect(viewport.locator('.node-main[tabindex="0"]:focus')).toBeVisible()
  await expect(firstCard).toHaveJSProperty('tabIndex', -1)
  await page.keyboard.press('Home')
  await expect(firstCard).toBeFocused()
  await page.keyboard.press('Enter')
  await expect(page.locator('.drawer-title')).toBeVisible()
  await checkDrawer()

  await page.setViewportSize({ width: 600, height: 900 })
  await companion.open()
  await expect(companion.panel).toBeVisible()
  await expect(page.locator('.zoom')).toBeHidden()
  await activeCard.focus()
  for (const key of ['ArrowDown', 'Home', 'End']) {
    const previous = await activeCard.elementHandle()
    await page.keyboard.press(key)
    expect(await previous.evaluate((button) => button.tabIndex), key).toBe(-1)
    const mobileCard = await viewport.evaluate((element) => {
      const card = element.querySelector('.node:has(.node-main:focus)')!.getBoundingClientRect()
      const bounds = element.getBoundingClientRect()
      const sheet = document.querySelector('.drawer')!.getBoundingClientRect()
      return {
        cardTop: card.top,
        cardBottom: card.bottom,
        boundsTop: bounds.top,
        visibleBottom: Math.min(bounds.bottom, sheet.top),
        scrollHeight: document.documentElement.scrollHeight,
        innerHeight,
      }
    })
    expect(mobileCard.cardTop, key + ' keeps the focused card below top edge').toBeGreaterThanOrEqual(
      mobileCard.boundsTop,
    )
    expect(mobileCard.cardBottom, key + ' keeps the focused card above mobile drawer').toBeLessThanOrEqual(
      mobileCard.visibleBottom,
    )
    expect(mobileCard.scrollHeight, key + ' does not extend document height').toBe(mobileCard.innerHeight)
  }
  await guide.closeDrawer()
})

test('vertical arrows never fall back to a sideways step', async ({ page, guide }) => {
  for (const [section, id] of [
    ['fuuko', 'fuuko_1700'],
    ['gunfight', 'gunfight_0830'],
  ]) {
    await guide.gotoChapter('en', section)
    const button = guide.chartCard(id).locator('.node-main')
    await button.focus()
    await page.keyboard.press('ArrowDown')
    await expect(button).toBeFocused()
  }
})

test('horizontal arrows stay on the same row across branches', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'after-story')
  await guide.chartCard('after_story_0080').locator('.node-main').focus()
  await page.keyboard.press('ArrowRight')
  await expect(guide.chartCard('after_story_0080').locator('.node-main')).toBeFocused()
  await guide.chartCard('after_story_0130').locator('.node-main').focus()
  await page.keyboard.press('ArrowRight')
  await expect(guide.chartCard('after_story_0130').locator('.node-main')).toBeFocused()
  const violations = await page.locator('.node').evaluateAll((cards) => {
    const errors = []
    for (const card of cards) {
      const button = card.querySelector<HTMLButtonElement>('.node-main')!
      for (const key of ['ArrowLeft', 'ArrowRight']) {
        button.focus({ preventScroll: true })
        button.dispatchEvent(new KeyboardEvent('keydown', { key, bubbles: true, cancelable: true }))
        const next = document.activeElement!.closest('.node')!
        if (card.getBoundingClientRect().top !== next.getBoundingClientRect().top) {
          errors.push([card.getAttribute('data-node'), key, next.getAttribute('data-node')])
        }
      }
    }
    return errors
  })
  expect(violations).toEqual([])
})

test.describe(() => {
  test.use({ viewport: { width: 900, height: 768 } })

  test('chapter reading handles links and native disclosure events', async ({ page, guide }) => {
    await guide.gotoChapter('en', 'public/apr-18')
    await expect(page.locator('.tools > :not(.chapter-reading)')).toHaveCount(0)
    await guide.openChapterReading()
    await page.locator('#apr18_0290 a[href$="#apr18_0310"]').first().click()
    await expect(page.locator('.chapter-reading[open] #apr18_0310:focus')).toBeVisible()
    await page.locator('.chapter-reading header button').click()
    await expect(page.locator('.chapter-reading:not([open])')).toBeVisible()
    // Simulate native find-in-page expansion without a summary click.
    const chapterReading = page.locator('details.chapter-reading')
    await chapterReading.evaluate(
      (panel: HTMLDetailsElement) =>
        new Promise<void>((resolve) => {
          panel.addEventListener('toggle', () => resolve(), { once: true })
          panel.open = true
        }),
    )
    await page.keyboard.press('Escape')
    await expect(page.locator('.chapter-reading:not([open])')).toBeVisible()
    await chapterReading.evaluate((panel: HTMLDetailsElement) => {
      panel.open = true
      // Close before the queued native toggle reaches React.
      panel.querySelector<HTMLButtonElement>('header button')!.click()
    })
    await expect(page.locator('.chapter-reading:not([open]) summary:focus')).toBeVisible()
  })
})
