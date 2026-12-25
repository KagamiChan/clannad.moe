import { test, expect } from './fixtures.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('Shift+Tab keeps focused controls unobstructed in chapter reading and My Guide drawer', async ({
  page,
  guide,
  companion,
}) => {
  test.slow()
  const OUTLINE_MARGIN = 4

  async function assertReverseTabUnobstructed(
    headerSelector: string,
    bodySelector: string,
    maxSteps: number,
  ): Promise<string[]> {
    const visited: string[] = []
    const violations: string[] = []

    for (let step = 0; step < maxSteps; step++) {
      await page.keyboard.press('Shift+Tab')
      const state = await page.evaluate(
        ({ headerSel, bodySel, margin }) => {
          const active = document.activeElement
          const header = document.querySelector(headerSel)
          const body = document.querySelector(bodySel)
          if (!active || !header || !body) return { inside: false }
          if (!body.contains(active)) return { inside: false }
          const aRect = active.getBoundingClientRect()
          const hRect = header.getBoundingClientRect()
          const bRect = body.getBoundingClientRect()
          const label = (active.textContent ?? '').trim().slice(0, 60)
          return {
            inside: true,
            label,
            tag: active.tagName.toLowerCase(),
            aTop: aRect.top,
            aBottom: aRect.bottom,
            hBottom: hRect.bottom,
            bTop: bRect.top,
            bBottom: bRect.bottom,
            obscuredByHeader: aRect.top - margin < hRect.bottom - 0.5,
            clippedBottom: aRect.height <= bRect.height && aRect.bottom > bRect.bottom + 0.5,
          }
        },
        { headerSel: headerSelector, bodySel: bodySelector, margin: OUTLINE_MARGIN },
      )
      if (!state.inside) break
      visited.push(`${state.tag}:${state.label}`)
      if (state.obscuredByHeader || state.clippedBottom) {
        violations.push(JSON.stringify(state))
      }
    }

    expect(visited.length).toBeGreaterThan(0)
    expect(violations).toEqual([])
    return visited
  }

  // 1. ChapterReading on /en/guide/public/apr-20
  await guide.gotoChapter('en', 'public/apr-20')
  await guide.openChapterReading()
  const readingBody = page.locator('.chapter-reading .chapter-reading-body')
  await expect(readingBody).toBeVisible()
  const lastLink = readingBody.locator('a[href]').last()
  await lastLink.scrollIntoViewIfNeeded()
  await lastLink.focus()
  const readingVisited = await assertReverseTabUnobstructed(
    '.chapter-reading header',
    '.chapter-reading .chapter-reading-body',
    60,
  )
  expect(readingVisited.length).toBeGreaterThan(10)

  // Local fragment click scrolls target <li> below fixed header without hiding heading
  const localFragment = readingBody.locator('a[href^="#"]:not([data-chart])').first()
  const fragmentHref = await localFragment.getAttribute('href')
  expect(fragmentHref).toMatch(/^#\S/)
  await localFragment.click()
  const targetId = fragmentHref!.slice(1)
  const fragmentCheck = await page.evaluate((id) => {
    const header = document.querySelector('.chapter-reading header')!
    const li = document.getElementById(id)!
    const h2 = li.querySelector('h2')!
    const hRect = header.getBoundingClientRect()
    const liRect = li.getBoundingClientRect()
    const h2Rect = h2.getBoundingClientRect()
    return {
      focused: document.activeElement === li,
      liBelowHeader: liRect.top >= hRect.bottom - 0.5,
      h2BelowHeader: h2Rect.top >= hRect.bottom - 0.5,
    }
  }, targetId)
  expect(fragmentCheck).toEqual({ focused: true, liBelowHeader: true, h2BelowHeader: true })
  await page.locator('.chapter-reading header button').click()

  // 2. My Guide drawer: Plan tab & Progress tab
  await companion.open('plan')
  await companion.openCatalog()
  const sheetBodySelector = '.companion-panel .overflow-auto'
  const tabHeaderSelector = '.companion-panel > div:first-child'
  await expect(companion.panel.locator('[data-pick-target]').first()).toBeVisible()

  const lastPlanControl = page.locator(sheetBodySelector).locator('button, a, input, select, summary').last()
  await lastPlanControl.scrollIntoViewIfNeeded()
  await lastPlanControl.focus()
  const planVisited = await assertReverseTabUnobstructed(tabHeaderSelector, sheetBodySelector, 80)
  expect(planVisited.length).toBeGreaterThan(5)

  // Verify programmatic scroll reset via companionBody when switching tabs
  await page.locator(sheetBodySelector).evaluate((el) => {
    el.scrollTop = 240
  })
  expect(await page.locator(sheetBodySelector).evaluate((el) => el.scrollTop)).toBeGreaterThan(0)
  await companion.tab('progress').click()
  await expect(companion.orbSummary).toBeVisible()
  expect(await page.locator(sheetBodySelector).evaluate((el) => el.scrollTop)).toBe(0)

  // Exercise reverse tabbing across the expanded collection.
  await companion.panel.locator('[data-orb-list] summary').click()
  const lastProgressControl = page.locator(sheetBodySelector).locator('button, a, input, select, summary').last()
  await lastProgressControl.scrollIntoViewIfNeeded()
  await lastProgressControl.focus()
  const progressVisited = await assertReverseTabUnobstructed(tabHeaderSelector, sheetBodySelector, 80)
  expect(progressVisited.length).toBeGreaterThan(14)

  // 3. 200% browser zoom check (via CSS zoom = 2) on both ChapterReading and My Guide drawer
  await page.evaluate(() => {
    document.documentElement.style.zoom = '2'
  })
  const zoomScroll = await page.locator(sheetBodySelector).evaluate((el) => ({
    scrollHeight: el.scrollHeight,
    clientHeight: el.clientHeight,
  }))
  expect(zoomScroll.scrollHeight).toBeGreaterThan(zoomScroll.clientHeight)
  await lastProgressControl.scrollIntoViewIfNeeded()
  await lastProgressControl.focus()
  await assertReverseTabUnobstructed(tabHeaderSelector, sheetBodySelector, 40)

  await guide.closeDrawer()
  await guide.openChapterReading()
  await lastLink.scrollIntoViewIfNeeded()
  await lastLink.focus()
  await assertReverseTabUnobstructed('.chapter-reading header', '.chapter-reading .chapter-reading-body', 30)
  await page.locator('.chapter-reading header button').click()

  // Reset zoom and verify mobile viewport (<= 760px)
  await page.evaluate(() => {
    document.documentElement.style.zoom = ''
  })
  await page.setViewportSize({ width: 390, height: 844 })
  await companion.open('plan')
  await companion.openCatalog()
  await expect(companion.panel.locator('[data-pick-target]').first()).toBeVisible()
  const mobileScroll = await page.locator(sheetBodySelector).evaluate((el) => ({
    scrollHeight: el.scrollHeight,
    clientHeight: el.clientHeight,
  }))
  expect(mobileScroll.clientHeight).toBeGreaterThan(100)
  expect(mobileScroll.scrollHeight).toBeGreaterThan(mobileScroll.clientHeight)
  const lastMobilePlan = page.locator(sheetBodySelector).locator('button, a, input, select, summary').last()
  await lastMobilePlan.scrollIntoViewIfNeeded()
  await lastMobilePlan.focus()
  await assertReverseTabUnobstructed(tabHeaderSelector, sheetBodySelector, 40)
})
