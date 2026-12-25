import { test, expect } from './fixtures.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('Shift+Tab keeps focused controls unobstructed in chapter reading and My Guide drawer', async ({
  page,
  guide,
  companion,
}) => {
  const OUTLINE_MARGIN = 4

  async function inspectActiveFocus(headerSelector: string, bodySelector: string) {
    return page.evaluate(
      ({ headerSel, bodySel, margin }) => {
        const active = document.activeElement
        const header = document.querySelector(headerSel)
        const body = document.querySelector(bodySel)
        if (!active || !header || !body) return { inside: false as const }
        if (!body.contains(active)) return { inside: false as const }
        const aRect = active.getBoundingClientRect()
        const hRect = header.getBoundingClientRect()
        const bRect = body.getBoundingClientRect()
        const label = (active.textContent ?? '').trim().slice(0, 60)
        return {
          inside: true as const,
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
  }

  async function assertBoundaryFocusUnobstructed(
    headerSelector: string,
    bodySelector: string,
    controlSelector: string,
    minControls: number,
  ): Promise<void> {
    const body = page.locator(bodySelector)
    const controls = body.locator(controlSelector)
    const count = await controls.count()
    expect(count).toBeGreaterThanOrEqual(minControls)

    const violations: string[] = []
    let checked = 0

    async function checkReverseTabSteps(steps: number) {
      for (let step = 0; step < steps; step++) {
        await page.keyboard.press('Shift+Tab')
        const state = await inspectActiveFocus(headerSelector, bodySelector)
        if (!state.inside) break
        checked++
        if (state.obscuredByHeader || state.clippedBottom) {
          violations.push(JSON.stringify(state))
        }
      }
    }

    async function probeAboveTopBoundary(targetIndex: number, steps: number) {
      const prepared = await body.evaluate(
        (el, { selector, idx }) => {
          const items = [...el.querySelectorAll<HTMLElement>(selector)].filter(
            (item) => item.getClientRects().length > 0,
          )
          const target = items[idx]
          if (!target) return false
          const elRect = el.getBoundingClientRect()
          const targetRect = target.getBoundingClientRect()
          // Scroll so `target` sits just above the top edge of the scroll container.
          el.scrollTop = Math.max(0, el.scrollTop + (targetRect.bottom - elRect.top) + 4)
          const updatedElRect = el.getBoundingClientRect()
          // Focus the first subsequent control that sits clearly below the top edge.
          const anchor = items.slice(idx + 1).find((item) => item.getBoundingClientRect().top >= updatedElRect.top + 8)
          if (!anchor) return false
          anchor.focus({ preventScroll: true })
          return true
        },
        { selector: controlSelector, idx: targetIndex },
      )
      if (prepared) await checkReverseTabSteps(steps)
    }

    // 1. Bottom probe: scroll last control into view, verify bottom non-clipping, and reverse-tab upward.
    const bottomControl = controls.last()
    await bottomControl.scrollIntoViewIfNeeded()
    await bottomControl.focus()
    const bottomInitial = await inspectActiveFocus(headerSelector, bodySelector)
    if (bottomInitial.inside) {
      checked++
      if (bottomInitial.obscuredByHeader || bottomInitial.clippedBottom) {
        violations.push(JSON.stringify(bottomInitial))
      }
    }
    await checkReverseTabSteps(2)

    // 2. Middle sticky-header boundary probe: position a middle control just above the sticky header,
    //    focus the next visible control below it, and Shift+Tab upward across the sticky-header boundary.
    const midIndex = Math.floor(count / 2)
    if (midIndex > 0 && midIndex < count - 1) {
      await probeAboveTopBoundary(midIndex, 3)
    }

    // 3. Top boundary probe: position the first control just above the top edge,
    //    focus the next visible control below it, and Shift+Tab across the first control into the header.
    await probeAboveTopBoundary(0, 4)

    expect(checked).toBeGreaterThan(0)
    expect(violations).toEqual([])
  }

  const interactiveSelector = 'button, a[href], input, select, summary'

  // 1. ChapterReading on /en/guide/public/apr-20
  await guide.gotoChapter('en', 'public/apr-20')
  await guide.openChapterReading()
  const readingBody = page.locator('.chapter-reading .chapter-reading-body')
  await expect(readingBody).toBeVisible()
  await assertBoundaryFocusUnobstructed(
    '.chapter-reading header',
    '.chapter-reading .chapter-reading-body',
    'a[href]',
    10,
  )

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

  await assertBoundaryFocusUnobstructed(tabHeaderSelector, sheetBodySelector, interactiveSelector, 6)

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
  await assertBoundaryFocusUnobstructed(tabHeaderSelector, sheetBodySelector, interactiveSelector, 15)

  // 3. 200% browser zoom check (via CSS zoom = 2) on both ChapterReading and My Guide drawer
  await page.evaluate(() => {
    document.documentElement.style.zoom = '2'
  })
  const zoomScroll = await page.locator(sheetBodySelector).evaluate((el) => ({
    scrollHeight: el.scrollHeight,
    clientHeight: el.clientHeight,
  }))
  expect(zoomScroll.scrollHeight).toBeGreaterThan(zoomScroll.clientHeight)
  await assertBoundaryFocusUnobstructed(tabHeaderSelector, sheetBodySelector, interactiveSelector, 15)

  await guide.closeDrawer()
  await guide.openChapterReading()
  await assertBoundaryFocusUnobstructed(
    '.chapter-reading header',
    '.chapter-reading .chapter-reading-body',
    'a[href]',
    10,
  )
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
  await assertBoundaryFocusUnobstructed(tabHeaderSelector, sheetBodySelector, interactiveSelector, 6)
})
