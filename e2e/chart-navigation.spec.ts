import type { Page } from '@playwright/test'
import { test, expect } from './fixtures.ts'
import { waitForHydration } from './helpers.ts'

async function assertCentered(page: Page, id: string, horizontal = false) {
  await expect(page.locator('.node.focused[data-node="' + id + '"]')).toBeVisible()
  await page.evaluate(() => document.fonts.ready)
  await page.waitForFunction((horizontal) => {
    const pane = document.querySelector<HTMLElement>('.viewport')!
    const card = pane.querySelector('.node.focused')!.getBoundingClientRect()
    const bounds = pane.getBoundingClientRect()
    const bottom = Math.min(
      bounds.bottom,
      innerWidth <= 760 ? document.querySelector('.drawer')!.getBoundingClientRect().top : innerHeight,
    )
    const right = innerWidth > 760 ? document.querySelector('.drawer')!.getBoundingClientRect().left : bounds.right
    const x = card.left + card.width / 2
    const y = card.top + card.height / 2
    return (
      Math.abs(y - (bounds.top + bottom) / 2) < 3 &&
      (!horizontal || Math.abs(x - (bounds.left + right) / 2) < 2) &&
      x > bounds.left &&
      x < bounds.right &&
      document.elementFromPoint(x, y)?.closest('.node.focused')
    )
  }, horizontal)
  expect(await page.evaluate(() => document.documentElement.scrollHeight)).toBe(await page.evaluate(() => innerHeight))
}

test.use({ viewport: { width: 1440, height: 900 } })

test.describe(() => {
  test.use({ viewport: { width: 1280, height: 720 } })

  test('Escape restores deep-link focus and arrows follow graph edges', async ({ page, guide }) => {
    await guide.gotoChapter('zh', 'public/apr-15', 'apr15_0020')
    await page.reload()
    await expect(guide.drawer).toBeFocused()
    await page.keyboard.press('Escape')
    await expect(page.locator('[data-node=apr15_0020] .node-main:focus[tabindex="0"]')).toBeVisible()
    await guide.gotoChapter('zh', 'public/apr-24')
    await page.evaluate(() => {
      location.hash = 'apr24_0690'
    })
    await expect(page).toHaveURL('/zh/guide/public/apr-24?node=apr24_0690')
    await expect(guide.drawer).toBeFocused()
    await page.keyboard.press('Escape')
    await expect(guide.drawer).toBeHidden()
    await expect(guide.chartCard('apr24_0690').locator('.node-main')).toBeFocused()
    const focused = () => page.locator('[data-node]:has(.node-main:focus)').getAttribute('data-node')
    await page.keyboard.press('ArrowDown')
    const options = ['apr24_0700', 'apr24_0710', 'apr24_0720', 'apr24_0730']
    const start = options.indexOf((await focused())!)
    expect(start >= 0, 'Down follows the prank menu edge').toBeTruthy()
    for (let i = start; i > 0; i--) await page.keyboard.press('ArrowLeft')
    expect(await focused()).toBe(options[0])
    for (const id of options.slice(1)) {
      await page.keyboard.press('ArrowRight')
      expect(await focused()).toBe(id)
    }
    await page.keyboard.press('ArrowLeft')
    expect(await focused()).toBe(options[2])
    await page.keyboard.press('ArrowUp')
    expect(await focused()).toBe('apr24_0690')
  })
})

test.describe(() => {
  test.use({ viewport: { width: 390, height: 844 } })

  test('first fork fits the mobile viewport', async ({ page }) => {
    for (const section of ['public/apr-15', 'misae']) {
      await page.goto('/zh/guide/' + section)
      await waitForHydration(page)
      if (section === 'misae') await expect(page.locator('.zoom-reset')).toHaveText('91%')
      const visible = await page.locator('.node[data-layer="2"]').evaluateAll(
        (cards) =>
          cards.filter((card) => {
            const bounds = card.getBoundingClientRect()
            return bounds.left >= 0 && bounds.right <= innerWidth
          }).length,
      )
      expect(visible, section).toBe(section === 'misae' ? 3 : 2)
    }
  })
})

test.describe(() => {
  test.use({ viewport: { width: 390, height: 844 } })

  test('mobile chapter headings fit beside the close button in every language', async ({ page, guide }) => {
    for (const prefix of ['en', 'ja', 'zh']) {
      await guide.gotoChapter(prefix, 'nagisa')
      await guide.openChapterReading()
      const title = page.locator('.chapter-reading header strong')
      await expect(title).toBeVisible()
      await page.evaluate(() => document.fonts.ready)
      if (prefix === 'en') await expect(title).toHaveText(/May 11$/, { useInnerText: true })
      expect(
        await title.evaluate((el) => {
          const box = el.getBoundingClientRect()
          const close = el.parentElement!.querySelector('button')!.getBoundingClientRect()
          return (
            el.scrollWidth <= el.clientWidth &&
            el.scrollHeight <= el.clientHeight &&
            box.left >= 0 &&
            box.right <= close.left &&
            close.right <= innerWidth &&
            box.top >= 0 &&
            box.bottom <= innerHeight
          )
        }),
        prefix,
      ).toBeTruthy()
    }
  })
})

test.describe(() => {
  test.use({ viewport: { width: 320, height: 568 } })

  test('zoom controls fit at 320px in all languages', async ({ page, guide }) => {
    await guide.gotoChapter('en', 'public/apr-24')
    const reset = page.getByRole('button', { name: /^\d+% — Reset zoom to 100%$/ })
    await waitForHydration(page)
    // At 320px the first fork fits at full size. The distant menu requires panning.
    await expect(reset).toHaveText('100%')
    for (const id of ['apr24_0030', 'apr24_0040']) {
      const box = (await guide.chartCard(id).boundingBox())!
      expect(box.x).toBeGreaterThanOrEqual(0)
      expect(box.x + box.width).toBeLessThanOrEqual(320)
    }
    const openingZoom = await reset.innerText()
    const checkZoomBar = async () =>
      expect(
        await page.locator('.zoom').evaluate((bar) => {
          const bounds = bar.getBoundingClientRect()
          return (
            bounds.left >= 0 &&
            bounds.right <= innerWidth &&
            bar.scrollWidth <= bar.clientWidth &&
            [...bar.querySelectorAll('button, select')].every((button) => {
              const rect = button.getBoundingClientRect()
              return rect.height >= 36 && rect.width >= 36 && rect.top >= bounds.top && rect.bottom <= bounds.bottom
            })
          )
        }),
        'Mobile zoom controls fit the viewport with comfortable touch targets',
      ).toBeTruthy()
    await checkZoomBar()
    await expect(page.locator('.zoom select')).toHaveCount(0)
    const storedZoom = () => page.evaluate(() => localStorage.getItem('clannad:zoom'))
    const manualZoom = await storedZoom()
    await page.locator('.zoom-fit').click()
    const fitted = parseInt(await reset.innerText(), 10)
    await expect(reset).toHaveAttribute('aria-label', fitted + '% — Reset zoom to 100%')
    expect(fitted >= 35 && fitted < 100, 'Tall chapters fit at a legible scale').toBeTruthy()
    expect(await storedZoom()).toBe(manualZoom)
    await page.reload()
    await waitForHydration(page)
    await expect(reset).toHaveText(openingZoom)
    await reset.click()
    await expect(reset).toHaveText('100%', { useInnerText: true })
    await page.setViewportSize({ width: 1024, height: 768 })
    await page.locator('.zoom-fit').click()
    expect(
      await page.locator('.viewport').evaluate((el) => el.scrollWidth - el.clientWidth),
      'Width-limited Fit includes both chart margins',
    ).toBe(0)
    await page.setViewportSize({ width: 320, height: 568 })
    for (const lang of ['zh', 'en', 'ja']) {
      await guide.gotoChapter(lang, 'tomoyo')
      await expect(page.locator('.zoom select')).toBeVisible()
      await checkZoomBar()
    }
  })
})

test('chart region, tab stops, keyboard pan and drawer focus', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'nagisa')
  const viewport = page.locator('.viewport')
  await expect(viewport).toHaveAttribute('role', 'region')
  await expect(viewport).toHaveAttribute('aria-label')
  expect(
    await viewport.evaluate((element) => {
      const id = element.getAttribute('aria-describedby')
      return id && document.getElementById(id)?.textContent?.trim()
    }),
    'The flowchart region describes keyboard navigation',
  ).toBeTruthy()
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
  await checkDrawer()

  const tabStops = await viewport.locator('.node button').evaluateAll((buttons) => {
    const active = buttons.filter((button) => button.tabIndex === 0)
    return {
      cards: new Set(active.map((button) => button.closest('.node'))).size,
      count: active.length,
      skipped: buttons.filter((button) => button.tabIndex === -1).length,
    }
  })
  expect(tabStops.cards).toBe(1)
  expect(tabStops.count <= 4 && tabStops.skipped > 100).toBeTruthy()
  const activeCard = viewport.locator('.node-main[tabindex="0"]')
  const firstId = await viewport
    .locator('[data-node]')
    .filter({ has: page.locator('.node-main[tabindex="0"]') })
    .getAttribute('data-node')
  const firstCard = guide.chartCard(firstId!).locator('.node-main')
  await viewport.focus()
  await page.keyboard.press('Tab')
  await expect(firstCard).toBeFocused()
  expect(
    await viewport.evaluate((element) => {
      const hint = document.getElementById(element.getAttribute('aria-describedby')!)!
      const rect = hint.getBoundingClientRect()
      const zoom = document.querySelector('.zoom')!.getBoundingClientRect()
      return (
        rect.width > 1 &&
        rect.height > 1 &&
        getComputedStyle(hint).clip === 'auto' &&
        rect.bottom <= zoom.top &&
        document.documentElement.scrollHeight === innerHeight
      )
    }),
    'Tab reveals the keyboard hint without overlapping zoom controls or extending the page',
  ).toBeTruthy()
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
    expect(
      await viewport.evaluate((element) => {
        const card = element.querySelector('.node:has(.node-main:focus)')!.getBoundingClientRect()
        const bounds = element.getBoundingClientRect()
        const sheet = document.querySelector('.drawer')!.getBoundingClientRect()
        return (
          card.top >= bounds.top &&
          card.bottom <= Math.min(bounds.bottom, sheet.top) &&
          document.documentElement.scrollHeight === innerHeight
        )
      }),
      key + ' keeps the focused card visible above the mobile drawer',
    ).toBeTruthy()
  }
  await guide.closeDrawer()
})

test('keyboard focus, drawers and panels leave every chart top unchanged', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-15')
  const viewport = page.locator('.viewport')
  const first = guide.chartCard('apr15_0010').locator('.node-main')
  const neighbor = guide.chartCard('apr15_0020').locator('.node-main')
  await expect(first).toBeInViewport()
  const tops = () =>
    page.locator('.viewport, .viewport .node').evaluateAll(async (elements) => {
      await document.fonts.ready
      await new Promise((resolve) => requestAnimationFrame(() => requestAnimationFrame(resolve)))
      return elements.map((element) => element.getBoundingClientRect().top)
    })
  const initial = await tops()
  await viewport.focus()
  await page.keyboard.press('Tab')
  await expect(first).toBeFocused()
  await expect(page.locator('.node-main:focus-visible')).toBeVisible()
  const hint = page.locator('.chart-keyboard-hint')
  await expect(hint).toHaveCSS('pointer-events', 'none')
  expect(await hint.evaluate((element) => element.getBoundingClientRect().bottom)).toBeLessThanOrEqual(
    await guide.chartCard('apr15_0010').evaluate((element) => element.getBoundingClientRect().top),
  )
  expect(await tops()).toEqual(initial)
  await page.keyboard.press('Enter')
  await expect(guide.drawer).toBeFocused()
  expect(await tops()).toEqual(initial)
  await page.keyboard.press('Escape')
  await expect(first).toBeFocused()
  const afterEscape = await page
    .locator('.viewport, .viewport .node')
    .evaluateAll((elements) => elements.map((element) => element.getBoundingClientRect().top))
  expect(afterEscape).toEqual(initial)
  const box = (await neighbor.boundingBox())!
  await page.mouse.click(box.x + box.width / 2, box.y + box.height / 2)
  await expect(guide.drawer).toBeVisible()
  await expect(guide.chartCard('apr15_0020')).toHaveClass(/focused/)
  const sheetWidth = '372px' // --sheet-width at 1440px
  await expect(guide.drawer).toHaveCSS('width', sheetWidth)
  expect(await tops()).toEqual(initial)
  await guide.closeDrawer()
  await expect(guide.drawer).not.toBeAttached()
  expect(await tops()).toEqual(initial)
  await companion.open()
  await expect(companion.panel).toBeVisible()
  await expect(guide.drawer).toHaveCSS('width', sheetWidth)
  expect(await tops()).toEqual(initial)
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  expect(await tops()).toEqual(initial)
  await guide.openChapterReading()
  await expect(guide.reading).toHaveJSProperty('open', true)
  expect(await tops()).toEqual(initial)
  await page.keyboard.press('Escape')
  await expect(guide.reading).toHaveJSProperty('open', false)
  expect(await tops()).toEqual(initial)
})

test('warmed reading leaves graph fragments to the drawer and restores summary focus', async ({ page, guide }) => {
  // Client navigation starts without SSR chapter content and warms it on idle.
  await guide.gotoChapter('en', 'intro')
  await page.locator('.nav a[href="/en/guide/public/apr-18"]').click()
  await expect(guide.chartCard('apr18_0310')).toBeAttached()
  await page.waitForTimeout(900)
  const target = guide.reading.locator('#apr18_0310')
  const heading = guide.reading.locator('li:has(> a[data-chart][href="#apr18_0310"]) > h2')
  await expect(heading).toHaveText(/\S/)
  await expect(guide.reading.locator('li[id]')).toHaveCount(0)
  await page.evaluate(() => {
    location.hash = 'apr18_0310'
  })
  await expect(guide.drawer).toBeFocused()
  await expect(guide.reading).toHaveJSProperty('open', false)
  await expect(page).toHaveURL('/en/guide/public/apr-18?node=apr18_0310')
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  await expect(guide.chartCard('apr18_0310').locator('.node-main')).toBeFocused()
  await guide.openChapterReading()
  await guide.reading.locator('#apr18_0290 a[href$="#apr18_0310"]').first().click()
  await expect(target).toBeFocused()
  await page.keyboard.press('Escape')
  await expect(guide.reading).toHaveJSProperty('open', false)
  await expect(guide.reading.locator('summary')).toBeFocused()
  await expect(target).not.toBeAttached()
  await expect(heading).toHaveText(/\S/)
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

test('the desktop drawer leaves chart cards stationary at 960px', async ({ page, guide }) => {
  await page.setViewportSize({ width: 960, height: 768 })
  await guide.gotoChapter('en', 'public/apr-14')
  await page.evaluate(() => document.fonts.ready)
  const card = guide.chartCard('apr14_0020')
  const before = await card.boundingBox()
  await guide.openNode('apr14_0020')
  expect(await card.boundingBox()).toEqual(before)
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  expect(await card.boundingBox()).toEqual(before)
})

test('minimap and zoom keep the chart center in the uncovered desktop area', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'nagisa', 'nagisa_0690')
  await expect(guide.drawer).toBeFocused()
  await page.locator('.minimap').click()
  const centerError = () =>
    page.evaluate(() => {
      const chart = document.querySelector('.canvas')!.getBoundingClientRect()
      const left = document.querySelector('.viewport')!.getBoundingClientRect().left
      const right = document.querySelector('.drawer')!.getBoundingClientRect().left
      return Math.abs(chart.left + chart.width / 2 - (left + right) / 2)
    })
  await expect.poll(centerError).toBeLessThan(1)
  for (const [name, scale] of [
    ['Zoom in', '125%'],
    ['Zoom out', '100%'],
  ]) {
    await page.getByRole('button', { name, exact: true }).click()
    await expect(page.locator('.zoom-reset')).toHaveText(scale)
    await expect.poll(centerError).toBeLessThan(1)
  }
})

test('desktop selection and Escape preserve chart coordinates', async ({ page, guide }) => {
  await guide.gotoChapter('zh', 'nagisa')
  const targets = ['nagisa_0390', 'nagisa_0690', 'nagisa_0800']
  const ids = ['nagisa_0490', ...targets]
  const geometry = () =>
    page.locator('.canvas').evaluate(async (canvas, ids) => {
      await document.fonts.ready
      await new Promise((resolve) => requestAnimationFrame(() => requestAnimationFrame(resolve)))
      return ids.map((id) => {
        const card = canvas.querySelector<HTMLElement>(`[data-node="${id}"]`)!
        return { id, x: card.offsetLeft, y: card.offsetTop, width: card.offsetWidth, height: card.offsetHeight }
      })
    }, ids)
  const initial = await geometry()
  expect(initial.map((card) => card.width)).toEqual(ids.map(() => 224))
  for (const id of targets) {
    await guide.openNode(id)
    await expect(guide.chartCard(id)).toHaveClass(/focused/)
    expect(await geometry()).toEqual(initial)
    await expect(guide.chartCard(id)).toBeInViewport({ ratio: 1 })
  }
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  expect(await geometry()).toEqual(initial)
})

for (const [width, height] of [
  [1440, 900],
  [390, 844],
]) {
  test(`locate centers the selected card in the visible chart at ${width}px`, async ({ page, guide }) => {
    await page.setViewportSize({ width, height })
    const id = 'nagisa_0690'
    await guide.gotoChapter('zh', 'nagisa', id)
    await assertCentered(page, id)
    const card = guide.chartCard(id)
    const url = page.url()
    const historyLength = await page.evaluate(() => history.length)
    const cardWidth = await card.evaluate((el) => el.getBoundingClientRect().width)
    await page.locator('.viewport').evaluate((el) => el.scrollTo(0, 0))
    await expect(card).not.toBeInViewport()
    const locate = guide.drawer.getByRole('button', { name: '在流程图中定位' })
    const arrival = await card.locator('.arrival').elementHandle()
    await locate.click()
    await assertCentered(page, id, true)
    await expect(locate).toBeFocused()
    await expect(page).toHaveURL(url)
    expect(await page.evaluate(() => history.length)).toBe(historyLength)
    expect(await card.evaluate((el) => el.getBoundingClientRect().width)).toBe(cardWidth)
    await expect.poll(() => arrival!.evaluate((el) => el.isConnected)).toBe(false)
    await expect(card.locator('.arrival')).toBeAttached()
    if (width < 760) return

    await guide.openNode('nagisa_0010')
    await locate.click()
    await assertCentered(page, 'nagisa_0010', true)
    await guide.openNode('nagisa_0490')
    await expect(guide.chartCard('nagisa_0490')).toHaveClass(/focused/)
    await locate.click()
    await assertCentered(page, 'nagisa_0490', true)

    const right = 'nagisa_0820'
    await guide.gotoChapter('zh', 'nagisa', right)
    await assertCentered(page, right)
    const pane = page.locator('.viewport')
    const scrollWidth = () => pane.evaluate((el) => el.scrollWidth)
    const originalWidth = await scrollWidth()
    await pane.evaluate((el) => el.scrollTo(0, 0))
    await locate.click()
    await assertCentered(page, right, true)
    expect(await scrollWidth()).toBeGreaterThan(originalWidth)

    const edge = guide.chartCard(right)
    const left = () => edge.evaluate((el) => el.getBoundingClientRect().left)
    const centered = await left()
    await edge.hover()
    await page.mouse.wheel(-400, 0)
    await expect.poll(scrollWidth).toBe(originalWidth)
    await expect.poll(left).toBeCloseTo(centered + 400, 0)
  })
}

test('cards stay inside the rail and drawer bounds', async ({ page }) => {
  // Real viewport bounds include the navigation rail and the open detail drawer.
  for (const [chapter, width, height, ids] of [
    ['public/apr-17', 1550, 950, ['apr17_0270', 'apr17_0280']],
    ['fuuko?node=fuuko_0190', 1440, 920, ['fuuko_0190']],
  ] as const) {
    await page.setViewportSize({ width, height })
    await page.goto('/zh/guide/' + chapter)
    await waitForHydration(page)
    const viewport = page.locator('.viewport')
    if (chapter.startsWith('public')) {
      await viewport.dispatchEvent('wheel')
      await viewport.evaluate((el) => {
        el.scrollTop = 1850
      })
    }
    await page.waitForFunction((ids) => {
      const bounds = document.querySelector('.viewport')!.getBoundingClientRect()
      return ids.every((id) => {
        const card = document.querySelector('[data-node="' + id + '"]')!.getBoundingClientRect()
        return (
          card.width === 224 &&
          card.left >= bounds.left + 28 &&
          card.right <= bounds.right &&
          card.top >= bounds.top &&
          card.bottom <= bounds.bottom
        )
      })
    }, ids)
  }
})

test('reading follows chapter fragments without the previous query', async ({ page, guide }) => {
  // A pending cross-chapter fragment must not pick up the previous chapter's query.
  await guide.gotoChapter('en', 'public/apr-20', 'apr20_0360')
  const chapterShell = await page.locator('.app').elementHandle()
  await guide.openChapterReading()
  await expect(page.locator('.chapter-reading #apr20_0360 h2')).not.toHaveCSS('user-select', 'none')
  await page.locator('.chapter-reading a[href="/en/guide/kotomi#kotomi_0010"]').click()
  await expect(page).toHaveURL('/en/guide/kotomi?node=kotomi_0010')
  await expect(guide.drawer).toBeVisible()
  expect(await chapterShell.evaluate((el) => el.isConnected)).toBeTruthy()

  await guide.gotoChapter('zh', 'public/apr-21', 'apr21_0600')
  await expect(guide.drawer.locator('.jump')).toHaveText('继续前往 · 美佐枝线 4月21日', { useInnerText: true })
  await guide.openChapterReading()
  const misaeLink = page.locator('.chapter-reading #apr21_0600 a[href="/zh/guide/misae#misae_0010"]')
  await expect(misaeLink).toHaveText('美佐枝线 4月21日', { useInnerText: true })
})

test('gunfight return focuses the original menu', async ({ guide }) => {
  await guide.gotoChapter('en', 'gunfight', 'gunfight_0200')
  await guide.chartCard('gunfight_0200').locator('.node-jump').click()
  await expect(guide.chartCard('gunfight_0180')).toHaveClass(/focused/)
})

test('rail popover fits beneath the heading and restores focus', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'public/apr-18', 'apr18_0290')
  await expect(page.locator('.menu-alternative')).toHaveCount(3)
  await guide.closeDrawer()
  await page.locator('.sidebar-collapse-btn').click()
  await page.locator('.rail-public-btn').click()
  await expect(page.locator('.rail-public-popover a').first().and(page.locator(':focus'))).toBeVisible()
  const popover = await page.locator('.rail-public-popover').boundingBox()
  const heading = await page.locator('.chapter h1').boundingBox()
  expect(popover && heading && popover.y >= heading.y + heading.height).toBeTruthy()
  await page.keyboard.press('Escape')
  await expect(page.locator('.rail-public-btn:focus[aria-expanded=false]')).toBeVisible()
  await page.locator('.sidebar-collapse-btn').click()
})

test.describe(() => {
  test.use({ viewport: { width: 320, height: 640 } })

  test('mobile legend rows fit and return focus on Escape', async ({ page, guide }) => {
    const dialog = page.locator('.guide-dialog')
    const tabs = dialog.getByRole('tab')
    await guide.gotoChapter('en', 'public/apr-18')
    await page.locator('.guide-help-btn').click()
    await expect(page.locator('.guide-dialog')).toBeVisible()
    for (const tab of await tabs.all()) {
      await tab.click()
      expect(
        await dialog.getByRole('tabpanel').evaluate((el) => {
          el.scrollTop = el.scrollHeight
          return (
            el.scrollWidth <= el.clientWidth &&
            el.scrollHeight <= el.clientHeight + el.scrollTop + 1 &&
            [...el.querySelectorAll('.node, dt, dd, li')].every(
              (item) => item.scrollWidth <= item.clientWidth + 1 && item.scrollHeight <= item.clientHeight + 1,
            )
          )
        }),
        'Every mobile legend row fits and the last one is reachable',
      ).toBeTruthy()
    }
    await expect(dialog.locator('.event-legend li')).toHaveCount(8)
    await page.keyboard.press('Escape')
    await expect(page.locator('.guide-help-btn:focus')).toBeVisible()
  })
})

test.describe(() => {
  test.use({ viewport: { width: 900, height: 768 } })
  test('mobile navigation traps focus and dismisses competing drawers', async ({ page, guide, companion }) => {
    const statusBar = page.locator('.app > footer')
    await guide.gotoChapter('en', 'misae', 'missing')
    await expect(page).toHaveURL('/en/guide/misae')
    await expect(page.locator('.chapter-eyebrow')).toHaveText('April 21', { useInnerText: true })
    await companion.trigger.press('Enter')
    await expect(page.locator('.drawer:focus-within .companion-panel')).toBeVisible()
    await page.locator('.site-header .menu').click()
    const mobileNav = page.locator('div.nav.open[role=dialog][aria-modal=true]')
    await expect(mobileNav.locator('a[aria-current=page]:focus')).toBeVisible()
    await expect(statusBar).toBeHidden()
    await expect(mobileNav.locator('footer time')).toBeVisible()
    await mobileNav.locator('a').first().focus()
    await page.keyboard.press('Shift+Tab')
    await expect(mobileNav.locator('button:focus')).toBeVisible()
    await expect(guide.drawer).toHaveCount(0)
    await page.keyboard.press('Escape')
    await expect(page.locator('.site-header .menu:focus')).toBeVisible()
    await page.goto('/en/guide/misae#tomoyo_0950')
    await expect(page).toHaveURL('/en/guide/tomoyo?node=tomoyo_0950')
    await expect(guide.drawer).toBeVisible()
    await page.setViewportSize({ width: 960, height: 768 })
    await companion.trigger.press('Enter')
    await expect(page.locator('.drawer:focus-within .companion-panel')).toBeVisible()
    await expect(page.locator('.app')).toHaveAttribute('data-sidebar-collapsed', 'false')
    await page.locator('.sidebar-collapse-btn').click()
    await expect(page.locator('.app')).toHaveAttribute('data-sidebar-collapsed', 'true')
    await expect(companion.panel).toBeVisible()
    await guide.openChapterReading()
    await page.locator('.return-public-link').click()
    await expect(page.locator('.chapter-reading:not([open])')).toBeVisible()
  })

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

test('deep links center cards at saved zoom across locales and drawer widths', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'intro')
  await page.evaluate(() => localStorage.setItem('clannad:zoom', '1.25'))
  await guide.gotoChapter('en', 'public/apr-20', 'apr20_0360')
  await expect(guide.drawer.getByRole('button', { name: 'Scroll into view' })).toBeVisible()
  await expect(page.locator('.zoom-reset').filter({ hasText: '125%' })).toBeVisible()
  await assertCentered(page, 'apr20_0360')
  await page.locator('.zoom-reset').click()
  await assertCentered(page, 'apr20_0360')
  await guide.switchLanguage('ja')
  await expect(guide.drawer.getByRole('button', { name: 'フローチャートで表示' })).toBeVisible()
  await assertCentered(page, 'apr20_0360')
  const beforeClose = await page.locator('.viewport').evaluate((el) => el.scrollTop)
  expect(beforeClose > 300).toBeTruthy()
  await guide.closeDrawer()
  await expect(guide.drawer).not.toBeAttached()
  expect(Math.abs((await page.locator('.viewport').evaluate((el) => el.scrollTop)) - beforeClose) < 3).toBeTruthy()
  await guide.gotoChapter('en', 'public/apr-14', 'fuuko_0800')
  await expect(page).toHaveURL('/en/guide/fuuko?node=fuuko_0800')
  await assertCentered(page, 'fuuko_0800')
  await page.goto('/en/guide/fuuko#fuuko_0800')
  await expect(page).toHaveURL('/en/guide/fuuko?node=fuuko_0800')
  await assertCentered(page, 'fuuko_0800')
  await expect(page.locator('.chapter-reading:not([open])')).toBeVisible()
  await guide.openChapterReading()
  await page.locator('.chapter-reading #fuuko_0800 a[data-chart]').click()
  await assertCentered(page, 'fuuko_0800')
  for (const width of [760, 761, 960, 1440]) {
    await page.setViewportSize({ width, height: 900 })
    await assertCentered(page, 'fuuko_0800')
    expect(await guide.drawer.evaluate((el) => el.clientWidth === innerWidth), 'Bottom sheet ends at 760px').toBe(
      width === 760,
    )
    if (width > 760) {
      expect(
        await guide.drawer.evaluate((el) => {
          const sheet = el.getBoundingClientRect()
          const book = document.querySelector('.book')!.getBoundingClientRect()
          return (
            getComputedStyle(el).position !== 'fixed' &&
            sheet.right === book.right &&
            sheet.top === book.top &&
            sheet.bottom === book.bottom
          )
        }),
        'Drawer shares the book row at ' + width + 'px',
      ).toBeTruthy()
    }
  }
})

test.describe(() => {
  test.use({ viewport: { width: 320, height: 740 } })

  test('320px skip link, localized controls and repeated search centering', async ({ page, guide, search }) => {
    const enSearch = page.getByRole('combobox', { name: 'Search the guide' })
    // Mobile layout and localized controls.
    await guide.gotoChapter('zh', 'public/apr-20')
    await expect(page.locator('.node').first()).toBeVisible()
    // SSR renders the desktop label before client viewport hydration switches to narrow mode.
    await expect(page.locator('.zoom button').last().filter({ hasText: '适宽' })).toBeVisible()
    const mobile = await page.evaluate(() => {
      const mast = document.querySelector<HTMLElement>('.site-header')
      const brand = document.querySelector<HTMLElement>('.brand')
      const search = document.querySelector<HTMLButtonElement>('button.search')
      const skip = document.querySelector<HTMLElement>('.skip-link')
      const zoomFit = [...document.querySelectorAll<HTMLElement>('.zoom button')].at(-1)
      if (!mast || !brand || !search || !skip) throw new Error('mobile controls missing')
      return {
        mastBg: getComputedStyle(mast).backgroundColor,
        brandColor: getComputedStyle(brand).color,
        searchWidth: search.clientWidth,
        skip: skip.getBoundingClientRect().toJSON(),
        zoomFit: zoomFit?.textContent,
      }
    })
    expect(mobile.mastBg, 'Light translucent header surface').toMatch(/^rgba?\(255, 255, 255/)
    expect(mobile.brandColor, 'Deep twilight-slate brand ink').toBe('rgb(27, 43, 58)')
    expect(mobile.searchWidth > 200, 'Mobile search trigger must be usable').toBeTruthy()
    expect(mobile.skip.top < 0, 'Skip link stays out of the layout until focused').toBeTruthy()
    expect(mobile.zoomFit).toBe('适宽')
    await page.locator('.skip-link').focus()
    await expect(page.locator('.skip-link')).toBeInViewport({ ratio: 1 })
    await guide.switchLanguage('en')
    await expect(page.locator('.zoom button').last()).toHaveText('Fit width', { useInnerText: true })
    expect((await page.evaluate(() => document.documentElement.scrollWidth)) <= 320).toBeTruthy()
    await search.open()
    await page.getByRole('combobox', { name: 'Search the guide' }).fill('massage her nose')
    const narrowResults = search.results
    await expect(narrowResults.getByRole('option').first()).toBeVisible()
    const resultsBox = await narrowResults.boundingBox()
    expect(
      resultsBox && resultsBox.x >= 0 && resultsBox.x + resultsBox.width <= 320,
      'Search results fit at 320px',
    ).toBeTruthy()
    await narrowResults.getByRole('option').first().click()
    await expect(page).toHaveURL('/en/guide/fuuko?node=fuuko_0800')
    await assertCentered(page, 'fuuko_0800')
    await page.locator('.viewport').evaluate((el) => {
      el.scrollTop = 0
    })
    await search.open()
    await enSearch.fill('massage her nose')
    await narrowResults.getByRole('option').first().click()
    await assertCentered(page, 'fuuko_0800')
  })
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

test('return links include the remembered date once at both widths', async ({ page, guide }) => {
  for (const [lang, sectionId] of [
    ['zh', 'nagisa'],
    ['en', 'misae'],
    ['ja', 'fuuko'],
  ]) {
    await guide.gotoChapter(lang, 'public/apr-26')
    const date = await page.locator('.chapter-title h1').innerText()
    await guide.gotoChapter(lang, sectionId)
    const link = page.locator('.return-public-link')
    await expect(link).toHaveAttribute('href', '/' + lang + '/guide/public/apr-26')
    for (const width of [1440, 350]) {
      await page.setViewportSize({ width, height: 900 })
      const text = await link.textContent()
      expect(text!.split(date)).toHaveLength(2)
      await expect(link).toHaveAccessibleName(text!)
    }
  }
})

for (const touch of [false, true]) {
  test.describe(touch ? 'mobile minimap' : 'desktop minimap', () => {
    test.use({
      hasTouch: touch,
      isMobile: touch,
      viewport: touch ? { width: 390, height: 844 } : { width: 1440, height: 900 },
    })
    test('pointer and keyboard move the viewport', async ({ page, guide }) => {
      await guide.gotoChapter('en', 'after-story')
      await checkMinimap(page, touch)
    })
  })
}

async function checkMinimap(page: Page, touch: boolean) {
  const minimap = page.locator('.minimap')
  if (touch) {
    await expect(minimap).toBeHidden()
    await page.locator('.zoom button[aria-pressed=false]').click()
  }
  await expect(minimap).toBeVisible()
  const viewport = page.locator('.viewport')
  const scroll = () => viewport.evaluate((el) => ({ left: el.scrollLeft, top: el.scrollTop }))
  const room = await viewport.evaluate((el) => ({
    left: el.scrollWidth - el.clientWidth,
    top: el.scrollHeight - el.clientHeight,
  }))
  expect(room.top).toBeGreaterThan(1)
  const box = await minimap.boundingBox()
  if (!box) throw new Error('Missing minimap bounds')
  const before = await scroll()
  // Tap opposite the current position to avoid clamping to the same corner.
  const fraction = (position: number, max: number) => (max <= 1 ? 0.5 : position > max / 2 ? 0.18 : 0.82)
  const x = box.x + box.width * fraction(before.left, room.left)
  const y = box.y + box.height * fraction(before.top, room.top)
  if (touch) await page.touchscreen.tap(x, y)
  else await page.mouse.click(x, y)
  await expect
    .poll(async () => {
      const after = await scroll()
      return Math.max(Math.abs(after.left - before.left), Math.abs(after.top - before.top))
    })
    .toBeGreaterThan(1)
  await minimap.press('Home')
  await expect.poll(scroll).toEqual({ left: 0, top: 0 })
  await minimap.press('ArrowDown')
  await expect.poll(async () => (await scroll()).top).toBeGreaterThanOrEqual(room.top > 1 ? 1 : 0)
  if (!touch) {
    await minimap.press('Home')
    await expect.poll(scroll).toEqual({ left: 0, top: 0 })
    await page.mouse.move(box.x + box.width * 0.25, box.y + box.height * 0.25)
    await page.mouse.down()
    await page.mouse.move(box.x + box.width * 0.65, box.y + box.height * 0.65, { steps: 6 })
    await page.mouse.up()
    await expect
      .poll(async () => {
        const { left, top } = await scroll()
        return Math.max(left, top)
      })
      .toBeGreaterThan(1)
  }
}

for (const [width, height] of [
  [1440, 900],
  [390, 844],
]) {
  test(`Escape keeps the next pointer target stationary at ${width}px`, async ({ page, guide }) => {
    await page.setViewportSize({ width, height })
    await guide.gotoChapter('en', 'fujibayashi')
    await page.evaluate(() => document.fonts.ready)
    const next = guide.chartCard('fujibayashi_0040').locator('.node-main')
    await guide.openNode('fujibayashi_0030')
    await expect(guide.drawer).toBeFocused()
    await page.mouse.move(0, 0)
    const top = (await next.boundingBox())!.y
    await page.keyboard.press('Escape')
    await expect(guide.drawer).not.toBeAttached()
    const box = (await next.boundingBox())!
    expect(box.y).toBe(top)
    // The bottom sheet can pan the neighboring card partly beyond the right edge.
    await page.mouse.click((box.x + Math.min(width, box.x + box.width)) / 2, box.y + box.height / 2)
    await expect(guide.drawer).toBeVisible()
    await expect(guide.chartCard('fujibayashi_0040')).toHaveClass(/focused/)
  })
}

for (const [section, opener, neighbor] of [
  ['misae', 'misae_0020', 'misae_0060'],
  ['public/apr-14', 'apr14_0020', 'apr14_0040'],
  ['kotomi', 'kotomi_0020', 'kotomi_0060'],
]) {
  test(`Escape restores the original pointer target in ${section}`, async ({ page, guide }) => {
    await guide.gotoChapter('en', section)
    await page.evaluate(() => document.fonts.ready)
    const card = guide.chartCard(neighbor).locator('.node-main')
    const before = (await card.boundingBox())!
    const x = before.x + 12
    const y = before.y + before.height / 2
    await page.mouse.move(x, y)
    await guide.openNode(opener)
    await expect(guide.drawer).toBeFocused()
    await page.mouse.move(x, y)
    const open = await card.boundingBox()
    expect(open).toEqual(before)
    await page.keyboard.press('Escape')
    await expect(guide.drawer).not.toBeAttached()
    await expect(guide.chartCard(opener).locator('.node-main')).toBeFocused()
    expect(await card.boundingBox()).toEqual(open)
    await page.mouse.click(x, y)
    await expect(guide.chartCard(neighbor)).toHaveClass(/focused/)
  })
}

test('Escape returns to the link that opened a chart card from reading', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'public/apr-25')
  await guide.openChapterReading()
  const opener = guide.reading.locator('a[data-chart][href="#apr25_0012"]')
  await opener.click()
  await expect(guide.drawer).toBeFocused()
  await page.keyboard.press('Escape')
  await expect(opener).toBeFocused()
  await expect(opener).toBeInViewport()
})

test('Escape closes the native date picker before the desktop drawer', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'tomoyo', 'tomoyo_0950')
  await expect(guide.drawer).toBeFocused()
  const picker = page.locator('.zoom select')
  await picker.click()
  await expect(page.locator('.zoom select:open')).toBeVisible()
  await page.keyboard.press('Escape')
  await expect(page.locator('.zoom select:not(:open)')).toBeVisible()
  await expect(picker).toBeFocused()
  await expect(guide.drawer).toBeVisible()
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
})

test('Escape preserves a pan into the overlay range until the chart scrolls back', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'public/apr-14')
  await page.evaluate(() => document.fonts.ready)
  const viewport = page.locator('.viewport')
  const range = () => viewport.evaluate((el) => el.scrollWidth - el.clientWidth)
  const left = () => viewport.evaluate((el) => el.scrollLeft)
  const card = guide.chartCard('apr14_0020')
  expect(await range()).toBe(0)
  const original = await card.boundingBox()
  await guide.openNode('apr14_0020')
  await viewport.evaluate((el) => el.scrollTo(240, 0))
  await expect.poll(left).toBe(240)
  await expect(card).toBeInViewport({ ratio: 1 })
  const panned = await card.boundingBox()
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  expect(await left()).toBe(240)
  expect(await card.boundingBox()).toEqual(panned)
  await viewport.evaluate((el) => el.scrollTo(0, 0))
  await expect.poll(range).toBe(0)
  expect(await card.boundingBox()).toEqual(original)
})

test('Escape preserves manual scrolling with the drawer open', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'misae')
  await guide.openNode('misae_0020')
  const viewport = page.locator('.viewport')
  const top = () => viewport.evaluate((el) => el.scrollTop)
  await viewport.hover()
  await page.mouse.wheel(0, 500)
  await expect.poll(top).toBe(500)
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  expect(await top()).toBe(500)
})

test.describe('tablet overlay drawer', () => {
  test.use({ viewport: { width: 820, height: 1180 } })

  test('switching cards preserves scale and Escape restores the original pointer target', async ({ page, guide }) => {
    await guide.gotoChapter('en', 'public/apr-24')
    await page.evaluate(() => document.fonts.ready)
    const neighbor = guide.chartCard('apr24_0020').locator('.node-main')
    const before = (await neighbor.boundingBox())!
    const zoom = page.locator('.zoom-reset')
    const initial = await zoom.innerText()
    const left = () => page.locator('.viewport').evaluate((el) => el.scrollLeft)
    const originalLeft = await left()
    for (const id of ['apr24_0030', 'apr24_0040']) {
      await guide.openNode(id)
      await expect(guide.chartCard(id)).toHaveClass(/focused/)
      await expect(zoom).toHaveText(initial)
      expect(await neighbor.boundingBox()).toEqual(before)
    }
    expect(await left()).toBe(originalLeft)
    await page.keyboard.press('Escape')
    await expect(guide.drawer).not.toBeAttached()
    expect(await neighbor.boundingBox()).toEqual(before)
    await page.mouse.click(before.x + before.width / 2, before.y + before.height / 2)
    await expect(guide.chartCard('apr24_0020')).toHaveClass(/focused/)
  })

  test('closing a deep link keeps the same card grid', async ({ page, guide }) => {
    const id = 'misae_0060'
    await guide.gotoChapter('en', 'misae', id)
    await expect(guide.drawer).toBeFocused()
    await page.evaluate(() => document.fonts.ready)
    const card = guide.chartCard(id)
    await expect(card).toBeInViewport({ ratio: 1 })
    const grid = () =>
      card.evaluate((el: HTMLElement) => [el.offsetLeft, el.offsetTop, el.offsetWidth, el.offsetHeight])
    const before = await grid()
    await page.keyboard.press('Escape')
    await expect(guide.drawer).not.toBeAttached()
    expect(await grid()).toEqual(before)
    await expect(card).toBeInViewport({ ratio: 1 })
  })
})

test('Back discards the reading opener before the same card is selected again', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'public/apr-25')
  await guide.openChapterReading()
  await guide.reading.locator('a[data-chart][href="#apr25_0012"]').click()
  await expect(guide.drawer).toBeFocused()
  await page.goBack()
  await expect(guide.drawer).not.toBeAttached()
  await guide.openNode('apr25_0012')
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  await expect(guide.chartCard('apr25_0012').locator('.node-main')).toBeFocused()
  await expect(guide.reading).toHaveJSProperty('open', false)
})

test('Escape retains the Locate position after a chart selection', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'nagisa')
  const id = 'nagisa_0690'
  const card = guide.chartCard(id)
  await card.evaluate((el) => el.scrollIntoView({ block: 'start' }))
  const top = () => page.locator('.viewport').evaluate((el) => el.scrollTop)
  const before = await top()
  await guide.openNode(id)
  await guide.drawer.getByRole('button', { name: 'Scroll into view' }).click()
  await assertCentered(page, id, true)
  const located = await top()
  expect(located).not.toBe(before)
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  expect(await top()).toBe(located)
})

test('answer drawers identify the histories for each applicable menu', async ({ guide }) => {
  for (const [lang, date, answer, count] of [
    ['en', '18', 'apr18_0310', 2],
    ['ja', '22', 'apr22_0540', 2],
    ['zh', '18', 'apr18_0320', 3],
  ] as const) {
    await guide.gotoChapter(lang, 'public/apr-' + date, answer)
    const headings = guide.drawer.locator('.menu-alternative:has(+ ol [aria-current])')
    await expect(headings).toHaveCount(count)
    expect(new Set(await headings.allTextContents()).size).toBe(count)
  }
})

test('gamebook retry prompts identify the menu return', async ({ guide }) => {
  const pill = guide.drawer.locator('header [data-card-kind="event"]')
  await guide.gotoChapter('en', 'public/apr-20', 'apr20_0810')
  await expect(pill).toHaveText('Story Event')
  const eventHeight = (await pill.boundingBox())!.height
  await guide.gotoChapter('en', 'public/apr-20', 'apr20_0410')
  await expect(pill).toHaveText('Return to menu')
  expect(await pill.locator('svg.lucide-rotate-ccw').boundingBox()).toMatchObject({ width: 13, height: 13 })
  expect((await pill.boundingBox())!.height).toBe(eventHeight)
})

test('scroll updates only minimap viewport and hover re-renders only edges', async ({ page, guide }) => {
  type Fiber = {
    stateNode?: unknown
    child?: Fiber | null
    sibling?: Fiber | null
  }
  type FiberRoot = { current?: Fiber | null }
  type RenderCounts = {
    cards: number
    edges: number
    zoom: number
    minimap: number
    minimapStaticPaths: number
    minimapStaticRects: number
    minimapView: number
  }
  type BenchWindow = Window & {
    __REACT_DEVTOOLS_GLOBAL_HOOK__?: {
      supportsFiber: boolean
      inject: () => number
      onCommitFiberRoot: (_id: number, root: FiberRoot) => void
      onCommitFiberUnmount: () => void
      onPostCommitFiberRoot: () => void
    }
    __lastFiberRoot?: FiberRoot
    __chartRenderTracker?: {
      counts: RenderCounts
      reset: () => void
      onCommit: (root: FiberRoot) => void
    }
  }

  await page.addInitScript(() => {
    const win = window as BenchWindow
    win.__REACT_DEVTOOLS_GLOBAL_HOOK__ = {
      supportsFiber: true,
      inject: () => 1,
      onCommitFiberRoot: (_id, root) => {
        win.__lastFiberRoot = root
        win.__chartRenderTracker?.onCommit(root)
      },
      onCommitFiberUnmount: () => {},
      onPostCommitFiberRoot: () => {},
    }
  })

  await guide.gotoChapter('en', 'nagisa')
  await expect(page.locator('.minimap .minimap-view')).toBeVisible()
  await page.evaluate(() => document.fonts.ready)
  await page.evaluate(() => new Promise((resolve) => requestAnimationFrame(() => requestAnimationFrame(resolve))))

  await page.evaluate(() => {
    const win = window as BenchWindow
    const edgesSvg = document.querySelector('.canvas > svg')
    const zoom = document.querySelector('.zoom')
    const minimap = document.querySelector('.minimap')
    const minimapView = document.querySelector('.minimap .minimap-view')
    const nodes = new Set(document.querySelectorAll('.canvas .node'))
    const miniPaths = new Set(document.querySelectorAll('.minimap svg path'))
    const miniRects = new Set(document.querySelectorAll('.minimap svg rect:not(.minimap-view)'))
    const prevByNode = new WeakMap<Element, Fiber>()

    function snapshot(rootFiber: Fiber | null | undefined) {
      const stack: Fiber[] = rootFiber ? [rootFiber] : []
      while (stack.length) {
        const fiber = stack.pop()!
        if (fiber.stateNode instanceof Element) prevByNode.set(fiber.stateNode, fiber)
        if (fiber.sibling) stack.push(fiber.sibling)
        if (fiber.child) stack.push(fiber.child)
      }
    }

    const counts: RenderCounts = {
      cards: 0,
      edges: 0,
      zoom: 0,
      minimap: 0,
      minimapStaticPaths: 0,
      minimapStaticRects: 0,
      minimapView: 0,
    }

    function reset() {
      counts.cards = 0
      counts.edges = 0
      counts.zoom = 0
      counts.minimap = 0
      counts.minimapStaticPaths = 0
      counts.minimapStaticRects = 0
      counts.minimapView = 0
      snapshot(win.__lastFiberRoot?.current)
    }

    function onCommit(root: FiberRoot) {
      const stack: Fiber[] = root.current ? [root.current] : []
      while (stack.length) {
        const fiber = stack.pop()!
        const el = fiber.stateNode
        if (el instanceof Element && prevByNode.get(el) !== fiber) {
          prevByNode.set(el, fiber)
          if (el === edgesSvg) counts.edges++
          else if (el === zoom) counts.zoom++
          else if (el === minimap) counts.minimap++
          else if (el === minimapView) counts.minimapView++
          else if (nodes.has(el)) counts.cards++
          else if (miniPaths.has(el)) counts.minimapStaticPaths++
          else if (miniRects.has(el)) counts.minimapStaticRects++
        }
        if (fiber.sibling) stack.push(fiber.sibling)
        if (fiber.child) stack.push(fiber.child)
      }
    }

    win.__chartRenderTracker = { counts, reset, onCommit }
    snapshot(win.__lastFiberRoot?.current)
  })

  const scroll = await page.evaluate(async () => {
    const win = window as BenchWindow
    const viewport = document.querySelector<HTMLElement>('.viewport')!
    const minimapView = document.querySelector('.minimap .minimap-view')!
    const yBefore = Number(minimapView.getAttribute('y'))
    win.__chartRenderTracker!.reset()
    for (let step = 1; step <= 4; step++) {
      viewport.scrollTop = step * 200
      await new Promise((resolve) => requestAnimationFrame(() => requestAnimationFrame(resolve)))
    }
    return {
      yBefore,
      yAfter: Number(minimapView.getAttribute('y')),
      counts: { ...win.__chartRenderTracker!.counts },
    }
  })

  expect(scroll.yAfter).toBeGreaterThan(scroll.yBefore)
  expect(scroll.counts.minimapView).toBeGreaterThan(0)
  expect(scroll.counts.cards).toBe(0)
  expect(scroll.counts.edges).toBe(0)
  expect(scroll.counts.zoom).toBe(0)
  expect(scroll.counts.minimapStaticPaths).toBe(0)
  expect(scroll.counts.minimapStaticRects).toBe(0)

  const hover = await page.evaluate(async () => {
    const win = window as BenchWindow
    const card = document.querySelector<HTMLElement>('.canvas .node')!
    win.__chartRenderTracker!.reset()
    card.dispatchEvent(new MouseEvent('mouseover', { bubbles: true }))
    await new Promise((resolve) => requestAnimationFrame(resolve))
    const highlightedOnEnter = document.querySelectorAll('.edge-path.is-highlighted').length
    card.dispatchEvent(new MouseEvent('mouseout', { bubbles: true }))
    await new Promise((resolve) => requestAnimationFrame(resolve))
    const highlightedOnLeave = document.querySelectorAll('.edge-path.is-highlighted').length
    return {
      highlightedOnEnter,
      highlightedOnLeave,
      counts: { ...win.__chartRenderTracker!.counts },
    }
  })

  expect(hover.highlightedOnEnter).toBeGreaterThan(0)
  expect(hover.highlightedOnLeave).toBe(0)
  expect(hover.counts.edges).toBeGreaterThan(0)
  expect(hover.counts.cards).toBe(0)
  expect(hover.counts.zoom).toBe(0)
  expect(hover.counts.minimap).toBe(0)
  expect(hover.counts.minimapStaticPaths).toBe(0)
  expect(hover.counts.minimapStaticRects).toBe(0)
  expect(hover.counts.minimapView).toBe(0)
})
