import { test, expect } from './fixtures.ts'
import { assertCentered, checkMinimap } from './chart-helpers.ts'
import { waitForHydration } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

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

test('reading follows chapter fragments without the previous query', async ({ page, guide }) => {
  // A pending cross-chapter fragment must not pick up the previous chapter's query.
  await guide.gotoChapter('en', 'public/apr-20', 'apr20_0360')
  const chapterShell = await page.locator('.app').elementHandle()
  await guide.openChapterReading()
  await expect(page.locator('.chapter-reading #apr20_0360 h2')).not.toHaveCSS('user-select', 'none')
  await page.locator('.chapter-reading a[href="/en/guide/kotomi#kotomi_0010"]').click()
  await expect(page).toHaveURL('/en/guide/kotomi?node=kotomi_0010')
  await expect(guide.drawer).toBeVisible()
  expect(await chapterShell.evaluate((el) => el.isConnected)).toBe(true)
})

test('gunfight return focuses the original menu', async ({ guide }) => {
  await guide.gotoChapter('en', 'gunfight', 'gunfight_0200')
  await guide.chartCard('gunfight_0200').locator('.node-jump').click()
  await expect(guide.chartCard('gunfight_0180')).toHaveClass(/focused/)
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
  expect(beforeClose).toBeGreaterThan(300)
  await guide.closeDrawer()
  await expect(guide.drawer).not.toBeAttached()
  expect(Math.abs((await page.locator('.viewport').evaluate((el) => el.scrollTop)) - beforeClose)).toBeLessThan(3)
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
      const drawerLayout = await guide.drawer.evaluate((el) => {
        const sheet = el.getBoundingClientRect()
        const book = document.querySelector('.book')!.getBoundingClientRect()
        return {
          position: getComputedStyle(el).position,
          sheetRight: sheet.right,
          expectedRight: innerWidth >= 960 && innerWidth < 1280 ? book.left : book.right,
          sheetTop: sheet.top,
          bookTop: book.top,
          sheetBottom: sheet.bottom,
          bookBottom: book.bottom,
        }
      })
      expect(drawerLayout.position, 'Drawer is not fixed at ' + width + 'px').not.toBe('fixed')
      expect(drawerLayout.sheetRight, 'Drawer right edge at ' + width + 'px').toBe(drawerLayout.expectedRight)
      expect(drawerLayout.sheetTop, 'Drawer top edge at ' + width + 'px').toBe(drawerLayout.bookTop)
      expect(drawerLayout.sheetBottom, 'Drawer bottom edge at ' + width + 'px').toBe(drawerLayout.bookBottom)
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

test('scroll updates minimap viewport and hover highlights edges without remounting DOM nodes', async ({
  page,
  guide,
}) => {
  await guide.gotoChapter('en', 'nagisa')
  await expect(page.locator('.minimap .minimap-view')).toBeVisible()
  await page.evaluate(async () => {
    await document.fonts.ready
    await new Promise<void>((resolve) => requestAnimationFrame(() => requestAnimationFrame(() => resolve())))
  })

  const refs = await page.evaluateHandle(() => ({
    edgesSvg: document.querySelector('.canvas > svg')!,
    zoom: document.querySelector('.zoom')!,
    minimap: document.querySelector('.minimap')!,
    minimapView: document.querySelector('.minimap .minimap-view')!,
    nodes: [...document.querySelectorAll('.canvas .node')],
    miniPaths: [...document.querySelectorAll('.minimap svg path')],
    miniRects: [...document.querySelectorAll('.minimap svg rect:not(.minimap-view)')],
  }))

  const assertDomIdentity = async () =>
    expect(
      await page.evaluate((captured) => {
        const sameList = (selector: string, prev: Element[]) => {
          const next = [...document.querySelectorAll(selector)]
          return next.length === prev.length && next.every((el, i) => el === prev[i])
        }
        return (
          document.querySelector('.canvas > svg') === captured.edgesSvg &&
          document.querySelector('.zoom') === captured.zoom &&
          document.querySelector('.minimap') === captured.minimap &&
          document.querySelector('.minimap .minimap-view') === captured.minimapView &&
          sameList('.canvas .node', captured.nodes) &&
          sameList('.minimap svg path', captured.miniPaths) &&
          sameList('.minimap svg rect:not(.minimap-view)', captured.miniRects)
        )
      }, refs),
    ).toBe(true)

  const scroll = await page.evaluate(async () => {
    const viewport = document.querySelector<HTMLElement>('.viewport')!
    const minimapView = document.querySelector('.minimap .minimap-view')!
    const yBefore = Number(minimapView.getAttribute('y'))
    for (let step = 1; step <= 4; step++) {
      viewport.scrollTop = step * 200
      await new Promise<void>((resolve) => requestAnimationFrame(() => requestAnimationFrame(() => resolve())))
    }
    return { yBefore, yAfter: Number(minimapView.getAttribute('y')) }
  })
  expect(scroll.yAfter).toBeGreaterThan(scroll.yBefore)
  await assertDomIdentity()

  const card = page.locator('.canvas .node').first()
  const highlighted = page.locator('.edge-path.is-highlighted')
  await card.dispatchEvent('mouseover')
  await expect(highlighted).not.toHaveCount(0)
  await card.dispatchEvent('mouseout')
  await expect(highlighted).toHaveCount(0)
  await assertDomIdentity()
  await refs.dispose()
})

test.describe(() => {
  test.use({ viewport: { width: 390, height: 844 } })

  test('search opens a route and date navigation scrolls the chart', async ({ page, guide, search }) => {
    await guide.gotoChapter('zh', 'intro')
    await search.open()
    await search.query('智代线')
    await search.options.first().click()
    await expect(page).toHaveURL('/zh/guide/tomoyo')
    for (const size of [
      { width: 390, height: 844 },
      { width: 1360, height: 920 },
    ]) {
      await page.setViewportSize(size)
      await expect(page.locator('.zoom-fit')).toBeVisible()
      await page.getByLabel('跳转到日期', { exact: true }).selectOption({ label: '5月11日' })
      await page.waitForFunction(() => {
        const pane = document.querySelector('.viewport')!.getBoundingClientRect()
        const card = document.querySelector('[data-node=tomoyo_0480]')!.getBoundingClientRect()
        return card.top >= pane.top && card.bottom <= pane.bottom && card.left >= pane.left && card.right <= pane.right
      })
      await page.reload()
      await waitForHydration(page)
    }
    await guide.gotoChapter('zh', 'public/apr-24', 'apr24_0800')
    await expect(guide.drawer.locator('li[aria-current=true]')).toBeVisible()
    await guide.drawer.locator('[data-target=apr24_0780]').click()
    await expect(page).toHaveURL((url) => url.href.endsWith('/apr-24?node=apr24_0780'))
  })
})
