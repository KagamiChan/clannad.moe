import { test, expect } from './fixtures.ts'
import { checkTimeline, checkViewportGeometry } from './editorial-layout-helpers.ts'
import { waitForHydration } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('home redirects to locale root with above-the-fold CTA and footer decoration', async ({ page }) => {
  await page.goto('/')
  expect(new URL(page.url()).pathname).toBe('/en/')
  await expect(page.getByRole('heading', { name: 'CLANNAD', exact: true })).toBeVisible()
  await expect(page.locator('.home-continue-link'), 'No continue link before visiting a node').toHaveCount(0)
  const cta = page.locator('.home-actions a[href="/en/guide/intro"]')
  await expect(cta).toBeVisible()
  await expect(page.locator('.site-shell footer a').first()).toHaveCSS('text-decoration-line', 'underline')
  await expect(page.locator('.site-shell footer time')).toHaveCSS('text-decoration-line', 'none')
  const ctaFit = await cta.evaluate((el) => ({
    bottom: el.getBoundingClientRect().bottom,
    scrollHeight: document.documentElement.scrollHeight,
    innerHeight,
  }))
  expect(ctaFit.bottom).toBeLessThanOrEqual(ctaFit.innerHeight)
  expect(ctaFit.scrollHeight).toBeLessThanOrEqual(ctaFit.innerHeight)
})

test('timeline radio filters support keyboard navigation and keep dots centered', async ({ page }) => {
  await page.goto('/en/timeline')
  await waitForHydration(page)
  await checkTimeline(page)
  const serial = page.locator('.release-timeline li:has(time[datetime="2004-09"])')
  await expect(serial).toHaveCount(1)
  const filters = page.locator('.release-timeline button')
  await expect(filters).toHaveCount(5)
  const games = page.getByRole('radio', { name: 'Games', exact: true })
  await page.getByRole('radio', { name: 'All', exact: true }).press('ArrowRight')
  await expect(games).toBeFocused()
  await expect(games).toHaveAttribute('aria-checked', 'true')
  await expect(serial).toHaveCount(0)
  const mobileReleases = page.locator('.release-timeline li:has([data-category="mobile"])')
  await expect(mobileReleases.first()).toBeVisible()
  const music = page.getByRole('radio', { name: 'Drama & Music', exact: true })
  await music.press('Enter')
  await expect(mobileReleases).toHaveCount(0)
  await expect(page.locator('.release-timeline ol')).toHaveCount(1)
  await expect(music).toHaveAttribute('aria-checked', 'true')
  await filters.first().click()
  await checkTimeline(page)
})

test('timeline category follows language and history', async ({ page, guide }) => {
  await page.goto('/en/timeline?category=unknown#releases')
  await waitForHydration(page)
  const filters = page.locator('.release-timeline [role=radio]')
  const anime = page.locator('.timeline-dot[data-category=anime]')
  await expect(filters.first()).toHaveAttribute('aria-checked', 'true')
  await expect(anime.first()).toBeAttached()
  await filters.nth(1).click()
  await expect(page).toHaveURL('/en/timeline?category=games#releases')
  await guide.switchLanguage('ja')
  await expect(page).toHaveURL('/ja/timeline?category=games#releases')
  await expect(filters.nth(1)).toHaveAttribute('aria-checked', 'true')
  await expect(anime).toHaveCount(0)
  await expect(page.locator('.timeline-dot[data-category=pc]').first()).toBeAttached()
  await filters.first().click()
  await expect(page).toHaveURL('/ja/timeline#releases')
  await page.goBack()
  await expect(filters.nth(1)).toHaveAttribute('aria-checked', 'true')
  await page.goForward()
  await expect(anime.first()).toBeAttached()
})

test('desktop guide status bar sits below panels and preserves drawer text selection', async ({ page, guide }) => {
  await guide.gotoChapter('ja', 'public/apr-20', 'apr20_0360')
  await expect(guide.drawer).toBeVisible()
  const statusBar = page.locator('.app > footer')
  await expect(page.locator('footer:visible')).toHaveCount(1)
  await expect(statusBar.locator('a').first()).toHaveCSS('text-decoration-line', 'underline')
  await expect(statusBar.locator('time')).toHaveCSS('text-decoration-line', 'none')
  const barLayout = await statusBar.evaluate((el) => {
    const rect = el.getBoundingClientRect()
    return {
      bottom: rect.bottom,
      innerHeight,
      height: rect.height,
      overlapping: ['.nav', '.book', '.chart-shell', '.zoom', '.minimap', '.drawer'].filter(
        (selector) => document.querySelector(selector)!.getBoundingClientRect().bottom > rect.top,
      ),
    }
  })
  expect(barLayout.bottom, 'status bar flush with viewport bottom').toBe(barLayout.innerHeight)
  expect(barLayout.height).toBeGreaterThanOrEqual(28)
  expect(barLayout.height).toBeLessThanOrEqual(32)
  expect(barLayout.overlapping, 'status bar sits below chart, controls and docked panels').toEqual([])
  await expect(page.locator('.chart-shell .node').first()).toHaveCSS('user-select', 'none')
  await expect(page.locator('.drawer-title')).not.toHaveCSS('user-select', 'none')
})

test('keyboard quick reference links to the scrollable preface', async ({ page, guide, companion }) => {
  await guide.gotoChapter('zh', 'public/apr-19')
  const statusBar = page.locator('.app > footer')
  // The quick reference supports keyboard navigation and links to the full legend.
  await page.locator('.guide-help-btn').click()
  const dialog = page.locator('.guide-dialog')
  await expect(dialog).toBeVisible()
  await expect(dialog.locator('ol li').first()).not.toHaveCSS('user-select', 'none')
  const tabs = dialog.getByRole('tab')
  const dialogHeight = await dialog.evaluate((el) => el.clientHeight)
  await tabs.first().press('ArrowRight')
  await expect(tabs.nth(1).and(dialog.locator('[aria-selected=true]:focus'))).toBeVisible()
  for (const kind of ['option', 'event', 'orb'])
    await expect(dialog.locator('.node[data-card-kind=' + kind + ']')).toBeVisible()
  expect(await dialog.evaluate((el) => el.clientHeight)).toBe(dialogHeight)
  await page.keyboard.press('End')
  await expect(dialog.getByRole('tabpanel').locator('button')).toHaveCount(0)
  await expect(dialog.locator('.event-legend li')).toHaveCount(8)
  expect(await dialog.evaluate((el) => el.clientHeight)).toBe(dialogHeight)
  await page.keyboard.press('Home')
  await expect(tabs.first().and(dialog.locator('[aria-selected=true]:focus'))).toBeVisible()
  const guideShell = await page.locator('.app').elementHandle()
  await dialog.getByRole('link').click()
  await expect(dialog).toBeHidden()
  await expect(page).toHaveURL('/zh/guide/intro')
  const intro = page.locator('.chapter-header + article.guide-intro')
  await expect(intro).toBeVisible()
  await expect(intro.locator('p').first()).not.toHaveCSS('user-select', 'none')
  await expect(page.locator('footer:visible')).toHaveCount(1)
  await expect(statusBar).toBeVisible()
  expect(await guideShell.evaluate((el) => el.isConnected)).toBe(true)
  const introScroll = await intro.evaluate((article) => {
    const header = article.previousElementSibling!
    const topBefore = header.getBoundingClientRect().top
    article.scrollTop = article.scrollHeight
    const headerAfter = header.getBoundingClientRect()
    return {
      scrollTop: article.scrollTop,
      topBefore,
      topAfter: headerAfter.top,
      headerBottom: headerAfter.bottom,
      articleTop: article.getBoundingClientRect().top,
    }
  })
  expect(introScroll.scrollTop, 'The introduction scrolls below the pinned chapter header').toBeGreaterThan(0)
  expect(introScroll.topAfter, 'chapter header stays pinned on scroll').toBe(introScroll.topBefore)
  expect(introScroll.headerBottom, 'chapter header stays above introduction article').toBeLessThanOrEqual(
    introScroll.articleTop,
  )
  await expect(page.locator('.nav a[aria-current=page]')).toHaveAttribute('href', '/zh/guide/intro')
  await guide.switchLanguage('en')
  await expect(page).toHaveURL('/en/guide/intro')
  await expect(page.locator('.guide-intro .node-met-mark').first()).toHaveAttribute('role', 'img')
  await expect(page.locator('.guide-intro span[aria-label]:not([role])')).toHaveCount(0)
  await companion.open()
  await expect(companion.panel).toBeVisible()
  const introHeader = await page.locator('.chapter-header').elementHandle()
  await page.locator('.guide-intro a[href="/en/guide/public/apr-14"]').click()
  await expect(page).toHaveURL('/en/guide/public/apr-14')
  await expect(page.locator('.chapter-header .chapter-reading')).toBeVisible()
  expect(await introHeader.evaluate((el) => el.isConnected)).toBe(true)
  await expect(companion.panel).toBeVisible()
  await expect(page.locator('[data-node-sheet]')).not.toBeAttached()
})

for (const lang of ['zh', 'en']) {
  test(`intro keyboard scroll keeps window pinned in ${lang}`, async ({ page, guide }) => {
    await guide.gotoChapter(lang, 'intro')
    for (const height of [800, 577]) {
      await page.setViewportSize({ width: 1280, height })
      await expect(page.locator('.site-header select:enabled')).toBeVisible()
      await page.evaluate(() => document.fonts.ready)
      const intro = page.locator('.guide-intro')
      expect(await page.evaluate(() => document.documentElement.scrollHeight)).toBeLessThanOrEqual(height)
      for (const key of ['End', 'Home', 'PageDown', 'PageUp']) {
        await page.keyboard.press(key)
        expect(await page.evaluate(() => window.scrollY)).toBe(0)
        expect(await intro.evaluate((el) => el.scrollTop > 0), lang + ' intro at ' + height + ' after ' + key).toBe(
          key === 'End' || key === 'PageDown',
        )
      }
    }
  })
}

for (const [lang, label, width, height] of [
  ['en', 'desktop 1024px', 1024, 768],
  ['en', 'compact 320px', 320, 640],
  ['zh', 'desktop 1024px', 1024, 768],
  ['zh', 'mobile 390px', 390, 844],
] as const) {
  test(`editorial banner and masthead geometry hold at ${label} in ${lang}`, async ({ page }) => {
    await checkViewportGeometry(page, lang, width, height)
  })
}
