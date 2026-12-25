import { test, expect } from './fixtures.ts'
import { assertCentered } from './chart-helpers.ts'
import { waitForHydration } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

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
    const reset = page.getByRole('button', { name: /^\d+% · Reset zoom to 100%$/ })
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
    await expect(reset).toHaveAttribute('aria-label', fitted + '% · Reset zoom to 100%')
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

test.describe(() => {
  test.use({ viewport: { width: 320, height: 640 } })

  test('mobile legend rows fit and return focus on Escape', async ({ page, guide }) => {
    const dialog = page.locator('.guide-dialog')
    const tabs = dialog.getByRole('tab')
    await guide.gotoChapter('en', 'public/apr-18')
    await page.locator('.guide-help-btn').click()
    await expect(dialog).toBeVisible()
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

  test('mobile navigation traps focus and temporarily hides My Guide', async ({ page, guide, companion }) => {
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
    await expect(companion.panel).toBeHidden()
    await page.keyboard.press('Escape')
    await expect(companion.panel).toBeVisible()
    await expect(page.locator('.site-header .menu:focus')).toBeVisible()
    await companion.trigger.click()
    await expect(companion.panel).toBeHidden()
    await page.goto('/en/guide/misae#tomoyo_0950')
    await expect(page).toHaveURL('/en/guide/tomoyo?node=tomoyo_0950')
    await expect(guide.drawer).toBeVisible()
    await page.setViewportSize({ width: 960, height: 768 })
    await guide.closeDrawer()
    await companion.trigger.press('Enter')
    await expect(companion.tab('plan')).toBeFocused()
    await expect(page.locator('.app')).toHaveAttribute('data-sidebar-collapsed', 'false')
    await page.locator('.sidebar-collapse-btn').click()
    await expect(page.locator('.app')).toHaveAttribute('data-sidebar-collapsed', 'true')
    await expect(companion.panel).toBeHidden()
    await companion.open()
    await guide.openChapterReading()
    await page.locator('.return-public-link').click()
    await expect(page.locator('.chapter-reading:not([open])')).toBeVisible()
  })
})

test.describe(() => {
  test.use({ viewport: { width: 320, height: 740 } })

  test('320px skip link, localized controls and repeated search centering', async ({ page, guide, search }) => {
    const enSearch = page.getByRole('combobox', { name: 'Search the guide' })
    await guide.gotoChapter('zh', 'public/apr-20')
    await expect(page.locator('.node').first()).toBeVisible()
    // SSR renders the desktop label before client viewport hydration switches to narrow mode.
    await expect(page.locator('.zoom button').last().filter({ hasText: '适宽' })).toBeVisible()
    const mobile = await page.evaluate(() => {
      const searchTrigger = document.querySelector<HTMLButtonElement>('button.search')
      const skip = document.querySelector<HTMLElement>('.skip-link')
      const zoomFit = [...document.querySelectorAll<HTMLElement>('.zoom button')].at(-1)
      if (!searchTrigger || !skip) throw new Error('mobile controls missing')
      return {
        searchWidth: searchTrigger.clientWidth,
        skip: skip.getBoundingClientRect().toJSON(),
        zoomFit: zoomFit?.textContent,
      }
    })
    expect(mobile.searchWidth > 200, 'Mobile search trigger must be usable').toBeTruthy()
    expect(mobile.skip.top < 0, 'Skip link stays out of the layout until focused').toBeTruthy()
    expect(mobile.zoomFit).toBe('适宽')
    await page.locator('.skip-link').focus()
    await expect(page.locator('.skip-link')).toBeInViewport({ ratio: 1 })
    await guide.switchLanguage('en')
    await expect(page.locator('.zoom button').last()).toHaveText('Fit width', { useInnerText: true })
    expect((await page.evaluate(() => document.documentElement.scrollWidth)) <= 320).toBeTruthy()
    await search.open()
    await enSearch.fill('massage her nose')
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
