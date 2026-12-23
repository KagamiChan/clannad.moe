import { loadGuide } from '../scripts/planner/guide-loader.ts'
import type { Page, Request } from '@playwright/test'
import { test, expect } from './fixtures.ts'
import { waitForHydration } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('a localized page only requests its own guide catalog', async ({ page }) => {
  const catalogs: Request[] = []
  page.on('request', (request) => {
    if (/\/catalog-[^/]+\.js$/.test(new URL(request.url()).pathname)) catalogs.push(request)
  })
  await page.goto('/en/guide/public/apr-14')
  await waitForHydration(page)
  expect(catalogs.map((request) => request.url())).toHaveLength(1)
  const body = await (await catalogs[0].response())!.text()
  const guide = loadGuide()
  expect(body).toContain(guide.catalogs.en.achievements.ACH_PROLOGUE.title)
  expect(body).not.toContain(guide.buildNodeIndex('en')[guide.saveEnding].endingMeta!.safeTag)
})

test.describe(() => {
  test.use({ expectedConsoleError: /404/ })
  test('unprefixed 404 hydrates with the default catalog', async ({ page }) => {
    const response = await page.goto('/nonexistent-page')
    expect(response?.status()).toBe(404)
    const html = await response!.text()
    expect([...html.split('</head>')[0].matchAll(/<title>([^<]+)<\/title>/g)].map((m) => m[1])).toEqual([
      '找不到这个页面 · CLANNAD.MOE',
    ])
    await expect(page.locator('.site-header select:enabled')).toBeVisible()
    await expect(page.locator('main [role="alert"] h1')).toHaveText('找不到这个页面', { useInnerText: true })
    await expect(page).toHaveTitle('找不到这个页面 · CLANNAD.MOE')
    await expect(page.locator('.site-shell footer')).toHaveCount(1)
  })

  test('localized 404 routes render a single descriptive title', async ({ page }) => {
    for (const [path, expectedTitle] of [
      ['/en/nonexistent-page', 'Page not found · CLANNAD.MOE'],
      ['/ja/nonexistent-page', 'ページが見つかりません · CLANNAD.MOE'],
      ['/zh/nonexistent-page', '找不到这个页面 · CLANNAD.MOE'],
    ]) {
      const response = await page.goto(path)
      expect(response?.status()).toBe(404)
      const html = await response!.text()
      expect(
        [...html.split('</head>')[0].matchAll(/<title>([^<]+)<\/title>/g)].map((m) => m[1]),
        path,
      ).toEqual([expectedTitle])
      await expect(page).toHaveTitle(expectedTitle)
    }
  })
})

test('English editorial pages tag embedded CJK phrases with lang attributes', async ({ page }) => {
  await page.goto('/en/staff')
  const staffJa = page.locator('article span[lang="ja"]')
  expect(await staffJa.count()).toBeGreaterThanOrEqual(13)
  await expect(staffJa.filter({ hasText: 'メグメル' }).first()).toBeVisible()
  await expect(staffJa.filter({ hasText: 'だんご大家族' })).toHaveCount(1)
  await expect(staffJa.filter({ hasText: '光見守る坂道で' }).first()).toBeVisible()

  await page.goto('/en/timeline')
  const timelineJa = page.locator('article span[lang="ja"]')
  expect(await timelineJa.count()).toBeGreaterThanOrEqual(10)
  await expect(timelineJa.filter({ hasText: 'メグメル' }).first()).toBeVisible()
  await expect(timelineJa.filter({ hasText: '光見守る坂道で' }).first()).toBeVisible()
  await expect(timelineJa.filter({ hasText: '渚と早苗のおまえにレインボー' })).toHaveCount(1)
  await expect(timelineJa.filter({ hasText: '渚と早苗と秋生のおまえにハイパーレインボー' })).toHaveCount(1)
})

test('home redirect, timeline filters, locale cookie and canonical links', async ({ page, guide }) => {
  // The site shell renders MDX pages and switches locale without changing sections.
  await page.goto('/')
  expect(new URL(page.url()).pathname).toBe('/en/')
  await expect(page.getByRole('heading', { name: 'CLANNAD', exact: true })).toBeVisible()
  await expect(page.locator('.home-continue-link'), 'No continue link before visiting a node').toHaveCount(0)
  const cta = page.locator('.home-actions a[href="/en/guide/intro"]')
  await expect(cta).toBeVisible()
  await expect(page.locator('.site-shell footer a').first()).toHaveCSS('text-decoration-line', 'underline')
  await expect(page.locator('.site-shell footer time')).toHaveCSS('text-decoration-line', 'none')
  expect(await cta.evaluate((el) => el.getBoundingClientRect().bottom <= innerHeight)).toBeTruthy()
  expect(await page.evaluate(() => document.documentElement.scrollHeight <= innerHeight)).toBeTruthy()
  await page.locator('header').getByRole('link', { name: 'Timeline', exact: true }).click()
  await expect(page.getByRole('heading', { level: 1, name: 'Release timeline' })).toBeVisible()
  await waitForHydration(page)
  await checkTimeline(page)
  const serial = page.locator('.release-timeline li:has(time[datetime="2004-09"])')
  await expect(serial).toHaveCount(1)
  const filters = page.locator('.release-timeline button')
  await expect(filters).toHaveCount(5)
  const games = page.getByRole('radio', { name: 'Games', exact: true })
  await page.getByRole('radio', { name: 'All', exact: true }).press('ArrowRight')
  await expect(
    page.locator('.release-timeline [role=radio]:focus[aria-checked=true]').filter({ hasText: 'Games' }),
  ).toBeVisible()
  await expect(games).toHaveAttribute('aria-checked', 'true')
  await expect(serial).toHaveCount(0)
  const mobileReleases = page.locator('.release-timeline li:has([data-category="mobile"])')
  await expect(mobileReleases.first()).toBeVisible()
  await page.getByRole('radio', { name: 'Drama & Music', exact: true }).press('Enter')
  await expect(mobileReleases).toHaveCount(0)
  await expect(page.locator('.release-timeline ol')).toHaveCount(1)
  await expect(page.locator('.release-timeline [aria-checked="true"]')).toHaveText('Drama & Music', {
    useInnerText: true,
  })
  await filters.first().click()
  await checkTimeline(page)
  await guide.switchLanguage('ja')
  await expect(page.getByRole('heading', { level: 1, name: '発売年表' })).toBeVisible()
  expect(new URL(page.url()).pathname).toBe('/ja/timeline')
  await page.locator('header').getByRole('link', { name: '購入', exact: true }).click()
  await expect(page.getByRole('heading', { level: 1, name: 'CLANNAD の購入' })).toBeVisible()
  expect((await page.context().cookies()).find((cookie) => cookie.name === 'clannad:lang')?.value).toBe('ja')

  // Legacy chapter links honor the cookie, but a canonical chapter ignores it.
  const deepLink = '/guide/public/apr-20?node=apr20_0360'
  await page.goto(deepLink)
  await expect(page).toHaveURL('/ja' + deepLink)
  await expect(page.locator('html')).toHaveAttribute('lang', 'ja')
  await expect(guide.drawer).toBeVisible()
  const statusBar = page.locator('.app > footer')
  await expect(page.locator('footer:visible')).toHaveCount(1)
  await expect(statusBar.locator('a').first()).toHaveCSS('text-decoration-line', 'underline')
  await expect(statusBar.locator('time')).toHaveCSS('text-decoration-line', 'none')
  expect(
    await statusBar.evaluate((el) => {
      const rect = el.getBoundingClientRect()
      return (
        rect.bottom === innerHeight &&
        rect.height >= 28 &&
        rect.height <= 32 &&
        ['.nav', '.book', '.chart-shell', '.zoom', '.minimap', '.drawer'].every(
          (selector) => document.querySelector(selector)!.getBoundingClientRect().bottom <= rect.top,
        )
      )
    }),
    'The desktop status bar sits below the chart, controls and docked panels',
  ).toBeTruthy()
  await expect(page.locator('.chart-shell .node').first()).toHaveCSS('user-select', 'none')
  await expect(page.locator('.drawer-title')).not.toHaveCSS('user-select', 'none')
  await page.goto('/en' + deepLink)
  await expect(page.locator('html')).toHaveAttribute('lang', 'en')
  await expect(page.getByRole('heading', { name: 'April 20', exact: true })).toBeVisible()
  await page.getByRole('link', { name: 'CLANNAD.MOE home' }).click()
  await expect(page).toHaveURL('/en/')
  await expect(page.locator('.site-prose')).toBeVisible()
  await expect(page.locator('.app')).toHaveCount(0)
})

for (const [width, height] of [
  [1440, 900],
  [768, 1024],
  [390, 844],
]) {
  test(`timeline category follows language and history at ${width}px`, async ({ page, guide }) => {
    await page.setViewportSize({ width, height })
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
}

test('timeline filters render on the server and staff fragments survive a language change', async ({ page, guide }) => {
  const response = await page.goto('/en/timeline?category=games')
  const html = await response!.text()
  expect(html).toContain('data-category="pc"')
  expect(html).not.toContain('data-category="anime"')
  await waitForHydration(page)
  await expect(page.locator('.timeline-dot[data-category=anime]')).toHaveCount(0)
  await page.goto('/en/staff?source=guide#film')
  await guide.switchLanguage('ja')
  await expect(page).toHaveURL('/ja/staff?source=guide#film')
})

test('chapter list and browser back navigation', async ({ page, guide }) => {
  await guide.gotoChapter('zh', 'public/apr-14')
  await expect(page.locator('.node').first()).toBeVisible()
  await expect(page.locator('.nav button[aria-expanded]:not(.sidebar-collapse-btn)')).toHaveCount(0)
  await expect(page.locator('.nav > a'), 'Introduction and single-section routes').toHaveCount(12)
  await expect(page.locator('.nav a[href*="/guide/public/"]')).toHaveCount(13)
  await expect(page.locator('.nav a').first()).toHaveText('前言', { useInnerText: true })
  expect((await page.locator('.node').count()) > 0).toBeTruthy()
  expect((await page.locator('.chapter h1').innerText()).length > 0).toBeTruthy()

  // Browser history still returns to the previous chapter.
  await page.locator('.nav a').filter({ hasText: '4月21日' }).click()
  await expect(page.locator('.chapter h1').filter({ hasText: '4月21日' })).toBeVisible()
  await page.goBack()
  await expect(page.locator('.chapter h1').filter({ hasText: '4月14日' })).toBeVisible()
})

test.describe(() => {
  test.use({ serviceWorkers: 'block' })

  test.describe(() => {
    test.use({
      expectedConsoleError: /Failed to load resource: net::ERR_FAILED|Failed to fetch dynamically imported module/,
    })

    test('a failed chapter navigation replaces the previous document title', async ({ page }) => {
      await page.route(/\/assets\/apr-14-.*\.js$/, (route) => route.abort())
      await page.goto('/en/guide/intro')
      await waitForHydration(page)
      await page.locator('.nav a[href="/en/guide/public/apr-14"]').click()
      await expect(page.getByRole('main').getByRole('alert')).toContainText('Could not load the chapter')
      await expect(page).toHaveTitle('Could not load the chapter · CLANNAD.MOE')
    })
  })

  test.describe(() => {
    test.use({ viewport: { width: 1280, height: 820 } })

    test('cold chapter keeps the guide mounted while loading', async ({ page }) => {
      let release = () => {}
      const held = new Promise<void>((resolve) => {
        release = resolve
      })
      await page.route(/\/assets\/apr-14-.*\.js$/, async (route) => {
        await held
        await route.continue()
      })
      try {
        await page.goto('/en/guide/intro')
        await waitForHydration(page)
        const shell = await page.locator('.app').elementHandle()
        const target = page.locator('.nav a[href="/en/guide/public/apr-14"]')
        await target.click()
        const status = page.locator('.book [role=status][aria-busy=true]')
        await expect(status).toBeVisible()
        await expect(status).toHaveText(/^(Gathering Light Orbs|Making a wish|Dango lining up|Walking up the hill)…$/, {
          useInnerText: true,
        })
        expect(await shell.evaluate((el) => el.isConnected)).toBeTruthy()
        await expect(page.locator('.site-header')).toBeVisible()
        await expect(target).toBeVisible()
        await expect(target).toHaveAttribute('aria-current', 'page')
        const heading = page.locator('.chapter-header h1')
        await expect(heading).toBeVisible()
        await expect(heading).toHaveText('Prologue – April 14', { useInnerText: true })
        await expect(page.locator('.book [data-slot=skeleton]')).toHaveCount(0)
        release()
        await expect(page.locator('[data-node=apr14_0020] .node-main')).toBeVisible()
        await expect(status).not.toBeAttached()
        expect(await shell.evaluate((el) => el.isConnected)).toBeTruthy()
      } finally {
        release()
      }
    })
  })
})

test.describe(() => {
  test.use({ serviceWorkers: 'block' })

  test('SSR language selector stays disabled until hydration', async ({ page, guide }) => {
    let releaseScripts = () => {}
    const heldScripts = new Promise<void>((resolve) => {
      releaseScripts = resolve
    })
    await page.route('**/*', async (route) => {
      if (route.request().resourceType() !== 'script') {
        await route.continue()
        return
      }
      await heldScripts
      await route.continue()
    })
    await page.goto('/zh/guide/public/apr-20', { waitUntil: 'commit' })
    await expect(page.locator('.node').first()).toBeVisible()
    await expect(guide.language, 'Language waits for hydration').toBeDisabled()
    releaseScripts()
    await expect(guide.language, 'Language activates on hydration').toBeEnabled()
    await guide.language.selectOption('en')
    await expect(page.locator('.chapter h1').filter({ hasText: 'April 20' })).toBeVisible()
  })
})

test('keyboard quick reference links to the scrollable preface', async ({ page, guide, companion }) => {
  await guide.gotoChapter('zh', 'public/apr-19')
  const statusBar = page.locator('.app > footer')
  // The quick reference supports keyboard navigation and links to the full legend.
  await page.locator('.guide-help-btn').click()
  await expect(page.locator('.guide-dialog')).toBeVisible()
  const dialog = page.locator('.guide-dialog')
  await expect(dialog.locator('ol li').first()).not.toHaveCSS('user-select', 'none')
  const tabs = dialog.getByRole('tab')
  const dialogHeight = await dialog.evaluate((el) => el.clientHeight)
  await tabs.first().press('ArrowRight')
  await expect(tabs.nth(1).and(dialog.locator('[aria-selected=true]:focus'))).toBeVisible()
  await expect(dialog.locator('.quit .lucide-award, .quit .lucide-flag')).toHaveCount(2)
  for (const name of ['选项', '剧情事件', '光玉'])
    await expect(dialog.locator('.node').getByText(name, { exact: true })).toBeVisible()
  expect(await dialog.evaluate((el) => el.clientHeight)).toBe(dialogHeight)
  await page.keyboard.press('End')
  await expect(dialog.getByText('关键选项')).toBeVisible()
  await expect(dialog.locator('span.node-source, span.node-jump, span.comment')).toHaveCount(3)
  await expect(dialog.getByRole('tabpanel').locator('button')).toHaveCount(0)
  await expect(dialog.locator('.event-legend li')).toHaveCount(8)
  const samples = dialog.getByRole('tabpanel').locator('dt > span')
  const styles = await samples.evaluateAll((badges) =>
    badges
      .filter((badge) => badge.textContent)
      .map((badge) => ({
        height: badge.getBoundingClientRect().height,
        // Chromium can report the default medium width even when no outline is painted.
        outlineStyle: getComputedStyle(badge).outlineStyle,
      })),
  )
  expect(new Set(styles.map(({ height }) => height)).size).toBe(1)
  expect(new Set(styles.map(({ outlineStyle }) => outlineStyle))).toEqual(new Set(['none']))
  expect(await dialog.evaluate((el) => el.clientHeight)).toBe(dialogHeight)
  await page.keyboard.press('Home')
  await expect(tabs.first().and(dialog.locator('[aria-selected=true]:focus'))).toBeVisible()
  const guideShell = await page.locator('.app').elementHandle()
  await dialog.getByRole('link').click()
  await expect(page.locator('.guide-dialog')).toBeHidden()
  await expect(page).toHaveURL('/zh/guide/intro')
  const intro = page.locator('.chapter-header + article.guide-intro')
  await expect(intro).toBeVisible()
  await expect(intro.locator('p').first()).not.toHaveCSS('user-select', 'none')
  await expect(page.locator('footer:visible')).toHaveCount(1)
  await expect(statusBar).toBeVisible()
  expect(await guideShell.evaluate((el) => el.isConnected)).toBeTruthy()
  expect(
    await intro.evaluate((article) => {
      const header = article.previousElementSibling!
      const top = header.getBoundingClientRect().top
      article.scrollTop = article.scrollHeight
      return (
        article.scrollTop > 0 &&
        header.getBoundingClientRect().top === top &&
        header.getBoundingClientRect().bottom <= article.getBoundingClientRect().top
      )
    }),
    'The introduction scrolls below the pinned chapter header',
  ).toBeTruthy()
  await expect(page.locator('.nav a[aria-current=page]')).toHaveText('前言', { useInnerText: true })
  await expect(page.locator('.event-legend svg')).toHaveCount(8)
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
  expect(await introHeader.evaluate((el) => el.isConnected)).toBeTruthy()

  await expect(guide.drawer).not.toBeAttached()
})

test('about credits and historical logos', async ({ page }) => {
  await page.goto('/zh/about')
  await expect(page.locator('.site-prose h1')).toBeVisible()
  await expect(
    page.locator(
      '.site-prose a[href*="kamikey.com"], .site-prose a[href*="keyfc.net"], .site-prose a[href*="haeleth.net"]',
    ),
    'Inactive 2008 domains must stay unlinked archived text',
  ).toHaveCount(0)
  const logos = page.locator('.site-prose img')
  await expect(logos, 'Exactly three credit logos').toHaveCount(3)
  expect(
    await logos.evaluateAll((images) =>
      images.map((image) => ({
        loaded: image instanceof HTMLImageElement && image.complete && image.naturalWidth > 0,
        alt: image.getAttribute('alt'),
        file: image.getAttribute('src')?.match(/Misc_Logo_0[123]/)?.[0] ?? null,
      })),
    ),
    'All three credit logos loaded in original page0 order with expected alt text',
  ).toEqual([
    { loaded: true, alt: '神创工程组 / 神创主题馆', file: 'Misc_Logo_01' },
    { loaded: true, alt: 'Key Fans Club(KFC)', file: 'Misc_Logo_02' },
    { loaded: true, alt: 'Clannad中文化 / Key Fans Club(KFC)', file: 'Misc_Logo_03' },
  ])
})

test('locale fonts load from the same origin', async ({ page }) => {
  // Verify self-hosted IBM Plex fonts loaded per locale with zero Google Fonts requests.
  for (const [localePath, expectedFamily] of [
    ['/en/', 'IBM Plex Sans'],
    ['/zh/', 'IBM Plex Sans SC'],
    ['/ja/', 'IBM Plex Sans JP'],
  ] as const) {
    await page.goto(localePath, { waitUntil: 'load' })
    await page.evaluate(() => document.fonts.ready)
    const loadedFamilies = await page.evaluate(() =>
      [...document.fonts]
        .filter((face) => face.status === 'loaded')
        .map((face) => face.family.replace(/^['"]|['"]$/g, '')),
    )
    expect(
      loadedFamilies.includes(expectedFamily),
      `${localePath} must load self-hosted ${expectedFamily} (loaded: ${[...new Set(loadedFamilies)].join(', ')})`,
    ).toBeTruthy()
  }
})

for (const [lang, guideLabel, events] of [
  ['zh', '攻略手册', '特殊事件（14）'],
  ['en', 'Guide', 'Special Events (14)'],
  ['ja', '攻略ガイド', '特殊イベント（14）'],
]) {
  test(`site and chapter navigation and event filters in ${lang}`, async ({ page, guide, companion }) => {
    test.slow()
    await guide.gotoChapter(lang, 'intro')
    for (const height of [800, 577]) {
      await page.setViewportSize({ width: 1280, height })
      await expect(page.locator('.site-header select:enabled')).toBeVisible()
      await page.evaluate(() => document.fonts.ready)
      const intro = page.locator('.guide-intro')
      expect(await page.evaluate(() => document.documentElement.scrollHeight <= innerHeight)).toBeTruthy()
      for (const key of ['End', 'Home', 'PageDown', 'PageUp']) {
        await page.keyboard.press(key)
        expect(await page.evaluate(() => window.scrollY)).toBe(0)
        expect(await intro.evaluate((el) => el.scrollTop > 0), lang + ' intro at ' + height + ' after ' + key).toBe(
          key === 'End' || key === 'PageDown',
        )
      }
    }
    const header = page.locator('.site-header')
    const geometry = () =>
      header.locator('.site-brand, nav a, select').evaluateAll((elements) =>
        elements.map((el) => {
          const { x, y, width, height } = el.getBoundingClientRect()
          return [el.textContent, el.getAttribute('href'), x, y, width, height]
        }),
      )
    for (const [width, height] of [
      [1024, 768],
      [390, 844],
      [320, 640],
    ]) {
      await page.setViewportSize({ width, height })
      await page.goto('/' + lang + '/')
      await page.evaluate(() => document.fonts.ready)
      if (width === 390) {
        const paragraphs = await page.locator('.site-prose-home > p:not([class])').evaluateAll((items) =>
          items.map((el) => {
            const { top, bottom } = el.getBoundingClientRect()
            return { top, bottom }
          }),
        )
        expect(paragraphs.length).toBe(2)
        expect(
          paragraphs[1].top - paragraphs[0].bottom >= 8,
          lang + ' mobile intro paragraphs have a visible gap',
        ).toBeTruthy()
        const top = await page.locator('.home-actions').evaluate((el) => el.getBoundingClientRect().top)
        expect(paragraphs.every((rect) => rect.bottom <= top)).toBeTruthy()
      }
      const home = await geometry()
      expect(home.length).toBe(7)
      expect(home[2][0]).toBe(guideLabel)
      expect(home[2][1]).toBe('/' + lang + '/guide/intro')
      if (width === 320) {
        await expect(page.locator('.home-actions a').first()).toBeInViewport({ ratio: 1 })
        expect(await header.evaluate((el) => el.clientHeight)).toBeLessThanOrEqual(100)
      }
      let bannerLayout: { height: number; titleTop: number } | undefined
      const editorial = width === 390 ? ['timeline'] : ['timeline', 'buy', 'about', 'staff']
      for (const path of [...editorial, 'guide/intro', 'guide/public/apr-20']) {
        await page.goto('/' + lang + '/' + path)
        await expect(header.locator('select:enabled')).toBeVisible()
        await page.evaluate(() => document.fonts.ready)
        if (width === 320 && path === 'timeline') await checkTimeline(page)
        if (width === 1024 && editorial.includes(path)) {
          const layout = await page.locator('.editorial-banner').evaluate((banner) => {
            return {
              height: banner.getBoundingClientRect().height,
              titleTop: banner.querySelector('h1')!.getBoundingClientRect().top,
            }
          })
          bannerLayout ??= layout
          expect(layout, lang + '/' + path + ' matches the desktop timeline banner').toEqual(bannerLayout)
        }
        if (path === 'buy') {
          if (width === 320) await expect(page.locator('.comparison-hint')).toBeVisible()
          else {
            for (const desktop of [1440, width]) {
              await page.setViewportSize({ width: desktop, height })
              expect(
                await page.locator('table').evaluate((table) => {
                  const wrapper = table.parentElement!
                  return wrapper.scrollWidth <= wrapper.clientWidth
                }),
              ).toBeTruthy()
            }
          }
        }
        if (path === 'staff') await checkStaffLayout(page, lang, width, height)
        if (path === 'guide/intro' && width < 960) {
          await expect(page.locator('.app > footer')).toBeHidden()
          const end = page.locator('.guide-intro > footer:last-child')
          await end.scrollIntoViewIfNeeded()
          await expect(end.locator('time')).toBeVisible()
          await expect(page.locator('footer:visible')).toHaveCount(1)
          await header.locator('.menu').click()
          await expect(page.locator('.nav.open footer')).toBeVisible()
          await expect(page.locator('footer:visible')).toHaveCount(1)
          await page.keyboard.press('Escape')
        }
        expect(await geometry(), lang + ' ' + width + ' ' + path).toEqual(home)
        await expect(header.locator('nav a')).toHaveCount(5)
        if (path.startsWith('guide/'))
          await expect(header.locator('nav a[aria-current=page]')).toHaveText(guideLabel, { useInnerText: true })
        await expect(header.locator('.search, .mast-btn')).toHaveCount(0)
        expect(
          await header.evaluate((el) => {
            const links = [...el.querySelectorAll('nav a')]
            return (
              document.documentElement.scrollWidth <= innerWidth &&
              links.every((link) => {
                const rect = link.getBoundingClientRect()
                return rect.width > 0 && rect.right <= innerWidth + 0.5 && !link.textContent?.includes('↗')
              })
            )
          }),
          lang + '/' + path + ' at ' + width,
        ).toBeTruthy()
      }
      if (width === 320) {
        await expect(page.locator('.node').first()).toBeVisible()
        expect(
          await page.evaluate(() => {
            const mast = document.querySelector('.mast')!
            const row = (selector: string) => document.querySelector(selector)!.getBoundingClientRect().top
            return (
              document.documentElement.scrollHeight === innerHeight &&
              mast.scrollWidth <= innerWidth &&
              Math.abs(row('.search') - row('.companion-btn')) < 3 &&
              row('.search') > row('.menu')
            )
          }),
          lang + ' fits two header rows and one viewport',
        ).toBeTruthy()
      }
      expect(
        await page.locator('.mast').evaluate((bar) => {
          const rect = bar.getBoundingClientRect()
          let right = 0
          return (
            rect.height === 44 &&
            rect.top === document.querySelector('.site-header')!.getBoundingClientRect().bottom &&
            rect.bottom <= document.querySelector('.chapter')!.getBoundingClientRect().top &&
            (innerWidth < 960 || rect.bottom === 92) &&
            ['button.search', '.save-hints-btn', '.guide-help-btn', '.companion-btn'].every((selector) => {
              const box = bar.querySelector(selector)!.getBoundingClientRect()
              const fits =
                box.width > 0 &&
                box.left >= right &&
                box.right <= innerWidth &&
                box.top >= rect.top &&
                box.bottom <= rect.bottom
              right = box.right
              return fits
            })
          )
        }),
        lang + ' toolbar at ' + width,
      ).toBeTruthy()
    }
    const reading = guide.reading
    await reading.locator('summary').click()
    await expect(reading.locator('section .chapter-reading-body > p a[href*="/guide-markdown/"]')).toBeVisible()
    await reading.locator('header button').click()
    await page.evaluate(() =>
      localStorage.setItem('clannad:progress', JSON.stringify(['sunohara_0130', 'fuuko_0850', '64HIT', 'nagisa_1330'])),
    )
    await page.reload()
    await companion.open()
    await page.getByRole('button', { name: events, exact: true }).click()
    await expect(page.locator('[data-pick-target]')).toHaveCount(14)
    const incomplete = page.locator('[data-plan-filter=incomplete]')
    await incomplete.click()
    await incomplete.click()
    await expect(incomplete).toHaveAttribute('aria-pressed', 'true')
    await expect(page.locator('[data-plan-filter][aria-pressed=true]')).toHaveCount(1)
    const remaining = await page
      .locator('[data-pick-target]')
      .evaluateAll((items) => items.map((item) => item.getAttribute('data-pick-target')))
    expect(remaining.length).toBe(11)
    for (const id of ['sunohara_0130', 'tomoyo_0520', 'nagisa_1330']) expect(!remaining.includes(id)).toBeTruthy()
    for (const id of ['sunohara_0170', 'fuuko_0850', 'nagisa_1360']) expect(remaining.includes(id)).toBeTruthy()
  })
}

async function checkStaffLayout(page: Page, lang: string, width: number, height: number) {
  if (width === 1024 && lang === 'en') {
    expect(
      await page
        .locator('article em')
        .first()
        .evaluate(async (title) => {
          await document.fonts.ready
          return (
            getComputedStyle(title).fontStyle === 'italic' &&
            [...document.fonts].some(
              (face) =>
                face.family.replace(/["']/g, '') === 'IBM Plex Sans' &&
                face.style === 'italic' &&
                face.status === 'loaded',
            )
          )
        }),
      'English titles use a loaded IBM Plex Sans italic face',
    ).toBeTruthy()
  }
  const widths = width === 320 ? [width] : [375, 640, 960, 1280, width]
  for (const staffWidth of widths) {
    if (width !== 320) await page.setViewportSize({ width: staffWidth, height })
    expect(
      await page.evaluate(async () => {
        await document.fonts.ready
        const links = [...document.querySelectorAll('.site-header nav a')]
        return (
          document.documentElement.scrollWidth <= innerWidth &&
          links.length === 5 &&
          links.every((link) => link.getBoundingClientRect().top === links[0].getBoundingClientRect().top) &&
          [...document.querySelectorAll('.site-header, .site-header nav, .editorial-table')].every(
            (element) => element.scrollWidth <= element.clientWidth,
          )
        )
      }),
      lang + ' staff page, navigation and tables fit at ' + staffWidth,
    ).toBeTruthy()
  }
  if (width === 320) return
  await page.locator('.staff-jumps a[href="#film"]').click()
  await expect(page.locator('#film')).toBeVisible()
  expect(new URL(page.url()).hash).toBe('#film')
}

async function checkTimeline(page: Page) {
  const offsets = await page.locator('.release-timeline li > span').evaluateAll((dots) =>
    dots.map((dot) => {
      const rail = dot.closest('ol')!
      const rect = dot.getBoundingClientRect()
      return rect.left + rect.width / 2 - rail.getBoundingClientRect().left - rail.clientLeft / 2
    }),
  )
  expect(offsets.length).toBeGreaterThan(0)
  expect(
    offsets.every((offset) => Math.abs(offset) <= 1),
    'Timeline dots centered on rail',
  ).toBeTruthy()
}

test('language changes update the canonical URL and social metadata', async ({ page, guide }) => {
  await guide.gotoChapter('zh', 'public/apr-14')
  for (const locale of ['en', 'ja']) {
    await guide.switchLanguage(locale)
    const path = '/' + locale + '/guide/public/apr-14'
    await expect(page).toHaveURL(path)
    const canonical = 'https://clannad.moe' + path
    await expect(page.locator('link[rel=canonical]')).toHaveAttribute('href', canonical)
    await expect(page.locator('meta[property="og:url"]')).toHaveAttribute('content', canonical)
    await expect(page.locator('meta[property="og:title"]')).toHaveAttribute('content', await page.title())
    await expect(page.locator('meta[name="twitter:image"]')).toHaveAttribute(
      'content',
      'https://clannad.moe/' + locale + '/og/guide/public/apr-14.png',
    )
  }
})
