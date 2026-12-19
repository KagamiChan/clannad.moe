import type { Page } from '@playwright/test'
import { test, expect } from './fixtures.ts'
import { waitForHydration } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test.describe(() => {
  test.use({ expectedConsoleError: /404/ })
  test('unprefixed 404 hydrates with the default catalog', async ({ page }) => {
    expect((await page.goto('/nonexistent-page'))?.status()).toBe(404)
    await expect(page.locator('.site-header select:enabled')).toBeVisible()
    await expect(page.locator('main [role="alert"] h1')).toHaveText('找不到这个页面', { useInnerText: true })
    await expect(page.locator('.site-shell footer')).toHaveCount(1)
  })
})

test('home redirect, timeline filters, locale cookie and canonical links', async ({ page, guide }) => {
  // The site shell renders MDX pages and switches locale without changing sections.
  await page.goto('/')
  expect(new URL(page.url()).pathname).toBe('/en/')
  await expect(page.getByRole('heading', { name: 'CLANNAD', exact: true })).toBeVisible()
  await expect(page.locator('.home-continue-link'), 'No continue link before visiting a node').toHaveCount(0)
  await expect(page.locator('.spoiler-callout, main section')).toHaveCount(0)
  await expect(page.locator('main')).not.toHaveText(/Visual Art's \/ Key · 2004/, { useInnerText: true })
  const footer = page.locator('.site-shell footer')
  const repo = 'https://github.com/KagamiChan/clannad.moe'
  await expect(footer.locator('a')).toHaveCount(3)
  await expect(footer.getByRole('link', { name: 'llms.txt' })).toHaveAttribute('href', '/llms.txt')
  await expect(footer.getByRole('link', { name: 'GitHub' })).toHaveAttribute('href', repo)
  const hash = await footer.locator('code').innerText()
  expect(hash).toMatch(/^[a-f0-9]{7}$/i)
  expect((await footer.locator('a:has(code)').getAttribute('href'))?.startsWith(repo + '/commit/' + hash)).toBeTruthy()
  await expect(footer.locator('time')).toHaveText(/^\d{4}-\d\d-\d\d \d\d:\d\d UTC$/, { useInnerText: true })
  const cta = page.locator('.home-actions a[href="/en/guide/intro"]')
  await expect(cta).toBeVisible()
  expect(await cta.evaluate(el => el.getBoundingClientRect().bottom <= innerHeight)).toBeTruthy()
  expect(await page.evaluate(() => document.documentElement.scrollHeight <= innerHeight)).toBeTruthy()
  await page.locator('header').getByRole('link', { name: 'Timeline', exact: true }).click()
  await expect(page.getByRole('heading', { level: 1, name: 'Release timeline' })).toBeVisible()
  await waitForHydration(page)
  await checkTimeline(page)
  const serial = page.locator('.release-timeline li:has(time[datetime="2004-09"])')
  await expect(serial).toHaveCount(1)
  await expect(serial.locator('a[href*="clannad_doramacd"]')).toHaveCount(0)
  const filters = page.locator('.release-timeline button')
  await expect(filters).toHaveCount(5)
  const games = page.getByRole('radio', { name: 'Games', exact: true })
  await page.getByRole('radio', { name: 'All', exact: true }).press('ArrowRight')
  await expect(page.locator('.release-timeline [role=radio]:focus[aria-checked=true]').filter({ hasText: 'Games' })).toBeVisible()
  await expect(games).toHaveAttribute('aria-checked', 'true')
  await expect(serial).toHaveCount(0)
  const mobileReleases = page.locator('.release-timeline li:has([data-category="mobile"])')
  expect(await mobileReleases.locator('time').evaluateAll(times => times.map(time => time.getAttribute('datetime')))).toEqual([
    '2007-11-26',
    '2008-01-16',
    '2012-09-18',
  ])
  await expect(mobileReleases.locator('a')).toHaveCount(1)
  await expect(mobileReleases.last()).toHaveText(/Android/, { useInnerText: true })
  await page.getByRole('radio', { name: 'Drama & Music', exact: true }).press('Enter')
  await expect(page.locator('.release-timeline time')).toHaveCount(4)
  await expect(page.locator('.release-timeline ol')).toHaveCount(1)
  await expect(page.locator('.release-timeline [aria-checked="true"]')).toHaveText('Drama & Music', { useInnerText: true })
  await filters.first().click()
  await checkTimeline(page)
  await guide.switchLanguage('ja')
  await expect(page.getByRole('heading', { level: 1, name: '発売年表' })).toBeVisible()
  expect(new URL(page.url()).pathname).toBe('/ja/timeline')
  await page.locator('header').getByRole('link', { name: '購入', exact: true }).click()
  await expect(page.getByRole('heading', { level: 1, name: 'CLANNAD の購入' })).toBeVisible()
  await expect(page.locator('.store-edition')).toHaveCount(4)
  await expect(page.locator('.edition-specs')).toHaveCount(4)
  const japaneseOrder = ['Nintendo Switch', 'PlayStation 4', 'Steam']
  expect(await page.locator('.store-edition h2').allInnerTexts()).toEqual([...japaneseOrder, 'Android'])
  expect(await page.locator('tbody td:first-child').allInnerTexts()).toEqual([...japaneseOrder, '日本語 PC 版', 'Android'])
  await expect(page.locator('.site-shell footer')).toHaveCount(1)
  await expect(page.locator('.chart-shell')).toHaveCount(0)
  expect((await page.context().cookies()).find(cookie => cookie.name === 'clannad:lang')?.value).toBe('ja')

  // Legacy chapter links honor the cookie, but a canonical chapter ignores it.
  const deepLink = '/guide/public/apr-20?node=apr20_0360'
  await page.goto(deepLink)
  await expect(page).toHaveURL('/ja' + deepLink)
  await expect(page.locator('html')).toHaveAttribute('lang', 'ja')
  await expect(guide.drawer).toBeVisible()
  const statusBar = page.locator('.app > footer')
  await expect(page.locator('footer:visible')).toHaveCount(1)
  expect(
    await statusBar.evaluate(el => {
      const rect = el.getBoundingClientRect()
      return (
        rect.bottom === innerHeight &&
        rect.height >= 28 &&
        rect.height <= 32 &&
        ['.nav', '.book', '.chart-shell', '.zoom', '.minimap', '.drawer'].every(
          selector => document.querySelector(selector)!.getBoundingClientRect().bottom <= rect.top,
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
    test.use({ viewport: { width: 1280, height: 820 } })

    test('cold chapter keeps the guide mounted while loading', async ({ page }) => {
      let release = () => {}
      const held = new Promise<void>(resolve => {
        release = resolve
      })
      await page.route(/\/assets\/apr-14-.*\.js$/, async route => {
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
        expect(await shell.evaluate(el => el.isConnected)).toBeTruthy()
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
        expect(await shell.evaluate(el => el.isConnected)).toBeTruthy()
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
    const heldScripts = new Promise<void>(resolve => {
      releaseScripts = resolve
    })
    await page.route('**/*', async route => {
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
  expect(await tabs.allInnerTexts()).toEqual(['卡片示例', '卡片类型', '角标与标记'])
  await expect(dialog.locator('details, .node.visited')).toHaveCount(0)
  await expect(dialog.locator('ol li')).toHaveCount(3)
  await expect(dialog.locator('.node.selection .node-event')).toHaveCount(1)
  await expect(dialog.locator('.node.option')).toHaveCount(2)
  await expect(dialog.locator('.node.selection .lucide-plus')).toHaveCount(0)
  await expect(dialog.locator('.node.option').last().locator('.lucide-plus')).toHaveCount(1)
  const dialogHeight = await dialog.evaluate(el => el.clientHeight)
  await tabs.first().press('ArrowRight')
  await expect(tabs.nth(1).and(dialog.locator('[aria-selected=true]:focus'))).toBeVisible()
  expect(await dialog.locator('.node').evaluateAll(nodes => nodes.map(n => n.getAttribute('data-card-kind')))).toEqual([
    'date',
    'selection',
    'option',
    'event',
    'orb',
    'condition',
    'condition_branch',
    'jump',
    'quit',
    'quit',
  ])
  await expect(dialog.locator('.quit .lucide-award, .quit .lucide-flag')).toHaveCount(2)
  for (const name of ['选项', '剧情事件', '光玉'])
    await expect(dialog.locator('.node').getByText(name, { exact: true })).toBeVisible()
  expect(await dialog.evaluate(el => el.clientHeight)).toBe(dialogHeight)
  await page.keyboard.press('End')
  await expect(dialog.getByText('关键选项')).toBeVisible()
  await expect(dialog.locator('span.node-source, span.node-jump, span.comment')).toHaveCount(3)
  await expect(dialog.getByRole('tabpanel').locator('button')).toHaveCount(0)
  await expect(dialog.locator('.event-legend li')).toHaveCount(8)
  await expect(dialog).not.toHaveText(/已走过/, { useInnerText: true })
  expect(await dialog.evaluate(el => el.clientHeight)).toBe(dialogHeight)
  const legend = dialog.getByRole('tabpanel')
  const keyBadge = legend.getByText('关键选项', { exact: true })
  await expect(keyBadge).toHaveCSS('background-color', 'rgb(29, 106, 73)')
  await expect(legend).toHaveText(/其他可行选项/, { useInnerText: true })
  const trapCue = legend.getByText('避免', { exact: true })
  await expect(trapCue).toHaveCSS('outline-style', 'dashed')
  await expect(trapCue).toHaveCSS('outline-color', 'rgb(175, 81, 99)')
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
  expect(await guideShell.evaluate(el => el.isConnected)).toBeTruthy()
  expect(
    await intro.evaluate(article => {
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
  expect(await introHeader.evaluate(el => el.isConnected)).toBeTruthy()

  await expect(guide.drawer).not.toBeAttached()
})

test('about credits and historical logos', async ({ page }) => {
  // About page: credits and authentic historical logos.
  await page.goto('/zh/about')
  await expect(page.locator('.site-prose h1')).toBeVisible()
  await expect(page.locator('.app')).toHaveCount(0)
  const creditsText = await page.locator('.site-prose').innerText()
  expect(creditsText).toMatch(/©/)
  expect(creditsText).toMatch(/Hæleth/)
  expect(!creditsText.includes('&copy;') && !creditsText.includes('&aelig;')).toBeTruthy()
  expect(creditsText).toMatch(/http:\/\/www\.kamikey\.com/i)
  await expect(
    page.locator('.site-prose a[href*="kamikey.com"], .site-prose a[href*="keyfc.net"], .site-prose a[href*="haeleth.net"]'),
    'Inactive 2008 domains must stay unlinked archived text',
  ).toHaveCount(0)
  expect((await page.locator('.site-prose a[href="https://github.com/KagamiChan/clannad.moe"]').count()) > 0).toBeTruthy()
  const logos = page.locator('.site-prose img')
  await expect(logos, 'Exactly three credit logos').toHaveCount(3)
  expect(
    await logos.evaluateAll(images =>
      images.map(image => ({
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
      [...document.fonts].filter(face => face.status === 'loaded').map(face => face.family.replace(/^['"]|['"]$/g, '')),
    )
    expect(
      loadedFamilies.includes(expectedFamily),
      `${localePath} must load self-hosted ${expectedFamily} (loaded: ${[...new Set(loadedFamilies)].join(', ')})`,
    ).toBeTruthy()
  }
})

test('store comparison fits desktop widths across locales', async ({ page }) => {
  for (const width of [1440, 1024]) {
    await page.setViewportSize({ width, height: 900 })
    for (const lang of ['zh', 'en', 'ja']) {
      await page.goto('/' + lang + '/buy')
      await page.evaluate(() => document.fonts.ready)
      const android = page.locator('.store-edition').filter({ hasText: 'Android' })
      await expect(android.locator('a')).toHaveAttribute('href', 'https://play.google.com/store/apps/details?id=jp.co.prot.clannad')
      await expect(page.locator('tbody tr').filter({ hasText: 'Android' })).toHaveCount(1)
      await expect(page.locator('table th')).toHaveCount(3)
      expect(
        await page.locator('table').evaluate(table => {
          const wrapper = table.parentElement!
          return wrapper.scrollWidth <= wrapper.clientWidth
        }),
        lang + ' Buy table fits at ' + width,
      ).toBeTruthy()
    }
  }
})

for (const [lang, guideLabel, events] of [
  ['zh', '攻略手册', '特殊事件（14）'],
  ['en', 'Guide', 'Special Events (14)'],
  ['ja', '攻略ガイド', '特殊イベント（14）'],
]) {
  test(`site and chapter navigation and event filters in ${lang}`, async ({ page, guide, companion }) => {
    for (const height of [800, 577]) {
      await page.setViewportSize({ width: 1280, height })
      await guide.gotoChapter(lang, 'intro')
      await expect(page.locator('.site-header select:enabled')).toBeVisible()
      await page.evaluate(() => document.fonts.ready)
      const intro = page.locator('.guide-intro')
      expect(await page.evaluate(() => document.documentElement.scrollHeight <= innerHeight)).toBeTruthy()
      for (const key of ['End', 'Home', 'PageDown', 'PageUp']) {
        await page.keyboard.press(key)
        expect(await page.evaluate(() => window.scrollY)).toBe(0)
        expect(await intro.evaluate(el => el.scrollTop > 0), lang + ' intro at ' + height + ' after ' + key).toBe(
          key === 'End' || key === 'PageDown',
        )
      }
    }
    let bannerLayout: { height: number; titleTop: number } | undefined
    for (const path of ['timeline', 'buy', 'about', 'staff']) {
      await page.goto('/' + lang + '/' + path)
      const layout = await page.locator('.editorial-banner').evaluate(async banner => {
        await document.fonts.ready
        return {
          height: banner.getBoundingClientRect().height,
          titleTop: banner.querySelector('h1')!.getBoundingClientRect().top,
        }
      })
      bannerLayout ??= layout
      expect(layout, lang + '/' + path + ' matches the desktop timeline banner').toEqual(bannerLayout)
    }
    await expect(page.locator('.site-header select:enabled')).toBeVisible()
    if (lang === 'en') {
      expect(
        await page
          .locator('article em')
          .first()
          .evaluate(async title => {
            await document.fonts.ready
            return (
              getComputedStyle(title).fontStyle === 'italic' &&
              [...document.fonts].some(
                face => face.family.replace(/["']/g, '') === 'IBM Plex Sans' && face.style === 'italic' && face.status === 'loaded',
              )
            )
          }),
        'English titles use a loaded IBM Plex Sans italic face',
      ).toBeTruthy()
    }
    await expect(page.locator('.staff-jumps a')).toHaveCount(6)
    await expect(page.locator('table').nth(1).locator('tbody tr')).toHaveCount(25)
    await expect(page.locator('article a').last()).toHaveAttribute('href', '/' + lang + '/about')
    for (const width of [320, 375, 640, 960, 1280]) {
      await page.setViewportSize({ width, height: 900 })
      expect(
        await page.evaluate(async () => {
          await document.fonts.ready
          const links = [...document.querySelectorAll('.site-header nav a')]
          return (
            document.documentElement.scrollWidth <= innerWidth &&
            links.length === 5 &&
            links.every(link => link.getBoundingClientRect().top === links[0].getBoundingClientRect().top) &&
            [...document.querySelectorAll('.site-header, .site-header nav, .editorial-table')].every(
              element => element.scrollWidth <= element.clientWidth,
            )
          )
        }),
        lang + ' staff page, navigation and tables fit at ' + width,
      ).toBeTruthy()
    }
    await page.locator('.staff-jumps a[href="#film"]').click()
    await expect(page.locator('#film')).toBeVisible()
    expect(new URL(page.url()).hash).toBe('#film')
    for (const [width, height] of [
      [1024, 768],
      [390, 844],
      [320, 640],
    ]) {
      await page.setViewportSize({ width, height })
      const header = page.locator('.site-header')
      const geometry = () =>
        header.locator('.site-brand, nav a, select').evaluateAll(elements =>
          elements.map(el => {
            const { x, y, width, height } = el.getBoundingClientRect()
            return [el.textContent, el.getAttribute('href'), x, y, width, height]
          }),
        )
      await page.goto('/' + lang + '/')
      await page.evaluate(() => document.fonts.ready)
      if (width === 390) {
        const paragraphs = await page.locator('.site-prose-home > p:not([class])').evaluateAll(items =>
          items.map(el => {
            const { top, bottom } = el.getBoundingClientRect()
            return { top, bottom }
          }),
        )
        expect(paragraphs.length).toBe(2)
        expect(paragraphs[1].top - paragraphs[0].bottom >= 8, lang + ' mobile intro paragraphs have a visible gap').toBeTruthy()
        const top = await page.locator('.home-actions').evaluate(el => el.getBoundingClientRect().top)
        expect(paragraphs.every(rect => rect.bottom <= top)).toBeTruthy()
      }
      const home = await geometry()
      expect(home.length).toBe(7)
      expect(home[1][0]).toBe(guideLabel)
      expect(home[1][1]).toBe('/' + lang + '/guide/intro')
      for (const path of ['timeline', 'guide/intro', 'guide/public/apr-20']) {
        await page.goto('/' + lang + '/' + path)
        await expect(header.locator('select:enabled')).toBeVisible()
        await page.evaluate(() => document.fonts.ready)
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
        expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBeTruthy()
      }
      expect(
        await page.locator('.mast').evaluate(bar => {
          const rect = bar.getBoundingClientRect()
          let right = 0
          return (
            rect.height === 44 &&
            rect.top === document.querySelector('.site-header')!.getBoundingClientRect().bottom &&
            rect.bottom <= document.querySelector('.chapter')!.getBoundingClientRect().top &&
            (innerWidth < 960 || rect.bottom === 92) &&
            ['button.search', '.spoiler-btn', '.save-hints-btn', '.guide-help-btn', '.companion-btn'].every(selector => {
              const box = bar.querySelector(selector)!.getBoundingClientRect()
              const fits =
                box.width > 0 && box.left >= right && box.right <= innerWidth && box.top >= rect.top && box.bottom <= rect.bottom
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
    await expect(reading).not.toHaveText(/KamiKey|KeyFC|2008/, { useInnerText: true })
    await expect(reading.locator('section > p a small')).toBeVisible()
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
      .evaluateAll(items => items.map(item => item.getAttribute('data-pick-target')))
    expect(remaining.length).toBe(11)
    for (const id of ['sunohara_0130', 'tomoyo_0520', 'nagisa_1330']) expect(!remaining.includes(id)).toBeTruthy()
    for (const id of ['sunohara_0170', 'fuuko_0850', 'nagisa_1360']) expect(remaining.includes(id)).toBeTruthy()
  })
}

test.describe(() => {
  test.use({ viewport: { width: 320, height: 640 } })

  test('site navigation stays within 320px across locales', async ({ page }) => {
    // Narrow mobile (320px): clean site navigation and zero horizontal overflow across locales.
    for (const narrowPath of [
      '/zh/',
      '/en/',
      '/ja/',
      '/zh/timeline',
      '/en/timeline',
      '/ja/timeline',
      '/zh/buy',
      '/en/buy',
      '/ja/buy',
      '/zh/about',
      '/en/about',
      '/ja/about',
      '/zh/guide/public/apr-20',
      '/en/guide/public/apr-20',
      '/ja/guide/public/apr-20',
    ]) {
      await page.goto(narrowPath, { waitUntil: 'load' })
      if (narrowPath.includes('/guide/')) {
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
          narrowPath + ' fits two header rows and one viewport',
        ).toBeTruthy()
      } else {
        await expect(page.locator('.site-header nav a').first()).toBeVisible()
        await page.evaluate(() => document.fonts.ready)
        if (narrowPath.endsWith('/timeline')) await checkTimeline(page)
        if (narrowPath.endsWith('/')) {
          expect(
            await page
              .locator('.home-actions a')
              .first()
              .evaluate(link => {
                const rect = link.getBoundingClientRect()
                return rect.height > 0 && rect.top >= 0 && rect.bottom <= innerHeight
              }),
            narrowPath + ' walkthrough action above the fold',
          ).toBeTruthy()
        }
        if (narrowPath.endsWith('/buy')) {
          await expect(page.locator('.comparison-hint')).toBeVisible()
          const heading = page.locator('th').nth(2)
          const label = (await heading.textContent()) ?? ''
          expect(label).toMatch(/^(Best for|适合|おすすめの遊び方)$/)
          await expect(heading).toHaveText(label.toUpperCase(), { useInnerText: true })
        }
        if (narrowPath === '/ja/about') await expect(page.locator('article')).not.toHaveText(/\*\*/, { useInnerText: true })
        expect(
          await page.locator('.site-header').evaluate(header => {
            const nav = header.querySelector('nav')!
            return header.clientHeight <= 100 && nav.scrollWidth <= nav.clientWidth
          }),
          narrowPath + ' header fits in two rows',
        ).toBeTruthy()
      }
      const narrowCheck = await page.evaluate(() => {
        const navLinks = [...document.querySelectorAll<HTMLAnchorElement>('.site-header nav a')]
        return {
          scrollWidth: document.documentElement.scrollWidth,
          navCount: navLinks.length,
          overflowingNav: navLinks
            .map(link => {
              const rect = link.getBoundingClientRect()
              return { text: link.textContent?.trim() ?? '', right: rect.right, width: rect.width }
            })
            .filter(item => item.width <= 0 || item.right > 320.5),
          externalArrowsInNav: navLinks.filter(link => /↗/.test(link.textContent ?? '')).length,
        }
      })
      expect(
        narrowCheck.scrollWidth <= 320,
        `${narrowPath} must not overflow 320px width (got ${narrowCheck.scrollWidth})`,
      ).toBeTruthy()
      expect(narrowCheck.overflowingNav, `${narrowPath} header nav links must stay within 320px viewport`).toEqual([])
      expect(narrowCheck.externalArrowsInNav, `${narrowPath} internal header nav links must not include external arrows`).toBe(0)
    }
  })
})

async function checkTimeline(page: Page) {
  expect(
    await page.locator('.release-timeline ol').evaluateAll(lists => lists.map(list => list.querySelectorAll('time').length)),
  ).toEqual([33])
  const offsets = await page.locator('.release-timeline li > span').evaluateAll(dots =>
    dots.map(dot => {
      const rail = dot.closest('ol')!
      const rect = dot.getBoundingClientRect()
      return rect.left + rect.width / 2 - rail.getBoundingClientRect().left - rail.clientLeft / 2
    }),
  )
  expect(offsets.length).toBe(33)
  expect(
    offsets.every(offset => Math.abs(offset) <= 1),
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
