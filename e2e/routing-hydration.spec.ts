import { loadGuide } from '../scripts/planner/guide-loader.ts'
import type { Request } from '@playwright/test'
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
    await expect(page.locator('.site-header select:enabled')).toBeVisible()
    const heading = page.locator('main [role="alert"] h1')
    await expect(heading).toHaveText(/\S/)
    const title = (await heading.innerText()) + ' · CLANNAD.MOE'
    expect([...html.split('</head>')[0].matchAll(/<title>([^<]+)<\/title>/g)].map((m) => m[1])).toEqual([title])
    await expect(page).toHaveTitle(title)
    await expect(page.locator('.site-shell footer')).toHaveCount(1)
  })
})

test('locale switcher persists cookie for legacy deep links while canonical URLs override it', async ({
  page,
  guide,
}) => {
  await page.goto('/en/timeline')
  await waitForHydration(page)
  await guide.switchLanguage('ja')
  await expect(page.locator('html')).toHaveAttribute('lang', 'ja')
  expect(new URL(page.url()).pathname).toBe('/ja/timeline')
  await page.locator('header').getByRole('link', { name: '購入', exact: true }).click()
  await expect(page).toHaveURL('/ja/buy')
  expect((await page.context().cookies()).find((cookie) => cookie.name === 'clannad:lang')?.value).toBe('ja')

  // Legacy chapter links honor the cookie, but a canonical chapter ignores it.
  const deepLink = '/guide/public/apr-20?node=apr20_0360'
  await page.goto(deepLink)
  await expect(page).toHaveURL('/ja' + deepLink)
  await expect(page.locator('html')).toHaveAttribute('lang', 'ja')
  await expect(guide.drawer).toBeVisible()

  await page.goto('/en' + deepLink)
  await expect(page.locator('html')).toHaveAttribute('lang', 'en')
  await expect(page.locator('.chapter h1')).toHaveText(/\S/)
  await page.getByRole('link', { name: 'CLANNAD.MOE home' }).click()
  await expect(page).toHaveURL('/en/')
  await expect(page.locator('.site-prose')).toBeVisible()
  await expect(page.locator('.app')).toHaveCount(0)
})

test('staff fragments survive a language change', async ({ page, guide }) => {
  await page.goto('/en/staff?source=guide#film')
  await waitForHydration(page)
  await guide.switchLanguage('ja')
  await expect(page).toHaveURL('/ja/staff?source=guide#film')
})

test('chapter list and browser back navigation', async ({ page, guide }) => {
  await guide.gotoChapter('zh', 'public/apr-14')
  await expect(page.locator('.node').first()).toBeVisible()
  await expect(page.locator('.nav button[aria-expanded]:not(.sidebar-collapse-btn)')).toHaveCount(0)
  await expect(page.locator('.nav > a'), 'Introduction and single-section routes').toHaveCount(12)
  await expect(page.locator('.nav a[href*="/guide/public/"]')).toHaveCount(13)
  await expect(page.locator('.nav a').first()).toHaveAttribute('href', '/zh/guide/intro')
  expect((await page.locator('.node').count()) > 0).toBeTruthy()
  expect((await page.locator('.chapter h1').innerText()).length > 0).toBeTruthy()

  // Browser history still returns to the previous chapter.
  await page.locator('.nav a[href="/zh/guide/public/apr-21"]').click()
  await expect(page.locator('[data-node=apr21_0010]')).toBeVisible()
  await page.goBack()
  await expect(page.locator('[data-node=apr14_0010]')).toBeVisible()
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
      const previous = await page.title()
      await page.locator('.nav a[href="/en/guide/public/apr-14"]').click()
      await expect(page.getByRole('main').getByRole('alert')).toHaveText(/\S/)
      await expect(page).not.toHaveTitle(previous)
      await expect(page).toHaveTitle(/\S.* · CLANNAD\.MOE$/)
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
        await expect(status).toHaveText(/\S/)
        expect(await shell.evaluate((el) => el.isConnected)).toBeTruthy()
        await expect(page.locator('.site-header')).toBeVisible()
        await expect(target).toBeVisible()
        await expect(target).toHaveAttribute('aria-current', 'page')
        const heading = page.locator('.chapter-header h1')
        await expect(heading).toBeVisible()
        await expect(heading).toHaveText(/\S/)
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
    await expect(page).toHaveURL('/en/guide/public/apr-20')
  })
})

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
