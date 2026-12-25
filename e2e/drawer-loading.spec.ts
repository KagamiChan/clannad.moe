import { test, expect } from './fixtures.ts'
import { waitForHydration } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test.describe(() => {
  test.use({ serviceWorkers: 'block' })

  test('Save-Data defers menus and indexes until requested', async ({ page, guide }) => {
    await page.addInitScript(() => Object.defineProperty(navigator, 'connection', { value: { saveData: true } }))
    let release = () => {}
    const held = new Promise<void>((resolve) => {
      release = resolve
    })
    const requests: string[] = []
    await page.route(/\/assets\/(menus|node-index)-.*\.(?:js|json)$/, async (route) => {
      requests.push(route.request().url())
      await held
      await route.continue()
    })
    try {
      await page.goto('/en/guide/intro')
      await waitForHydration(page)
      await page.locator('.nav a[href="/en/guide/public/apr-14"]').click()
      const card = page.locator('[data-node=apr14_0020] .node-main')
      await expect(card).toBeVisible()
      expect(requests).toEqual([])
      await card.click()
      await expect(page.locator('.drawer-title')).toBeVisible()
      await expect(guide.drawer.locator('[data-slot=skeleton]').first()).toBeVisible()
      await guide.closeDrawer()
      await guide.openChapterReading()
      await expect(page.locator('.chapter-reading[open] [data-slot=skeleton]').first()).toBeVisible()
      release()
      await expect(page.locator('.chapter-reading #apr14_0020 h2')).toBeVisible()
      await page.locator('.chapter-reading header button').click()
      await card.click()
      await expect(page.locator('.game-menu.current .menu-prompt')).toBeVisible()
    } finally {
      release()
    }
  })

  test('SSR deep links load the full node index only when save hints open', async ({ page, guide, companion }) => {
    const indexRequests: string[] = []
    page.on('request', (request) => {
      if (/\/assets\/node-index-.*\.(?:js|json)$/.test(new URL(request.url()).pathname))
        indexRequests.push(request.url())
    })

    await page.goto('/en/guide/nagisa?node=nagisa_0010')
    await waitForHydration(page)
    await expect(guide.drawer).toBeVisible()
    expect(indexRequests).toEqual([])

    await page.locator('.save-hints-btn').click()
    await expect(page.locator('.save-hints-btn')).toHaveAttribute('aria-pressed', 'true')
    await expect.poll(() => indexRequests.length).toBeGreaterThan(0)
    await expect(page.locator('.nav [data-save-count]').first()).toBeVisible()

    await companion.open()
    await expect(companion.panel).toBeVisible()
    await companion.openCatalog()
    await page.locator('[data-category=event]').click()
    await expect(page.locator('[data-pick-target]')).toHaveCount(14)
  })
})

test.describe(() => {
  test.use({ serviceWorkers: 'block', expectedConsoleError: /ERR_FAILED|Failed to fetch dynamically imported module/ })

  test('pending return actions fall back after menu failure', async ({ page, guide }) => {
    await page.addInitScript(() => Object.defineProperty(navigator, 'connection', { value: { saveData: true } }))
    let release = () => {}
    const held = new Promise<void>((resolve) => {
      release = resolve
    })
    try {
      await page.goto('/en/guide/public/apr-20')
      await waitForHydration(page)
      await page.route(/\/assets\/menus-.*\.js$/, async (route) => {
        await held
        await route.abort('failed')
      })
      await guide.openNode('apr20_0410')
      await expect(guide.drawer.locator('[aria-busy="true"]')).toBeVisible()
      await expect(guide.drawer.locator('.replay, .continue')).toHaveCount(0)
      release()
      await expect(guide.drawer.locator('.load-error')).toBeVisible()
      await expect(guide.drawer.locator('.replay')).toHaveAccessibleName(/^\D/)
      await expect(guide.drawer.locator('.continue')).toHaveAttribute('data-target', 'apr20_0800')
    } finally {
      release()
    }
  })
})

test.describe(() => {
  test.use({ serviceWorkers: 'block', expectedConsoleError: /ERR_FAILED|Failed to fetch/ })

  test('retrying a failed index preserves the node URL', async ({ page, guide }) => {
    await guide.gotoChapter('zh', 'public/apr-20')
    await expect(page.locator('.node').first()).toBeVisible()
    let failed = false
    const nodeIndexChunk = /\/assets\/node-index-[^/]+\.(?:js|json)/
    await page.route(nodeIndexChunk, async (route) => {
      if (failed) return route.continue()
      failed = true
      await route.abort('failed')
    })
    await guide.openNode('apr20_0360')
    await expect(page.locator('.load-error')).toBeVisible()
    expect(failed, 'The node index chunk must fail once').toBeTruthy()
    const failedUrl = page.url()
    expect(failedUrl).toMatch(/node=apr20_0360/)
    await page.unroute(nodeIndexChunk)
    await page.locator('.load-error button').click()
    await expect(guide.drawer.locator('.drawer-title')).toHaveText(/\S/)
    await expect(page).toHaveURL(failedUrl)
    await expect(page.locator('.load-error')).toHaveCount(0)
  })
})
