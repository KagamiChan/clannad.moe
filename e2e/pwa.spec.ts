import { syntheticGlobal } from '../scripts/save-fixture.ts'
import type { Page } from '@playwright/test'
import { test, expect } from './fixtures.ts'
import { saveOfflineGuide } from './helpers.ts'
import manifest from '../data/manifest.json' with { type: 'json' }

const chapters = manifest.routes.flatMap(route => route.sections.map(section => section.sectionId))
const start = 'public/apr-14'

async function waitForWorkerState(check: () => Promise<boolean>, message: string) {
  await expect.poll(check, { message, timeout: 15_000 }).toBe(true)
}
async function checkInstallability(page: Page, url: string) {
  const client = await page.context().newCDPSession(page)
  try {
    const manifest = await client.send('Page.getAppManifest')
    expect(manifest.url).toBe(url + '/manifest.webmanifest')
    expect(manifest.errors).toEqual([])
    expect((await client.send('Page.getInstallabilityErrors')).installabilityErrors).toEqual([])
  } finally {
    await client.detach()
  }

  const installation = await page.evaluate(async () => {
    const registration = await navigator.serviceWorker.ready
    const names = [
      '/icon-192.png',
      '/icon-512.png',
      '/icon-maskable-192.png',
      '/icon-maskable-512.png',
      '/apple-touch-icon.png',
      '/zh/og/home.png',
    ]
    const sizes = await Promise.all(
      names.map(async src => {
        const image = new Image()
        image.src = src
        await image.decode()
        return [image.naturalWidth, image.naturalHeight]
      }),
    )
    return {
      worker: registration.active?.scriptURL,
      scope: registration.scope,
      sizes,
    }
  })
  expect(installation.worker).toBe(url + '/sw.js')
  expect(installation.scope).toBe(url + '/')
  expect(installation.sizes).toEqual([
    [192, 192],
    [512, 512],
    [192, 192],
    [512, 512],
    [180, 180],
    [1200, 630],
  ])
}

async function inspectPack(page: Page, lang: string, ids: string[]) {
  const payload = await page.evaluate(async lang => {
    const names = (await caches.keys()).filter(name => name.includes(':guide:'))
    const cache = await caches.open(names.find(name => name.includes(':guide:' + lang + ':'))!)
    const groups: Record<string, { count: number; bytes: number }> = {}
    const pages = []
    const markdown = []
    const indexes = []
    for (const request of await cache.keys()) {
      const path = new URL(request.url).pathname
      if (path.includes('/guide/')) pages.push(path)
      if (path.includes('/guide-markdown/')) markdown.push(path)
      if (path.includes('/_virtual_guide-search-')) indexes.push(path)
      const group = path.includes('/guide/')
        ? 'HTML'
        : path.includes('/guide-markdown/')
          ? 'Markdown'
          : path.endsWith('.woff2')
            ? 'fonts'
            : path.endsWith('.js')
              ? 'JavaScript'
              : path.endsWith('.css')
                ? 'CSS'
                : 'other'
      groups[group] ??= { count: 0, bytes: 0 }
      groups[group].count++
      groups[group].bytes += (await (await cache.match(request))!.blob()).size
    }
    return { groups, names, pages, markdown, indexes, hasIco: !!(await cache.match('/favicon.ico')) }
  }, lang)
  expect(payload.hasIco, lang + ' offline pack includes the ICO favicon').toBeTruthy()
  expect(payload.names.length, lang + ' has exactly one complete pack').toBe(1)
  expect(payload.pages.sort()).toEqual([...ids, 'intro'].map(id => '/' + lang + '/guide/' + id).sort())
  expect(payload.markdown.sort()).toEqual(ids.map(id => '/' + lang + '/guide-markdown/' + id).sort())
  expect(payload.indexes.length).toBe(1)
  expect(payload.indexes[0].includes('search-' + lang + '-')).toBeTruthy()
  await test
    .info()
    .attach('Decoded offline payload for ' + lang, { body: JSON.stringify(payload.groups), contentType: 'application/json' })
  return payload.names[0]
}

async function loadOptionalFont(page: Page, lang: string) {
  const paths = await page.evaluate(
    async family => {
      await document.fonts.ready
      const stylesheet = document.querySelector<HTMLLinkElement>('link[href*="/assets/plex-' + family + '-"]')!
      const css = await fetch(stylesheet.href).then(response => response.text())
      const candidates = new Set(
        [...css.matchAll(/url\(["']?([^"')]+\.woff2)/g)].map(match => new URL(match[1], stylesheet.href).href),
      )
      const unused = []
      for (const path of candidates) {
        if (!(await caches.match(path))) unused.push(path)
        if (unused.length === 2) break
      }
      return unused
    },
    lang === 'zh' ? 'sc' : 'jp',
  )
  expect(paths.length, lang + ' optional font slices were excluded from prefetch').toBe(2)
  const [loaded] = paths
  const fetched = await page.evaluate(async url => {
    const response = await fetch(url)
    return [response.status, (await response.arrayBuffer()).byteLength]
  }, loaded)
  expect(fetched[0]).toBe(200)
  expect(fetched[1] > 0).toBeTruthy()
  await waitForWorkerState(() => page.evaluate(async url => !!(await caches.match(url)), loaded), 'font slice was cached on demand')
  return paths
}

test.use({ expectedConsoleError: /Failed to load resource|ERR_INTERNET_DISCONNECTED|Failed to fetch dynamically imported module/ })

test.describe(() => {
  test.use({ viewport: { width: 1440, height: 1000 } })

  test('offline status follows locale even when the message port stalls', async ({ page, guide, companion }) => {
    const plannerRequests: string[] = []
    page.on('request', request => {
      if (/companion-panel-|guide-planner-data/.test(request.url())) plannerRequests.push(request.url())
    })
    await page.goto('/en/guide/misae')
    await page.waitForFunction(() => !!navigator.serviceWorker.controller)
    expect(plannerRequests).toEqual([])
    await page.context().setOffline(true)
    await companion.open()
    const retry = page.getByRole('button', { name: 'Retry', exact: true })
    await expect(retry).toBeVisible()
    const planTab = companion.tab('plan')
    const progressTab = companion.tab('progress')
    await planTab.press('ArrowRight')
    await expect(progressTab.and(page.locator('[aria-selected=true]:focus'))).toBeVisible()
    await page.locator('.orb-count button').last().click()
    await expect(companion.orbInput()).toHaveValue('1')
    const events = page.locator('.progress-panel .check input')
    await expect(events).toHaveCount(8)
    await events.first().check()
    await expect(page.getByText('0 cards visited')).toHaveCount(0)
    await expect(page.locator('.offline-guide[data-saved=false][data-offline-state=available]')).toBeVisible()
    const fields = new Array<number>(120).fill(0)
    fields[0] = 6
    await companion.uploadSaves({
      name: 'offline.sav',
      mimeType: 'application/octet-stream',
      buffer: Buffer.from(syntheticGlobal(fields)),
    })
    await expect(page.locator('.save-result[data-kind=global]')).toBeVisible()
    await expect(companion.orbInput()).toHaveValue('6')
    await progressTab.press('Home')
    await page.context().setOffline(false)
    await retry.click()
    await expect(page.locator('[data-plan-target]')).toBeVisible()
    // A stalled status port must not leave progress controls bound to the previous locale.
    await page.clock.install()
    await page.evaluate(() => {
      const post = ServiceWorker.prototype.postMessage
      ServiceWorker.prototype.postMessage = function (message, transfer) {
        if (message.type === 'status') {
          const port = (transfer as MessagePort[])[0]
          if (message.lang === 'en') port.postMessage({ type: 'status', lang: 'en', savedAt: 42 })
          else {
            ServiceWorker.prototype.postMessage = post
            port.postMessage({ type: 'status', lang: 'en', savedAt: 42 })
            setTimeout(() => port.postMessage({ type: 'progress', lang: 'ja', completed: 1, total: 2 }), 20_000)
          }
          return
        }
        post.call(this, message, transfer as StructuredSerializeOptions)
      }
    })
    await progressTab.click()
    await expect(page.locator('.offline-guide[data-saved=true]')).toBeVisible()
    await guide.language.selectOption('ja')
    await expect(page.locator('.offline-guide[data-saved=false][data-offline-state=loading]')).toBeVisible()
    await page.clock.fastForward(20_000)
    await expect(page.locator('.offline-guide').getByRole('progressbar')).toBeVisible()
    await page.clock.fastForward(15_000)
    await expect(page.locator('.offline-guide')).toHaveAttribute('data-offline-state', 'busy')
    await page.clock.fastForward(16_000)
    await expect(page.locator('.offline-guide[data-offline-state=error]')).toBeVisible()
    await page.evaluate(() => window.dispatchEvent(new Event('online')))
    await expect(page.locator('.offline-guide[data-offline-state=available][data-saved=false]')).toBeVisible()
  })
})

test('CJK font slices and localized fallback work offline', async ({ page, context }) => {
  test.slow()
  await page.goto('/zh/guide/' + start)
  await saveOfflineGuide(page, '保存当前语言的离线攻略')
  const fonts = await loadOptionalFont(page, 'zh')
  await context.setOffline(true)
  const intro = await page.goto('/zh/guide/intro')
  expect(intro?.fromServiceWorker()).toBe(true)
  await expect(page.locator('html')).toHaveAttribute('lang', 'zh-CN')
  const statuses = await page.evaluate(urls => Promise.all(urls.map(async url => (await fetch(url)).status)), fonts)
  expect(statuses).toEqual([200, 503])
  const fallback = await page.goto('/zh/uncached-page')
  expect(fallback?.status()).toBe(503)
  expect(fallback?.fromServiceWorker()).toBe(true)
  await expect(page.getByRole('heading', { name: '当前处于离线状态' })).toBeVisible()
})

test.describe(() => {
  test.use({ viewport: { width: 320, height: 640 } })

  test(`offline pack, chapter reloads and recovery in English`, async ({
    page,
    context,
    guide,
    companion,
    search,
    origin: url,
  }) => {
    test.slow()
    const lang = 'en'
    const searchLabel = 'Search the guide'
    const path = '/' + lang + '/guide/'
    await page.goto(url + path + start)
    await test.step('Download the complete language pack', () => saveOfflineGuide(page, 'Save current language guide offline'))
    await checkInstallability(page, url)
    const name = await inspectPack(page, lang, chapters)
    await companion.open('progress')
    const panel = page.locator('.offline-guide')
    await expect(page.locator('.offline-guide[data-offline-state=available]')).toBeVisible()
    expect(
      await panel.evaluate(section => {
        const bounds = section.getBoundingClientRect()
        return (
          document.documentElement.scrollWidth <= 320 &&
          section.scrollWidth <= section.clientWidth &&
          bounds.left >= 0 &&
          bounds.right <= 320
        )
      }),
      lang + ' guide and offline controls fit at 320px',
    ).toBeTruthy()

    await panel.getByRole('button', { name: 'Refresh download' }).click()
    await expect(page.locator('.offline-guide[data-saved=true][data-offline-state=available]')).toBeVisible()
    const afterRefresh = await page.evaluate(() => caches.keys())
    expect(!afterRefresh.includes(name), 'refresh replaced the previous complete cache').toBeTruthy()
    await page.evaluate(async () => {
      for (const path of ['/sitemap.xml', '/llms.txt', '/robots.txt']) await (await fetch(path)).text()
    })
    await waitForWorkerState(
      () =>
        page.evaluate(async () =>
          (await Promise.all(['/sitemap.xml', '/llms.txt', '/robots.txt'].map(path => caches.match(path)))).every(Boolean),
        ),
      'discovery documents were cached',
    )
    await test.step('Disconnect and load the saved introduction', async () => {
      await context.setOffline(true)
      const intro = await page.goto(url + path + 'intro')
      expect(intro?.fromServiceWorker()).toBe(true)
      await expect(page.locator('.event-legend li')).toHaveCount(8)
    })
    for (const suffix of ['/', '?utm_source=bookmark', '/?utm_source=link&node=misae_0140']) {
      const snapshot = await page.goto(url + path + 'misae' + suffix)
      expect(snapshot?.status()).toBe(200)
      expect(snapshot?.fromServiceWorker()).toBe(true)
      await expect(page.locator('.node').first()).toBeVisible()
      if (suffix.includes('node=')) {
        await expect(guide.drawer).toBeVisible()
        expect(new URL(page.url()).searchParams.get('node')).toBe('misae_0140')
      }
    }
    // These document requests were never made by a browser page before the download.
    const first = await page.goto(url + path + 'public/apr-20')
    expect(first?.status()).toBe(200)
    expect(first?.fromServiceWorker()).toBe(true)
    await expect(page.locator('.node').first()).toBeVisible()
    await page.getByRole('button', { name: searchLabel }).click()
    await page.getByRole('combobox', { name: searchLabel }).fill('伊吹風子 massage her nose')
    await expect(search.options.first()).toBeVisible()
    await page.getByRole('option', { name: /Massage her nose.*Fuko Ibuki.*April 30/ }).click()
    await expect(page).toHaveURL('/en/guide/fuuko?node=fuuko_0800')
    await expect(guide.drawer.getByText('Massage her nose', { exact: true }).first()).toBeVisible()
    const bookmark = page.url()
    const reload = await page.reload()
    expect(reload?.status(), 'a bookmark reload serves the saved chapter').toBe(200)
    expect(reload?.fromServiceWorker()).toBe(true)
    await expect(page).toHaveURL(bookmark)
    await expect(page.locator('.node.focused[data-node=fuuko_0800]')).toBeVisible()
    await expect(guide.drawer.getByText('Massage her nose', { exact: true }).first()).toBeVisible()
    await guide.closeDrawer()
    await guide.openNode('fuuko_0090')
    await expect(page.locator('.script-note')).toBeVisible()
    await expect(page.locator('.game-menu.referenced .menu-choice').first()).toBeVisible()
    await companion.open('plan')
    await companion.pickTarget('misae_0140')
    await expect(page.locator('.planner-panel[data-plan-status=conditional]')).toBeVisible()
    await page.locator('[data-plan-step=critical] [data-plan-node=misae_0030]').click()
    await expect(page).toHaveURL('/en/guide/misae?node=misae_0030')
    await expect(page.locator('.node.focused[data-node=misae_0030][data-planner-node=critical]')).toBeVisible()
    const exported = await page.evaluate(async lang => {
      const response = await fetch('/' + lang + '/guide-markdown/fuuko')
      return [response.status, (await response.text()).includes('sectionId: `fuuko`')]
    }, lang)
    expect(exported).toEqual([200, true])
    const discovery = await page.evaluate(async () => {
      const results = []
      for (const path of ['/sitemap.xml', '/llms.txt', '/robots.txt']) {
        const response = await fetch(path)
        results.push([response.status, (await response.text()).includes('https://clannad.moe/')])
      }
      return results
    })
    expect(discovery).toEqual([
      [200, true],
      [200, true],
      [200, true],
    ])

    const previous = await page.goto('/')
    expect(previous?.fromServiceWorker()).toBe(true)
    await expect(page).toHaveURL(url + path + start)

    const fallback = await page.goto('/' + lang + '/uncached-page')
    expect(fallback?.status()).toBe(503)
    expect(fallback?.fromServiceWorker()).toBe(true)
    await expect(page.getByRole('heading', { name: 'You’re offline', exact: true })).toBeVisible()
    const other = await page.goto('/ja/guide/fuuko')
    expect(other?.status(), 'a saved chapter never fills another locale').toBe(503)
    await expect(page.getByRole('heading', { name: 'オフラインです' })).toBeVisible()

    await page.goto(url + path + start)
    await companion.open('progress')
    await panel.getByRole('button', { name: 'Refresh download' }).click()
    await expect(page.locator('.offline-guide[data-saved=true][data-offline-state=error]')).toBeVisible()
    await panel.getByRole('button', { name: 'Clear offline cache' }).click()
    await expect(page.locator('.offline-guide[data-saved=false][data-offline-state=available]')).toBeVisible()
    const cleared = await page.goto(url + path + 'fuuko')
    expect(cleared?.status(), 'clearing a pack also removes its visited HTML').toBe(503)
  })
})
