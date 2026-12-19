import { CompanionPanel } from './pages/companion.ts'
import { syntheticGlobal } from '../scripts/save-fixture.ts'
import type { Page } from '@playwright/test'
import { test, expect } from './fixtures.ts'
import { saveOfflineGuide } from './helpers.ts'
import { once } from 'node:events'
import { createServer } from 'node:http'
import manifest from '../data/manifest.json' with { type: 'json' }
const chapters = manifest.routes.flatMap(route => route.sections.map(section => section.sectionId))
const start = 'public/apr-14'
const packagePrefix = 'clannad-offline:'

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
test.setTimeout(240_000)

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

for (const entry of [
  {
    lang: 'en',
    documentLang: 'en',
    save: 'Save current language guide offline',
    search: 'Search the guide',
    query: '伊吹風子 massage her nose',
    offline: 'You’re offline',
  },
  {
    lang: 'zh',
    documentLang: 'zh-CN',
    save: '保存当前语言的离线攻略',
    search: '搜索攻略',
    query: '风子',
    offline: '当前处于离线状态',
  },
  {
    lang: 'ja',
    documentLang: 'ja',
    save: 'この言語の攻略をオフライン用に保存',
    search: '攻略を検索',
    query: '風子',
    offline: 'オフラインです',
  },
]) {
  test.describe(() => {
    test.use({ viewport: { width: 320, height: 640 } })

    test(`offline pack, chapter reloads and recovery in ${entry.lang}`, async ({
      page,
      context,
      guide,
      companion,
      search,
      origin: url,
    }) => {
      const { lang, documentLang, save, search: searchLabel, query, offline } = entry
      const path = '/' + lang + '/guide/'
      await page.goto(url + path + start)
      await test.step('Download the complete language pack', () => saveOfflineGuide(page, save))
      if (lang === 'en') await checkInstallability(page, url)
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

      if (lang === 'en') {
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
      }

      const fonts = lang === 'en' ? [] : await loadOptionalFont(page, lang)
      await test.step('Disconnect and load the saved introduction', async () => {
        await context.setOffline(true)
        const intro = await page.goto(url + path + 'intro')
        expect(intro?.fromServiceWorker()).toBe(true)
        await expect(page.locator('.event-legend li')).toHaveCount(8)
      })
      if (fonts.length) {
        const statuses = await page.evaluate(urls => Promise.all(urls.map(async url => (await fetch(url)).status)), fonts)
        expect(statuses, lang + ' cached font loads and the missing font returns a clean offline response').toEqual([200, 503])
      }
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
      await page.getByRole('combobox', { name: searchLabel }).fill(query)
      await expect(search.options.first()).toBeVisible()
      if (lang === 'en') {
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
      }

      await test.step('Verify every saved chapter offline', async () => {
        for (const chapter of chapters) {
          const response = await page.goto(url + path + chapter)
          expect(response?.status(), lang + ' ' + chapter).toBe(200)
          expect(response?.fromServiceWorker(), lang + ' ' + chapter).toBe(true)
          await expect(page.locator('html')).toHaveAttribute('lang', documentLang)
          await expect(page.locator('.chart-shell .node').first()).toBeAttached()
        }
      })
      const exported = await page.evaluate(async lang => {
        const response = await fetch('/' + lang + '/guide-markdown/fuuko')
        return [response.status, (await response.text()).includes('sectionId: `fuuko`')]
      }, lang)
      expect(exported).toEqual([200, true])
      if (lang === 'en') {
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
      }

      const previous = await page.goto('/')
      expect(previous?.fromServiceWorker()).toBe(true)
      await expect(page).toHaveURL(url + path + start)

      const fallback = await page.goto('/' + lang + '/uncached-page')
      expect(fallback?.status()).toBe(503)
      expect(fallback?.fromServiceWorker()).toBe(true)
      await expect(page.getByRole('heading', { name: offline, exact: true })).toBeVisible()
      if (lang === 'en') {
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
      }
    })
  })
}

test('service worker upgrade, stale HTML, rollback and cache invalidation', async ({
  page,
  context,
  guide,
  companion,
  origin: url,
}) => {
  const source = await fetch(url + '/sw.js').then(response => response.text())
  const firstLine = source.indexOf('\n')
  const previous = JSON.parse(source.slice('const config = '.length, firstLine - 1)) as {
    version: string
    entries: string[]
    immutable: string[]
    guides: Record<string, { assets: string[] }>
  }
  const oldVersion = previous.version
  const entryAsset = previous.entries[0]
  expect(entryAsset).toBeTruthy()
  const retiredAsset = entryAsset.replace(/\.js$/, '-previous.js')
  previous.immutable.push(retiredAsset)
  previous.guides.en.assets.push(retiredAsset)
  const previousWorker =
    'const config = ' + JSON.stringify(previous) + ';' + source.slice(firstLine).replace('"revision":"', '"revision":"previous-')
  let releaseInstall!: () => void
  const installing = new Promise<void>(resolve => {
    releaseInstall = resolve
  })
  let rollback = false
  let staleHtml = false
  const newVersion = (oldVersion[0] === '0' ? '1' : '0') + oldVersion.slice(1)
  let upgrading = false
  // A serving endpoint is required because Chromium fetches updates outside
  // Playwright page routing. Advance the real worker lifecycle on one origin.
  const server = createServer(async (request, response) => {
    try {
      if (request.url === '/sw.js') {
        response.writeHead(200, { 'Content-Type': 'text/javascript', 'Cache-Control': 'no-cache' })
        response.end(upgrading ? source.replace(oldVersion, newVersion) : previousWorker)
      } else {
        if (staleHtml && request.url === '/en/guide/' + start) {
          response.writeHead(200, { 'Content-Type': 'text/html' })
          response.end('<script src="/assets/next-build.js"></script>')
          return
        }
        if (rollback && request.url === '/offline.html') await installing
        if (request.url === retiredAsset && upgrading) {
          response.writeHead(404).end()
          return
        }
        const upstream = await fetch(url + (request.url === retiredAsset ? entryAsset : request.url), { redirect: 'manual' })
        const headers = new Headers(upstream.headers)
        headers.delete('content-encoding')
        headers.delete('content-length')
        headers.set('X-Test-Build', upgrading ? 'current' : 'previous')
        response.writeHead(upstream.status, Object.fromEntries(headers))
        response.end(Buffer.from(await upstream.arrayBuffer()))
      }
    } catch {
      response.writeHead(502).end()
    }
  })
  server.listen(0, '127.0.0.1')
  await once(server, 'listening')
  const address = server.address()
  if (!address || typeof address === 'string') throw new Error('Expected TCP server')
  const origin = 'http://127.0.0.1:' + address.port
  try {
    const entry = origin + '/en/guide/' + start
    await page.goto(entry)
    await page.waitForFunction(() => !!navigator.serviceWorker.controller)
    const oldCache = packagePrefix + oldVersion + ':visited:en'
    await waitForWorkerState(
      () =>
        page.evaluate(async ({ entry, oldCache }) => !!(await caches.match(entry, { cacheName: oldCache })), { entry, oldCache }),
      'the first visit was cached',
    )
    await context.setOffline(true)
    expect((await page.reload())?.status(), 'the first visited chapter is cached without a download').toBe(200)
    await companion.open('progress')
    await expect(page.locator('.offline-guide[data-offline-state=available][data-saved=false]')).toBeVisible()
    await context.setOffline(false)
    await guide.closeDrawer()
    await saveOfflineGuide(page, 'Save current language guide offline')
    const cachedBeforeUpgrade = origin + '/en/about'
    await page.goto(cachedBeforeUpgrade)
    await waitForWorkerState(
      () =>
        page.evaluate(
          async ({ cachedBeforeUpgrade, oldCache }) => !!(await caches.match(cachedBeforeUpgrade, { cacheName: oldCache })),
          { cachedBeforeUpgrade, oldCache },
        ),
      'the pre-upgrade editorial visit was cached',
    )
    await page.goto(origin + '/ja/guide/' + start)
    await saveOfflineGuide(page, 'この言語の攻略をオフライン用に保存')
    const english = packagePrefix + oldVersion + ':guide:en:0'
    const japanese = packagePrefix + oldVersion + ':guide:ja:0'
    await page.evaluate(() => caches.open('unrelated-app-cache'))
    await test.step('Install the new worker while retaining active caches', async () => {
      upgrading = true
      await page.evaluate(async () => (await navigator.serviceWorker.ready).update())
      await waitForWorkerState(
        () => page.evaluate(async () => !!(await navigator.serviceWorker.getRegistration())?.waiting),
        'the next worker is waiting while the original tab is open',
      )
      expect(await page.evaluate(name => caches.has(name), oldCache), 'active tabs retain their build caches').toBeTruthy()
    })
    await page.close()
    const fresh = await context.newPage()
    const updated = new CompanionPanel(fresh)
    const shell = await fresh.goto(origin + '/offline.html')
    expect(shell?.headers()['x-test-build'], 'the updated shell replaces the old revision').toBe('current')
    // Serwist creates the new runtime asset cache lazily, after the first chunk request.
    await waitForWorkerState(
      () => fresh.evaluate(async oldCache => !!navigator.serviceWorker.controller && !(await caches.has(oldCache)), oldCache),
      'the active upgrade purged previous visit history',
    )
    const names = await fresh.evaluate(() => caches.keys())
    expect(names.includes('unrelated-app-cache')).toBeTruthy()
    expect(names.includes(english) && names.includes(japanese), 'both completed packs survived activation').toBeTruthy()
    expect((await fetch(origin + retiredAsset)).status, 'the retired asset has disappeared from the server').toBe(404)
    const chapterUrl = origin + '/en/guide/fuuko'
    await fresh.goto(chapterUrl)
    const currentVisits = packagePrefix + newVersion + ':visited:en'
    await waitForWorkerState(
      () =>
        fresh.evaluate(async ({ chapterUrl, currentVisits }) => !!(await caches.match(chapterUrl, { cacheName: currentVisits })), {
          chapterUrl,
          currentVisits,
        }),
      'the newly visited chapter was cached by the new worker',
    )
    await context.setOffline(true)
    const fallback = await fresh.goto(cachedBeforeUpgrade)
    expect(fallback?.status(), 'the new worker no longer serves incidental page HTML').toBe(503)
    await expect(fresh.getByRole('heading', { name: 'You’re offline' })).toBeVisible()

    const archived = await fresh.goto(chapterUrl)
    expect(archived?.headers()['x-test-build'], 'offline navigation prefers the complete pack').toBe('previous')
    const bookmark = chapterUrl + '?node=fuuko_0090'
    const saved = await fresh.goto(bookmark)
    expect(saved?.status()).toBe(200)
    expect(saved?.fromServiceWorker()).toBe(true)
    expect(fresh.url()).toBe(bookmark)
    await expect(fresh.locator('.node.focused[data-node=fuuko_0090]')).toBeVisible()
    await expect(fresh.locator('.game-menu.referenced')).toBeVisible()
    expect(
      await fresh.evaluate(async path => (await fetch(path)).status, retiredAsset),
      'the retired asset loads from the preserved pack',
    ).toBe(200)

    await updated.open('progress')
    await fresh.getByRole('button', { name: 'Refresh download' }).click()
    await expect(fresh.locator('.offline-guide[data-saved=true][data-offline-state=error]')).toBeVisible()
    expect(await fresh.evaluate(name => caches.has(name), english), 'failed refresh keeps the inherited download').toBeTruthy()
    await context.setOffline(false)
    await fresh.getByRole('button', { name: 'Refresh download' }).click()
    await expect(fresh.locator('.offline-guide[data-saved=true][data-offline-state=available]')).toBeVisible()
    const refreshed = packagePrefix + newVersion + ':guide:en:0'
    const afterRefresh = await fresh.evaluate(() => caches.keys())
    expect(afterRefresh.includes(refreshed)).toBeTruthy()
    expect(!afterRefresh.includes(english)).toBeTruthy()
    expect(afterRefresh.includes(japanese)).toBeTruthy()

    await context.setOffline(true)
    const japaneseChapter = origin + '/ja/guide/fuuko'
    expect((await fresh.goto(japaneseChapter))?.status()).toBe(200)
    await updated.open('progress')
    await fresh.getByRole('button', { name: 'オフラインキャッシュを削除' }).click()
    await expect(fresh.locator('.offline-guide[data-saved=false][data-offline-state=available]')).toBeVisible()
    const afterClear = await fresh.evaluate(() => caches.keys())
    expect(afterClear.includes(refreshed)).toBeTruthy()
    expect(!afterClear.includes(japanese)).toBeTruthy()
    expect((await fresh.reload())?.status(), 'clearing an inherited pack removes its offline chapter').toBe(503)
    expect((await fresh.goto(bookmark))?.status()).toBe(200)
    await expect(fresh.locator('.node.focused[data-node=fuuko_0090]')).toBeVisible()
    // A stalled update must not delay access to the saved pack.
    await context.setOffline(false)
    await fresh.evaluate(() => {
      const update = ServiceWorkerRegistration.prototype.update
      ServiceWorkerRegistration.prototype.update = function () {
        ServiceWorkerRegistration.prototype.update = update
        document.body.dataset.updateStarted = 'true'
        return new Promise(() => {})
      }
    })
    await updated.open('progress')
    await expect(fresh.locator('body[data-update-started=true]')).toBeVisible()
    const available = fresh.locator('.offline-guide[data-saved=true][data-offline-state=available]')
    await expect(available.getByRole('button', { name: 'Clear offline cache' })).toBeVisible({ timeout: 2_000 })

    // HTML may change before a new worker is available. A reload must still work.
    staleHtml = true
    await available.getByRole('button', { name: 'Refresh download' }).click()
    const stale = fresh.locator('.offline-guide[data-saved=true][data-offline-state=stale]')
    await expect(stale).toBeVisible()
    expect(await fresh.evaluate(async () => !!(await navigator.serviceWorker.ready).waiting)).toBe(false)
    staleHtml = false
    await Promise.all([fresh.waitForEvent('load'), stale.getByRole('button', { name: 'Reload to update' }).click()])
    await expect(fresh.locator('.node.focused[data-node=fuuko_0090]')).toBeVisible()

    await test.step('Roll back and retry activation without closing the tab', async () => {
      // Roll back the deployment to exercise explicit activation without closing the tab.
      upgrading = false
      rollback = true
      await fresh.evaluate(async () => (await navigator.serviceWorker.ready).update())
      await updated.open('progress')
      await expect(available).toBeVisible()
      expect(await fresh.evaluate(async () => !!(await navigator.serviceWorker.ready).installing)).toBeTruthy()
      await expect(fresh.getByRole('button', { name: 'Reload to update' })).toHaveCount(0)
      releaseInstall()
      await waitForWorkerState(
        () => fresh.evaluate(async () => !!(await navigator.serviceWorker.ready).waiting),
        'the rollback is waiting for user confirmation',
      )
      await expect(stale.getByRole('button', { name: 'Clear offline cache' })).toBeVisible()
      await context.setOffline(true)
      await expect(available.getByRole('button', { name: 'Refresh download' })).toBeVisible()
      await expect(available.getByRole('button', { name: 'Clear offline cache' })).toBeEnabled()
      await expect(fresh.getByRole('button', { name: 'Reload to update' })).toHaveCount(0)
      expect(await fresh.evaluate(async () => !!(await navigator.serviceWorker.ready).waiting)).toBeTruthy()
      await context.setOffline(false)
      await expect(stale).toBeVisible()

      // Ignore the first activation request. The button should recover for a retry.
      await fresh.evaluate(() => {
        const post = ServiceWorker.prototype.postMessage
        ServiceWorker.prototype.postMessage = function (message, transfer) {
          if (message.type === 'SKIP_WAITING') {
            ServiceWorker.prototype.postMessage = post
            return
          }
          post.call(this, message, transfer as StructuredSerializeOptions)
        }
      })
      const reload = stale.getByRole('button', { name: 'Reload to update' })
      await reload.click()
      await expect(stale.locator('button:disabled').first()).toBeVisible()
      await Promise.all([fresh.waitForEvent('load'), reload.click({ timeout: 10_000 })])
      await updated.open('progress')
      await expect(fresh.locator('.offline-guide[data-saved=true][data-offline-state=available]')).toBeVisible()
      expect(await fresh.evaluate(name => caches.has(name), currentVisits)).toBe(false)
    })
  } finally {
    releaseInstall()
    server.close()
  }
})
