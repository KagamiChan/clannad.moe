import { test, expect } from '@playwright/test'
import { crc32, inflateSync } from 'node:zlib'
import { chapterReading, checkHead, decodeHtml, expectRedirect, get, nodeQuery } from './http-helpers.ts'

test('social card PNG smoke check, 404, 308 redirect, and repeated cache hit', async ({ request }) => {
  const path = '/zh/og/home.png'
  const redirect = await request.get(path + '?cachebust=1', { maxRedirects: 0 })
  expect(redirect.status(), path + '?cachebust=1').toBe(308)
  expect(redirect.headers()['location']).toBe(path)
  expect(redirect.headers()['cache-control']).toBe('public, max-age=86400, s-maxage=604800')

  const missing = await request.get('/en/og/unknown.png?title=Hello', { maxRedirects: 0 })
  expect(missing.status()).toBe(404)

  const first = await request.get(path, { maxRedirects: 0 })
  const second = await request.get(path, { maxRedirects: 0 })
  for (const response of [first, second]) {
    expect(response.status(), path).toBe(200)
    expect(response.headers()['content-type'], path).toBe('image/png')
    expect(response.headers()['cache-control'], path).toBe('public, max-age=86400, s-maxage=604800')
  }
  const png = await first.body()
  const secondPng = await second.body()
  expect(png.toString('hex', 0, 8), path).toBe('89504e470d0a1a0a')
  expect(png.toString('ascii', 12, 16), path).toBe('IHDR')
  expect(png.readUInt32BE(16), path).toBe(1200)
  expect(png.readUInt32BE(20), path).toBe(630)
  const idat = png.indexOf('IDAT')
  expect(idat, path).toBeGreaterThan(0)
  const end = idat + 4 + png.readUInt32BE(idat - 4)
  expect(crc32(png.subarray(idat, end)), path + ' image checksum').toBe(png.readUInt32BE(end))
  expect(inflateSync(png.subarray(idat + 4, end)).length, path + ' RGBA scanlines').toBe((1200 * 4 + 1) * 630)
  expect(png.length, path).toBeLessThan(60 * 1024)
  expect(secondPng.equals(png)).toBe(true)
})

test('install manifest references correctly sized icons', async ({ request }) => {
  const manifest = await request.get('/manifest.webmanifest', { maxRedirects: 0 })
  expect(manifest.status()).toBe(200)
  expect(manifest.headers()['content-type'] ?? '').toMatch(/^application\/manifest\+json\b/)
  const pwa = await manifest.json()
  expect(pwa.name).toBe('CLANNAD.MOE')
  expect(pwa.short_name).toBe('CLANNAD.MOE')
  expect(pwa.display).toBe('standalone')
  expect(pwa.start_url).toBe('/')
  expect(pwa.scope).toBe('/')
  expect(pwa.theme_color).toBe('#fbfcfa')
  expect(pwa.background_color).toBe('#fbfcfa')
  const icons = [
    { src: '/icon-192.png', sizes: '192x192', type: 'image/png', purpose: 'any' },
    { src: '/icon-512.png', sizes: '512x512', type: 'image/png', purpose: 'any' },
    { src: '/icon-maskable-192.png', sizes: '192x192', type: 'image/png', purpose: 'maskable' },
    { src: '/icon-maskable-512.png', sizes: '512x512', type: 'image/png', purpose: 'maskable' },
  ]
  expect(pwa.icons).toEqual(icons)
  for (const { src, sizes } of [...icons, { src: '/apple-touch-icon.png', sizes: '180x180' }]) {
    const response = await request.get(src)
    expect(response.status(), src).toBe(200)
    expect(response.headers()['content-type'] ?? '', src).toMatch(/^image\/png\b/)
    const png = await response.body()
    expect(png.toString('ascii', 12, 16), src).toBe('IHDR')
    expect(png.readUInt32BE(16) + 'x' + png.readUInt32BE(20), src).toBe(sizes)
  }
  const ico = await request.get('/favicon.ico')
  expect(ico.status()).toBe(200)
  expect(ico.headers()['content-type'] ?? '').toMatch(/^image\/(?:x-icon|vnd\.microsoft\.icon)(?:;|$)/i)
  const bytes = await ico.body()
  expect(bytes.length).toBeGreaterThan(6)
  expect(bytes.subarray(0, 6)).toEqual(Buffer.from([0, 0, 1, 0, 2, 0]))

  const favicon = await request.get('/favicon.svg')
  expect(favicon.status()).toBe(200)
  expect(favicon.headers()['content-type'] ?? '').toMatch(/^image\/svg\+xml\b/)
  expect(await favicon.text()).toMatch(/<svg\b/)
})

test('service worker precaches the offline fallback and favicons', async ({ request }) => {
  expect(await get(request, '/offline.html')).toMatch(/You’re offline/)
  const worker = await request.get('/sw.js', { maxRedirects: 0 })
  expect(worker.status()).toBe(200)
  expect(worker.headers()['content-type'] ?? '').toMatch(/javascript/)
  expect(worker.headers()['cache-control']).toBe('no-cache')
  const source = await worker.text()
  const manifest = source.match(/^self\.__SW_MANIFEST = (.+);$/m)
  expect(manifest).not.toBeNull()
  expect(JSON.parse(manifest![1])).toEqual(
    ['/offline.html', '/favicon.svg', '/favicon.ico'].map((url) => ({
      url,
      revision: expect.stringMatching(/^[a-f0-9]{64}$/),
    })),
  )
  expect(source).toContain('addEventListener')
})

test('unknown pages include the localized shell, alert and recovery links', async ({ request }) => {
  // An unmatched URL can render the root before any localized page has loaded.
  for (const [lang, message] of Object.entries({
    en: 'Page not found',
    ja: 'ページが見つかりません',
    zh: '找不到这个页面',
  })) {
    const response = await request.get('/' + lang + '/missing', { maxRedirects: 0 })
    expect(response.status()).toBe(404)
    const html = await response.text()
    expect(html).toMatch(
      /class="site-shell [^"]*"[\s\S]*<header[\s\S]*<main id="main"[\s\S]*role="alert"[\s\S]*<footer/,
    )
    const alert = html.slice(html.indexOf('role="alert"'), html.indexOf('</main>'))
    expect(alert, lang + ' localized 404').toContain('>' + message + '</h1>')
    expect(alert).toContain('href="/' + lang + '/"')
    expect(alert).toContain('href="/' + lang + '/guide/intro"')
  }
})

test('locale redirects respect cookies, language weights and exclusions', async ({ request }) => {
  await expectRedirect(request, '/', '/zh/')
  await expectRedirect(request, '/', '/en/', {
    Cookie: 'clannad:lang=en',
    'Accept-Language': 'ja',
  })
  await expectRedirect(request, '/', '/ja/', {
    Cookie: 'clannad:lang=unknown',
    'Accept-Language': 'fr, EN-US;q=0.4, ja-JP;q=0.9, zh-CN;q=0',
  })
  await expectRedirect(request, '/', '/zh/', { 'Accept-Language': 'en;q=0, fr' })
  await expectRedirect(request, '/about', '/ja/about', { 'Accept-Language': 'ja' })
})

test('chapter redirects preserve node queries and expand public routes', async ({ request }) => {
  await expectRedirect(request, '/guide/public', '/zh/guide/public/apr-14')
  await expectRedirect(request, '/guide/public/apr-20' + nodeQuery, '/en/guide/public/apr-20' + nodeQuery, {
    Cookie: 'clannad:lang=en',
    'Accept-Language': 'zh-CN',
  })
  await expectRedirect(request, '/guide/nagisa?node=nagisa_0450', '/ja/guide/nagisa?node=nagisa_0450', {
    'Accept-Language': 'ja',
  })
  const common = await request.get('/en/guide/public', { maxRedirects: 0 })
  expect(common.status()).toBe(307)
  expect(common.headers()['location']).toBe('/en/guide/public/apr-14')
})

for (const { prefix, lang, cookie, accepted, headline, choice, condition, variant } of [
  {
    prefix: 'zh',
    lang: 'zh-CN',
    cookie: 'en',
    accepted: 'ja',
    choice: '这里是心跳☆学园',
    condition: '完全进入琴美线',
    variant: '最后就交给智代',
    headline: '4月20日',
  },
  {
    prefix: 'en',
    lang: 'en',
    cookie: 'ja',
    accepted: 'zh-CN',
    choice: 'Welcome to the Heartbeat☆Academy',
    condition: 'Committed to Kotomi’s route',
    variant: 'Give Tomoyo the last shot',
    headline: 'April 20',
  },
  {
    prefix: 'ja',
    lang: 'ja',
    cookie: 'zh-CN',
    accepted: 'en',
    choice: 'こちらときめき☆学園',
    condition: 'ことみルート確定',
    variant: '最後は智代に',
    headline: '4月20日',
  },
] as const) {
  const path = '/' + prefix
  const headers = { Cookie: 'clannad:lang=' + cookie, 'Accept-Language': accepted }
  const htmlLang = '<html lang="' + lang + '">'
  test.describe(prefix, () => {
    test('chapter prefix wins over conflicting preferences in server-rendered chapter text', async ({ request }) => {
      for (const requestHeaders of [undefined, headers]) {
        const chapterPath = '/guide/public/apr-20'
        const chapterHtml = await get(request, path + chapterPath, requestHeaders)
        const reading = chapterReading(chapterHtml)
        expect(chapterHtml, path + ' guide document language').toContain(htmlLang)
        expect(chapterHtml, path + ' chapter heading').toContain(headline + '</h1>')
        for (const wording of [choice, condition, 'Game Over 1']) {
          expect(decodeHtml(reading), path + ' readable SSR wording: ' + wording).toContain(wording)
        }
        expect(reading, path + ' node anchor').toContain('id="apr20_0360"')
        expect(reading, path + ' ordinary transition link').toContain('href="' + path + '/guide/kotomi#kotomi_0010"')
        checkHead(chapterHtml, prefix, chapterPath)
        const variantReading = chapterReading(await get(request, path + '/guide/nagisa', requestHeaders))
        expect(decodeHtml(variantReading), path + ' non-default variant choice').toContain(variant)
      }
    })

    test('deep links render the drawer with a canonical chapter URL', async ({ request }) => {
      const chapter = await get(request, path + '/guide/public/apr-20' + nodeQuery, headers)
      expect(chapter, lang + ' guide document language').toContain(htmlLang)
      expect(chapter, lang + ' chapter heading').toContain(headline + '</h1>')
      expect(chapter, lang + ' chart SSR').toMatch(/class="chart-shell /)
      expect(chapter, lang + ' node drawer SSR').toMatch(/class="drawer /)
      checkHead(chapter, prefix, '/guide/public/apr-20')
      expect(chapter, lang + ' link back to the site').toContain('href="' + path + '/"')
      expect(chapter, lang + ' guide zero Google Fonts links').not.toMatch(
        /fonts\.googleapis\.com|fonts\.gstatic\.com/i,
      )
      expect(chapter, lang + ' guide self-hosted IBM Plex Sans CSS').toMatch(/href="[^"]*plex-sans[^"]*\.css"/)
      if (prefix === 'zh') {
        expect(chapter, lang + ' guide self-hosted IBM Plex Sans SC CSS').toMatch(/href="[^"]*plex-sc[^"]*\.css"/)
      } else if (prefix === 'ja') {
        expect(chapter, lang + ' guide self-hosted IBM Plex Sans JP CSS').toMatch(/href="[^"]*plex-jp[^"]*\.css"/)
      }
    })
  })
}

test('SSR contains chart entries, navigation and requested nodes', async ({ request }) => {
  const prologue = await get(request, '/zh/guide/public/apr-14')
  expect(prologue).toMatch(/data-node="apr14_/)
  expect(prologue).toMatch(/href="\/zh\/guide\/public\/apr-20"/)
  expect(prologue, 'Empty SPA shell').not.toMatch(/<div id="root">/)

  const node = await get(request, '/zh/guide/public/apr-20' + nodeQuery)
  expect(node, 'Requested node heading').toMatch(/这里是心跳☆学园/)

  const basketball = await get(request, '/zh/guide/nagisa')
  for (const entry of ['nagisa_0300', 'nagisa_1420']) {
    expect(basketball, 'Missing inline basketball entry ' + entry).toContain('data-node="' + entry + '"')
  }
})

test('unsupported locales and malformed guide URLs return 404', async ({ request }) => {
  for (const path of [
    '/zh/guide/public/42',
    '/zh/guide/public/999',
    '/fr/',
    '/fr/about',
    '/xx/guide-markdown/nagisa',
    '/en/guide-markdown/public',
    '/en/guide-markdown/nagisa/extra',
  ]) {
    const response = await request.get(path, { maxRedirects: 0 })
    expect(response.status(), path).toBe(404)
  }
})

test('SSR starts without browser progress', async ({ request }) => {
  const ssr = await get(request, '/en/guide/after-story')
  expect(ssr, 'SSR renders the orb condition').toContain('data-node="after_story_0460"')
  expect(ssr, 'SSR starts without browser progress').not.toContain('data-met="true"')
})

test('SSR deep links keep reading markup and serialize only the relevant node index entries', async ({ request }) => {
  const deepLinkHtml = await get(request, '/en/guide/nagisa?node=nagisa_0010')
  expect(chapterReading(deepLinkHtml)).toContain('id="nagisa_0010"')
  const deepLinkScripts = [...deepLinkHtml.matchAll(/<script\b[^>]*>([\s\S]*?)<\/script>/g)].map((m) => m[1]).join('\n')
  expect(deepLinkScripts).toContain('nagisa_0010')
  expect(deepLinkScripts).not.toContain('after_story_1750')
  expect(deepLinkScripts).not.toContain('kotomi_0010')
})
