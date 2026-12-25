import { test, expect } from '@playwright/test'
import { entryAssets, get, origin, signal } from './http-helpers.ts'

test('robots.txt policy and blocked bot responses across site paths', async ({ request }) => {
  const robots = await get(request, '/robots.txt', undefined, 'text')
  const blockedBots = ['ClaudeBot', 'Claude-Web', 'Claude-User', 'Claude-SearchBot', 'anthropic-ai']
  const expectedRobots = [
    ...blockedBots.map(
      (bot) => 'User-agent: ' + bot + '\nContent-Signal: search=no, ai-input=no, ai-train=no\nDisallow: /\n',
    ),
    'User-agent: *\nContent-Signal: ' + signal + '\nAllow: /\n',
    'Sitemap: ' + origin + '/sitemap.xml\n',
  ].join('\n')
  expect(robots).toBe(expectedRobots)

  const assets = await entryAssets(request)
  const paths = [
    '/en/',
    '/en/guide/intro',
    '/en/guide-markdown/public/apr-14',
    '/llms.txt',
    '/sitemap.xml',
    '/manifest.webmanifest',
    '/sw.js',
    ...assets.map(([path]) => {
      expect(path).toBeDefined()
      expect(path).toMatch(/\S/)
      return path!
    }),
  ]

  for (const ua of ['ClaudeBot/1.0', 'Claude-User/1.0', 'anthropic-ai', 'Claude-Code/1.0']) {
    await Promise.all([
      get(request, '/robots.txt', { 'user-agent': ua }, 'text').then((body) => expect(body).toBe(expectedRobots)),
      ...paths.map(async (path) => {
        const blocked = await request.get(path, { maxRedirects: 0, headers: { 'user-agent': ua } })
        expect(blocked.status(), ua + ' ' + path).toBe(403)
        expect(await blocked.text()).toBe('Forbidden')
        expect(blocked.headers()['content-signal'], ua + ' ' + path).toBe('search=no, ai-input=no, ai-train=no')
        expect(blocked.headers()['x-robots-tag'], ua + ' ' + path).toBe('noindex, noai, noimageai')
      }),
    ])
  }
})

test('hashed JS and CSS assets serve immutable cache headers', async ({ request }) => {
  const assets = await entryAssets(request)
  await Promise.all(
    assets.map(async ([path, type]) => {
      expect(path, String(type)).toBeDefined()
      expect(path, String(type)).toMatch(/\S/)
      const asset = await request.get(path!, { maxRedirects: 0 })
      expect(asset.status(), path).toBe(200)
      expect(asset.headers()['content-type'], path).toMatch(type)
      expect(asset.headers()['cache-control'], path).toBe('public, max-age=31536000, immutable')
    }),
  )
})

test('split self-hosted fonts are served with swap and unicode-range subsets', async ({ request }) => {
  const prologue = await get(request, '/zh/guide/public/apr-14')

  // Verify self-hosted IBM Plex stylesheets and unicode-range split woff2 assets serve cleanly with font-display: swap.
  for (const fontPattern of [/href="([^"]*plex-sans[^"]*\.css)"/, /href="([^"]*plex-sc[^"]*\.css)"/]) {
    const cssPath = prologue.match(fontPattern)?.[1]
    if (!cssPath) throw new Error('Missing self-hosted font stylesheet matching ' + fontPattern)
    const cssResponse = await request.get(cssPath)
    await expect(cssResponse).toBeOK()
    expect(cssResponse.headers()['content-type'] ?? '').toMatch(/text\/css/)
    const cssText = await cssResponse.text()
    expect(cssText, cssPath + ' must declare font-display: swap').toMatch(/font-display:\s*swap/i)
    expect(cssText, cssPath + ' must serve unicode-range split subsets').toMatch(/unicode-range:/i)
    const woffPath = cssText.match(/url\(([^)]+\.woff2)\)/)?.[1]?.replace(/^['"]|['"]$/g, '')
    if (!woffPath) throw new Error(cssPath + ' did not reference a woff2 asset')
    const woffUrl = new URL(woffPath, cssResponse.url()).href
    const woffResponse = await request.get(woffUrl)
    await expect(woffResponse).toBeOK()
  }
})
