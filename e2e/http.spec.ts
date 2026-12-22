import { test, expect, type APIRequestContext } from '@playwright/test'
import { readFileSync } from 'node:fs'
import { boundMenus } from '@clannad/core/menu-table'
import { loadGuide } from '../scripts/planner/guide-loader.ts'
import { crc32, inflateSync } from 'node:zlib'

const { sections, menuTable } = loadGuide()

const origin = 'https://clannad.moe'
const signal = 'search=yes, ai-input=yes, ai-train=yes'
const chapterIds = [...sections.keys()]
const menus = boundMenus(menuTable)
const live = new Set(menus.filter((menu) => menu.role === 'live-choice').map((menu) => menu.parentId))
const languageTags = { zh: 'zh-Hans', en: 'en', ja: 'ja', 'x-default': 'zh-Hans' }
const prefixes = ['zh', 'en', 'ja'] as const
const pagePaths = [
  '/',
  '/about',
  '/buy',
  '/timeline',
  '/staff',
  '/guide/intro',
  ...chapterIds.map((id) => '/guide/' + id),
]
const unresolvedMarkup = /\{(?:\d+|route)\}|(?:<|&lt;)\/?(?:red|blue)(?:>|&gt;)/
const types = {
  html: /^text\/html(?:;|$)/i,
  xml: /^application\/xml; charset=utf-8$/i,
  markdown: /^text\/markdown; charset=utf-8$/i,
  text: /^text\/plain; charset=utf-8$/i,
}

const exportUrls = prefixes.flatMap((prefix) => chapterIds.map((id) => origin + '/' + prefix + '/guide-markdown/' + id))
const conflicting = { Cookie: 'clannad:lang=ja', 'Accept-Language': 'en-US' }
const nodeQuery = '?node=apr20_0360'
async function get(
  request: APIRequestContext,
  pathname: string,
  headers?: Record<string, string>,
  type: keyof typeof types = 'html',
) {
  const response = await request.get(pathname, { maxRedirects: 0, headers })
  expect(response.status(), pathname).toBe(200)
  expect(response.headers()['content-type'] ?? '', pathname).toMatch(types[type])
  expect(response.headers()['x-robots-tag'] ?? '', pathname).not.toMatch(/noindex|none/i)
  const fields = response.headers()
  expect(fields['x-content-type-options'], pathname).toBe('nosniff')
  expect(fields['referrer-policy'], pathname).toBe('strict-origin-when-cross-origin')
  expect(fields['permissions-policy'], pathname).toContain('camera=()')
  if (type === 'html') {
    expect(fields['x-frame-options'], pathname).toBe('DENY')
    expect(fields['content-security-policy'], pathname).toContain("default-src 'self'")
    expect(fields['content-security-policy'], pathname).toContain("frame-ancestors 'none'")
  }
  const localizedHtml = type === 'html' && prefixes.some((prefix) => pathname.startsWith('/' + prefix + '/'))
  if (localizedHtml || type === 'markdown' || pathname === '/sitemap.xml' || pathname === '/llms.txt') {
    expect(fields['cache-control'], pathname).toBe('public, max-age=300, s-maxage=86400, stale-while-revalidate=604800')
  }
  if (pathname === '/robots.txt') expect(fields['content-signal']).toBeUndefined()
  else if (localizedHtml || type === 'markdown' || type === 'text')
    expect(fields['content-signal'], pathname).toBe(signal)
  if (type === 'markdown' || pathname === '/llms.txt') {
    expect(fields['x-markdown-tokens'], pathname).toMatch(/^[1-9]\d*$/)
  }
  const path = pathname.split('?')[0]
  const chapter = path.includes('/guide/') && !path.endsWith('/intro')
  if (chapter) expect(fields.vary?.toLowerCase().split(/,\s*/), pathname).toContain('accept')
  if (type === 'markdown') {
    expect(fields.link).toBe('<' + origin + path.replace('/guide-markdown/', '/guide/') + '>; rel="canonical"')
  } else if (localizedHtml) {
    const expected = chapter
      ? '<' + origin + path.replace('/guide/', '/guide-markdown/') + '>; rel="alternate"; type="text/markdown"'
      : '<' + origin + '/llms.txt>; rel="describedby"; type="text/plain"'
    expect(fields.link, pathname).toContain(expected)
    expect(fields.link, pathname).not.toContain('<' + origin + '/llms.txt>; rel="alternate"')
  }
  return response.text()
}

function expectedAlternates(path: string) {
  return Object.entries(languageTags).map(([prefix, hreflang]) => [
    prefix === 'x-default' ? prefix : hreflang,
    origin + '/' + (prefix === 'x-default' ? 'zh' : prefix) + path,
  ])
}

function checkHead(html: string, prefix: string, path: string) {
  const head = html.split('</head>')[0]
  const url = origin + '/' + prefix + path
  expect([...head.matchAll(/<link rel="canonical" href="([^"]+)"/g)].map((match) => match[1])).toEqual([url])
  const titles = [...head.matchAll(/<title>([^<]+)<\/title>/g)]
  expect(titles.length, url + ' title').toBe(1)
  if (path === '/') expect(titles[0][1]).toBe('CLANNAD.MOE')
  else expect(titles[0][1]).toMatch(/ · CLANNAD\.MOE$/)
  if (path === '/buy') {
    const buy = { zh: '购买 CLANNAD', en: 'Buy CLANNAD', ja: 'CLANNAD を購入' }[prefix]
    expect(titles[0][1], url).toBe(buy + ' · CLANNAD.MOE')
  } else if (!path.startsWith('/guide/')) {
    expect(titles[0][1].match(/CLANNAD/g)?.length, url + ' single brand in title').toBe(1)
  }
  const descriptions = [...head.matchAll(/<meta name="description" content="([^"]+)"/g)]
  expect(descriptions.length, url + ' description').toBe(1)
  const og = Object.fromEntries(
    [...head.matchAll(/<meta property="og:([^"]+)" content="([^"]+)"/g)].map((match) => [match[1], match[2]]),
  )
  expect(og, url + ' OpenGraph metadata').toEqual({
    type: path.startsWith('/guide/') ? 'article' : 'website',
    site_name: 'CLANNAD.MOE',
    title: titles[0][1],
    description: descriptions[0][1],
    url,
    locale: { zh: 'zh_CN', en: 'en_US', ja: 'ja_JP' }[prefix],
    image: origin + '/' + prefix + '/og' + (path === '/' ? '/home' : path) + '.png',
    'image:type': 'image/png',
    'image:width': '1200',
    'image:height': '630',
    'image:alt': titles[0][1],
  })
  const twitter = Object.fromEntries(
    [...head.matchAll(/<meta name="twitter:([^"]+)" content="([^"]+)"/g)].map((match) => [match[1], match[2]]),
  )
  expect(twitter, url + ' Twitter card').toEqual({
    card: 'summary_large_image',
    title: og.title,
    description: og.description,
    image: og.image,
    'image:alt': titles[0][1],
  })
  expect(head, url).toMatch(/<link rel="manifest" href="\/manifest\.webmanifest"/)
  expect(head, url).toMatch(/<link rel="icon" href="\/favicon\.ico" sizes="32x32"/)
  expect(head, url).toMatch(/<link rel="icon" type="image\/svg\+xml" href="\/favicon\.svg"/)
  expect(head, url).toMatch(/<link rel="apple-touch-icon" sizes="180x180" href="\/apple-touch-icon\.png"/)
  expect(head, url).toMatch(/<meta name="theme-color" content="#fbfcfa"/)
  expect(head, url).not.toMatch(/<meta\b[^>]*(?:robots|googlebot)[^>]*(?:noindex|none)/i)
  const alternates = [...head.matchAll(/<link rel="alternate" hrefLang="([^"]+)" href="([^"]+)"/gi)]
  expect(
    alternates.map((match) => match.slice(1)),
    url + ' alternates',
  ).toEqual(expectedAlternates(path))
  const chapter = path.startsWith('/guide/') && path !== '/guide/intro'
  const markdown = head.match(/<link rel="alternate" type="text\/markdown"[^>]*href="([^"]+)"/)?.[1]
  if (chapter) {
    expect(markdown, url).toBe(url.replace('/guide/', '/guide-markdown/'))
  } else {
    expect(markdown, url).toBeUndefined()
    expect(head, url).toContain(
      '<link rel="describedby" type="text/plain" title="llms.txt" href="' + origin + '/llms.txt"',
    )
  }
  expect(head, url).not.toMatch(/<link rel="alternate"[^>]*href="[^"]*\/llms\.txt"/)
  expect(html, url).toMatch(/<footer\b[^>]*>[\s\S]*?<a href="\/llms.txt">llms.txt<\/a>/)
  const scripts = [...head.matchAll(/<script type="application\/ld\+json">([^<]+)<\/script>/g)]
  expect(scripts, url).toHaveLength(1)
  const data = JSON.parse(scripts[0][1])
  expect(data['@context']).toBe('https://schema.org')
  const [page, breadcrumbs] = data['@graph']
  expect(page).toMatchObject({
    '@type': chapter ? 'Article' : path === '/' ? 'WebSite' : 'WebPage',
    url,
    inLanguage: prefix === 'zh' ? 'zh-CN' : prefix,
    description: decodeHtml(og.description),
  })
  if (path === '/') {
    expect(page.about).toMatchObject({ '@type': 'VideoGame', name: 'CLANNAD', author: { name: 'Key' } })
  } else {
    expect(page.isPartOf.url).toBe(origin)
    expect(breadcrumbs['@type']).toBe('BreadcrumbList')
    const items: { item: string }[] = breadcrumbs.itemListElement
    expect(new Set(items.map((crumb) => crumb.item)).size, url).toBe(items.length)
    expect(items[0].item).toBe(origin + '/' + prefix + '/')
    expect(items.at(-1)?.item).toBe(url)
    if (chapter) {
      expect(page.mainEntityOfPage).toBe(url)
      expect(items[1].item).toBe(origin + '/' + prefix + '/guide/intro')
      if (path.startsWith('/guide/public/')) expect(items[2].item).toBe(origin + '/' + prefix + '/guide/public/apr-14')
    }
  }
  return descriptions[0][1]
}

function chapterReading(html: string) {
  const reading = html.match(/<details class="chapter-reading [\s\S]*?<\/details>/)?.[0]
  if (!reading) throw new Error('Missing chapter reading section')
  expect(reading).not.toMatch(unresolvedMarkup)
  return reading
}

function decodeHtml(text: string) {
  const entities = { amp: '&', lt: '<', gt: '>', quot: '"', '#x27': "'", '#x2F': '/' }
  return text.replace(/&(amp|lt|gt|quot|#x27|#x2F);/g, (_, key: keyof typeof entities) => entities[key])
}

function markdownLinks(markdown: string) {
  return [...markdown.matchAll(/\]\((https:\/\/[^)]+)\)/g)].map((match) => match[1])
}

async function expectRedirect(
  request: APIRequestContext,
  pathname: string,
  target: string,
  headers?: Record<string, string>,
) {
  const response = await request.get(pathname, { maxRedirects: 0, headers })
  expect(response.status(), pathname).toBe(307)
  expect(response.headers()['location'], pathname).toBe(target)
  expect(response.headers()['vary'] ?? '', pathname).toMatch(/Cookie, Accept-Language/i)
  expect(response.headers()['cache-control'], pathname).toBe('private, no-store')
}

test('robots and discovery documents advertise every localized page and export', async ({ request }) => {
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
  const html = await get(request, '/en/')
  const assets = [
    [html.match(/(?:src|href)="(\/assets\/[^"]+\.js)"/)?.[1], /javascript/],
    [html.match(/href="(\/assets\/[^"]+\.css)"/)?.[1], /^text\/css\b/],
  ] as const
  const paths = [
    '/en/',
    '/en/guide/intro',
    '/en/guide-markdown/public/apr-14',
    '/llms.txt',
    '/sitemap.xml',
    '/manifest.webmanifest',
    '/sw.js',
  ]
  for (const [path, type] of assets) {
    expect(path, String(type)).toBeTruthy()
    const asset = await request.get(path!, { maxRedirects: 0 })
    expect(asset.status(), path).toBe(200)
    expect(asset.headers()['content-type'], path).toMatch(type)
    expect(asset.headers()['cache-control'], path).toBe('public, max-age=31536000, immutable')
    paths.push(path!)
  }
  for (const ua of ['ClaudeBot/1.0', 'Claude-User/1.0', 'anthropic-ai', 'Claude-Code/1.0']) {
    expect(await get(request, '/robots.txt', { 'user-agent': ua }, 'text')).toBe(expectedRobots)
    for (const path of paths) {
      const blocked = await request.get(path, { maxRedirects: 0, headers: { 'user-agent': ua } })
      expect(blocked.status(), ua + ' ' + path).toBe(403)
      expect(await blocked.text()).toBe('Forbidden')
      expect(blocked.headers()['content-signal'], ua + ' ' + path).toBe('search=no, ai-input=no, ai-train=no')
      expect(blocked.headers()['x-robots-tag'], ua + ' ' + path).toBe('noindex, noai, noimageai')
    }
  }
  const [sitemap, llms] = await Promise.all([
    get(request, '/sitemap.xml', undefined, 'xml'),
    get(request, '/llms.txt', undefined, 'text'),
  ])
  const entries = [...sitemap.matchAll(/<url>([\s\S]*?)<\/url>/g)].map((match) => match[1])
  const pageUrls = prefixes.flatMap((prefix) => pagePaths.map((path) => origin + '/' + prefix + path))
  expect(chapterIds.length).toBe(24)
  const locations = entries.map((entry) => entry.match(/<loc>([^<]+)<\/loc>/)?.[1] ?? '')
  expect([...locations].sort()).toEqual([...pageUrls].sort())
  expect(sitemap).toMatch(/xmlns:xhtml="http:\/\/www.w3.org\/1999\/xhtml"/)
  expect(sitemap).not.toMatch(/\?node=|https:\/\/clannad\.moe\/(?:about|guide)(?:[/<]|$)/)
  for (const [index, entry] of entries.entries()) {
    const { pathname } = new URL(locations[index])
    const alternates = [...entry.matchAll(/<xhtml:link rel="alternate" hreflang="([^"]+)" href="([^"]+)"/g)]
    expect(
      alternates.map((match) => match.slice(1)),
      pathname,
    ).toEqual(expectedAlternates(pathname.slice(3)))
  }
  expect(llms.split('## ')[0]).toContain('spoilers')
  expect(llms.split('## ')[0]).toContain('CC BY-NC-SA 4.0')
  expect(llms.split('## ')[0]).toMatch(
    /Separate access policy: .*Anthropic, PBC, Claude models, and Claude Code\..*workspace tools/,
  )
  expect(llms).toContain('The Introduction and other editorial pages are HTML-only.')
  expect(markdownLinks(llms).sort(), 'llms.txt link set').toEqual([...pageUrls, ...exportUrls].sort())

  expect(await get(request, '/sitemap.xml', conflicting, 'xml')).toBe(sitemap)
  expect(await get(request, '/llms.txt', conflicting, 'text')).toBe(llms)
})

function checkEditorialShell(html: string, prefix: string, section: string) {
  const path = '/' + prefix
  expect(html).toContain('<html lang="' + (prefix === 'zh' ? 'zh-CN' : prefix) + '">')
  expect(html.match(/<h1\b/g)?.length, path + section + ' single page heading').toBe(1)
  expect(html, path + section + ' site shell').toMatch(/class="site-shell /)
  expect(html, path + section + ' guide workspace').not.toMatch(/class="chart-shell /)
  const footers = html.match(/<footer\b[^>]*>[\s\S]*?<\/footer>/g) ?? []
  expect(footers.length).toBe(1)
  const footer = footers[0]!
  expect(footer).not.toMatch(/href="\/[^/]+\/(guide\/intro|timeline|staff|buy|about)"/)
  expect(footer).toContain('href="https://github.com/KagamiChan/clannad.moe">GitHub</a>')
  expect(footer).toContain(
    'rel="license" href="https://creativecommons.org/licenses/by-nc-sa/4.0/">CC BY-NC-SA 4.0</a>',
  )
  expect(footer).toContain('href="https://github.com/KagamiChan/clannad.moe/blob/master/LICENSE-CONTENT.md"')
  const sha = footer.match(/\/commit\/([a-f0-9]{40})"/i)?.[1]
  if (!sha) throw new Error('Missing sha in footer')
  expect(footer).toMatch(new RegExp('<code[^>]*>' + sha.slice(0, 7) + '</code>'))
  const stamp = footer.match(/<time[^>]*datetime="([^"]+)"[^>]*>([^<]+)<\/time>/i)
  if (!stamp) throw new Error('Missing stamp in footer')
  const utc = new Date(stamp[1]!).toISOString()
  expect(stamp[2]).toBe(utc.slice(0, 10) + ' ' + utc.slice(11, 16) + ' UTC')
  const guideLinks = html.split('href="' + path + '/guide/intro"').length - 1
  expect(guideLinks, path + section + ' guide links').toBe(section === '/' || section === '/buy' ? 2 : 1)
  expect(html, path + section + ' zero Google Fonts links').not.toMatch(/fonts\.googleapis\.com|fonts\.gstatic\.com/i)
  expect(html, path + section + ' self-hosted IBM Plex Sans CSS').toMatch(/href="[^"]*plex-sans[^"]*\.css"/)
  if (prefix === 'zh') {
    expect(html, path + section + ' self-hosted IBM Plex Sans SC CSS').toMatch(/href="[^"]*plex-sc[^"]*\.css"/)
    expect(html, path + section + ' must not load JP font CSS').not.toMatch(/href="[^"]*plex-jp[^"]*\.css"/)
    const withoutNoscript = html.replace(/<noscript\b[^>]*>[\s\S]*?<\/noscript>/gi, '')
    expect(
      withoutNoscript,
      path + section + ' must not emit render-blocking SC font stylesheet outside <noscript>',
    ).not.toMatch(
      /<link\b[^>]*rel="stylesheet"[^>]*plex-sc[^"]*\.css|<link\b[^>]*plex-sc[^"]*\.css[^>]*rel="stylesheet"/i,
    )
    expect(html, path + section + ' must emit <noscript> fallback for SC font CSS').toMatch(
      /<noscript\b[^>]*>\s*<link\b[^>]*rel="stylesheet"[^>]*plex-sc[^"]*\.css/i,
    )
  } else if (prefix === 'ja') {
    expect(html, path + section + ' self-hosted IBM Plex Sans JP CSS').toMatch(/href="[^"]*plex-jp[^"]*\.css"/)
    expect(html, path + section + ' must not load SC font CSS').not.toMatch(/href="[^"]*plex-sc[^"]*\.css"/)
    const withoutNoscript = html.replace(/<noscript\b[^>]*>[\s\S]*?<\/noscript>/gi, '')
    expect(
      withoutNoscript,
      path + section + ' must not emit render-blocking JP font stylesheet outside <noscript>',
    ).not.toMatch(
      /<link\b[^>]*rel="stylesheet"[^>]*plex-jp[^"]*\.css|<link\b[^>]*plex-jp[^"]*\.css[^>]*rel="stylesheet"/i,
    )
    expect(html, path + section + ' must emit <noscript> fallback for JP font CSS').toMatch(
      /<noscript\b[^>]*>\s*<link\b[^>]*rel="stylesheet"[^>]*plex-jp[^"]*\.css/i,
    )
  } else {
    expect(html, path + section + ' English must not load CJK font CSS').not.toMatch(
      /href="[^"]*plex-(sc|jp)[^"]*\.css"/,
    )
  }
  if (section === '/') {
    expect(html).toMatch(/class="home-hero-backdrop /)
    expect(html, path + '/ timeline entry link').toContain('href="' + path + '/timeline"')
    expect(html, path + '/ buy entry link').toContain('href="' + path + '/buy"')
  }
  expect(html).toContain('href="' + path + '/staff"')
  if (section === '/staff') {
    for (const id of ['game', 'tv-anime', 'film', 'side-stories', 'tomoyo-after', 'audio-manga']) {
      expect(html).toContain('href="#' + id + '"')
      expect(html).toContain('id="' + id + '"')
    }
  }
  if (section === '/timeline') {
    expect(html).toContain('href="https://game.watch.impress.co.jp/docs/news/560524.html"')
    expect(html).toMatch(/href="https:\/\/www\.prot\.co\.jp\/switch\/clannad\/"/)
  }
  if (section === '/buy') {
    expect(html).toContain('href="https://play.google.com/store/apps/details?id=jp.co.prot.clannad"')
    expect(html).toMatch(/href="https:\/\/store\.steampowered\.com\/app\/324160\/CLANNAD\/"/)
    expect(html).toMatch(/href="https:\/\/www\.prot\.co\.jp\/ps4\/clannad\/"/)
    if (prefix === 'en') {
      expect(html).toMatch(/href="https:\/\/www\.nintendo\.com\/us\/store\/products\/clannad-switch\/"/)
    } else {
      expect(html).toMatch(/href="https:\/\/store-jp\.nintendo\.com\/item\/software\/D70010000016445"/)
    }
    for (const app of ['420100', '462990', '416930']) {
      expect(html).toContain('href="https://store.steampowered.com/app/' + app + '/')
    }
    expect(html).not.toMatch(/\.sav\b|RealLive v10002|G\[0\]|save import|存档|读档|セーブ/i)
  }
  if (section === '/about') {
    expect(html, path + ' rendered About emphasis').not.toMatch(/\*\*/)
    expect(html.replace(footer, '')).not.toMatch(/<aside|<code|href="(?:mailto:|http:\/\/)/)
    expect(html).not.toMatch(/<figcaption|archive-contact|<table/)
    for (const logo of ['Misc_Logo_01', 'Misc_Logo_02', 'Misc_Logo_03']) {
      expect(html).toMatch(new RegExp('<img[^>]*src="[^"]*' + logo))
    }
    expect(html).toMatch(/href="https:\/\/github\.com\/KagamiChan\/clannad\.moe"/)
  }
}

for (const path of pagePaths) {
  test('localized metadata and alternates for ' + path, async ({ request }) => {
    const descriptions = await Promise.all(
      prefixes.map(async (prefix) => {
        const pathname = '/' + prefix + path
        const editorial = !path.startsWith('/guide/')
        const html = await get(request, pathname, editorial ? conflicting : undefined)
        if (editorial) checkEditorialShell(html, prefix, path)
        const description = checkHead(html, prefix, path)
        if (path === '/guide/intro') {
          expect(html).toMatch(/<h1[^>]*>(前言|Introduction|はじめに)<\/h1>/)
          expect(html).toContain('href="/' + prefix + '/guide/public/apr-14"')
          expect(html).toContain('event-legend')
        }
        return description
      }),
    )
    expect(new Set(descriptions).size, path + ' localized descriptions').toBe(3)
  })
}

for (const prefix of prefixes) {
  test('negotiates chapter representations in ' + prefix, async ({ request }) => {
    const path = '/guide/nagisa'
    const pathname = '/' + prefix + path
    const direct = await get(request, '/' + prefix + '/guide-markdown/nagisa', undefined, 'markdown')
    expect(direct).toContain('CC BY-NC-SA 4.0')
    expect(direct).toMatch(
      /Separate access policy: .*Anthropic, PBC, Claude models, and Claude Code\..*workspace tools/,
    )
    expect(await get(request, pathname, { Accept: 'text/markdown' }, 'markdown')).toBe(direct)
    for (const Accept of ['text/html', '*/*']) checkHead(await get(request, pathname, { Accept }), prefix, path)
  })
}

test('Markdown requests respect chapter aliases and missing paths', async ({ request }) => {
  const options = { maxRedirects: 0, headers: { Accept: 'text/markdown' } }
  const redirect = await request.get('/en/guide/public' + nodeQuery, options)
  expect(redirect.status()).toBe(307)
  expect(redirect.headers().location).toBe('/en/guide/public/apr-14' + nodeQuery)
  for (const path of ['/en/guide/public/unknown', '/fr/guide/nagisa']) {
    expect((await request.get(path, options)).status()).toBe(404)
  }
})

async function checkChapterExport(request: APIRequestContext, prefix: (typeof prefixes)[number], sectionId: string) {
  const skipped: string[] = []
  const pathname = '/' + prefix + '/guide/' + sectionId
  const html = await get(request, pathname)
  const exportPath = '/' + prefix + '/guide-markdown/' + sectionId
  const reading = chapterReading(html)
  expect(reading, pathname + ' visible export link').toContain('href="' + exportPath + '"')
  const [markdown, repeat] = await Promise.all([
    get(request, exportPath, undefined, 'markdown'),
    get(request, exportPath, conflicting, 'markdown'),
  ])
  if (sectionId === 'tomoyo') {
    const labels = {
      tomoyo_0720: { zh: '剧情事件', en: 'Story Event', ja: 'ストーリーイベント' },
      tomoyo_0940: { zh: '光玉', en: 'Light Orb', ja: '光の玉' },
    }
    for (const [id, names] of Object.entries(labels)) {
      const label = names[prefix]
      expect(
        reading
          .split('id="' + id + '"')[1]
          .split('</p>')[0]
          .includes('>' + label),
        pathname + '#' + id,
      ).toBeTruthy()
      expect(markdown, exportPath + '#' + id).toContain('`' + id + '` · ' + label + ' · ')
    }
  }
  if (sectionId === 'after-story' && prefix === 'en') {
    expect(decodeHtml(reading)).toMatch(/Ushio Ending/)
    expect(reading).toMatch(/#after_story_1750">Ushio<\/a>/)
    expect(markdown).toMatch(/Ushio Ending/)
  }
  const section = sections.get(sectionId)!
  const messages = JSON.parse(
    readFileSync('packages/web/messages/' + (prefix === 'zh' ? 'zh-CN' : prefix) + '.json', 'utf8'),
  )
  const htmlCards = new Map(
    reading
      .split('<li id="')
      .slice(1)
      .map((card) => [card.split('"')[0], card]),
  )
  const exports = new Map(
    markdown
      .split('\n## ')
      .slice(1)
      .map((card) => [card.split('<a id="')[1].split('"')[0], card]),
  )
  const problems: string[] = []
  for (const node of section.nodes) {
    const htmlCard = htmlCards.get(node.id)
    const card = exports.get(node.id)
    if (node.visibility === 'hidden') continue
    if (!htmlCard || !card) {
      problems.push(node.id + ' missing')
      continue
    }
    const badge = node.includesSkipped
      ? messages.ui_includes_skipped
      : node.skippedOnly || node.routeBadges.some((b) => b.effect === 'untrigger')
        ? messages.ui_untrigger
        : undefined
    if (badge) skipped.push(prefix + '/' + node.id)
    for (const title of [htmlCard.split('</h2>')[0], card.split('<a id=')[0]]) {
      for (const label of [messages.ui_includes_skipped, messages.ui_untrigger]) {
        if (title.trimEnd().endsWith(' · ' + label) !== (badge === label)) problems.push(node.id + ' badge')
      }
    }
    const heading = '**' + messages.ui_skip_heading + '**'
    if (htmlCard.includes('data-group="skip"') !== !!badge || card.includes(heading) !== !!badge)
      problems.push(node.id + ' causes')
    if (badge) {
      const rows =
        card
          .split(heading)[1]
          ?.split('\n**')[0]
          .split('\n')
          .filter((line) => line.startsWith('- ')) ?? []
      const labels = rows.map((row) => row.replace(/\]\([^)]+\)/g, ']'))
      if (!rows.length || new Set(labels).size !== rows.length || rows.some((row) => markdownLinks(row).length !== 2))
        problems.push(node.id + ' skip paths')
    }
    if (node.conditionRef && live.has(node.conditionRef.nodeId)) {
      if (
        !htmlCard.includes(messages.ui_historical_menu_title) ||
        !card.includes('**' + messages.ui_historical_menu_title)
      )
        problems.push(node.id + ' history')
    }
  }
  expect(problems, pathname).toEqual([])
  expect(markdown).not.toMatch(/\\!(?!\\\[)/)
  expect(markdown, exportPath + ' deterministic response').toBe(repeat)
  expect(markdown, exportPath).not.toMatch(unresolvedMarkup)
  expect(markdown).toMatch(/2008 KamiKey\/KeyFC.*Lean 4.*Steam build 6751983/)
  expect(markdown, exportPath).toContain('- sectionId: `' + sectionId + '`')
  expect(markdown, exportPath).toContain('- Locale: `' + (prefix === 'zh' ? 'zh-CN' : prefix) + '`')
  expect(markdown, exportPath + ' canonical source').toContain('- Canonical source: `' + origin + pathname + '`')
  const warnings = { zh: '剧透警告', en: 'Spoiler warning', ja: 'ネタバレ注意' }
  expect(markdown.split('\n')[2].startsWith('> ' + warnings[prefix]), exportPath).toBeTruthy()
  expect(markdown).not.toMatch(/\]\([^)]*\/(zh|en|ja)\/guide\//)
  for (const [id, question, answer] of [
    ['fuuko_0850', 'fuuko_0820', 'fuuko_0830'],
    ['misae_0060', 'misae_0020', 'misae_0030'],
    ['yukine_0160', 'yukine_0130', 'yukine_0140'],
  ]) {
    if (!id.startsWith(sectionId + '_')) continue
    const card = markdown.split('`' + id + '` · ')[1].split('\n## ')[0]
    expect(card, id).toContain(exportPath + '#' + question + ') → [')
    expect(card, id).toContain(exportPath + '#' + answer + ')')
  }

  const ids = [...reading.matchAll(/<li id="([^"]+)"/g)].map((match) => match[1])
  const targets = [...markdown.matchAll(/<a id="([^"]+)"><\/a>/g)].map((match) => match[1])
  expect(targets, exportPath + ' Markdown anchor coverage').toEqual(ids)
  const nodes = [...markdown.matchAll(/^`([a-z0-9_]+)` · [^\n]+$/gm)].map((match) => match[1])
  expect(ids.length).toBeGreaterThan(0)
  expect(new Set(ids).size, pathname + ' anchor uniqueness').toBe(ids.length)
  expect(nodes, pathname + ' Markdown node coverage and order').toEqual(ids)
  return { exportPath, targets, skipped, links: markdownLinks(markdown) }
}

test('chapter exports match SSR order and resolve every Markdown link and skipped choice', async ({ request }) => {
  test.slow()
  const anchors = new Map<string, Set<string>>()
  const chapterLinks = new Set<string>()
  const skipped = new Set<string>()
  for (const sectionId of chapterIds) {
    await test.step(sectionId, async () => {
      const chapters = await Promise.all(prefixes.map((prefix) => checkChapterExport(request, prefix, sectionId)))
      for (const chapter of chapters) {
        anchors.set(chapter.exportPath, new Set(chapter.targets))
        for (const link of chapter.links) chapterLinks.add(link)
        for (const id of chapter.skipped) skipped.add(id)
      }
    })
  }
  expect(skipped.size, 'All skipped answers are qualified in every locale').toBe(119 * prefixes.length)
  const broken = [...chapterLinks].filter((link) => {
    const target = new URL(link)
    const ids = anchors.get(target.pathname)
    return target.origin !== origin || !ids || (target.hash && !ids.has(decodeURIComponent(target.hash.slice(1))))
  })
  expect(broken, 'Unresolved Markdown links').toEqual([])
})

for (const prefix of prefixes) {
  test('valid 1200 × 630 PNG social cards for ' + prefix, async ({ request }) => {
    for (const route of ['/home', '/about', '/guide/public/apr-20']) {
      const path = '/' + prefix + '/og' + route + '.png'
      const response = await request.get(path, { maxRedirects: 0 })
      expect(response.status(), path).toBe(200)
      expect(response.headers()['content-type'], path).toBe('image/png')
      expect(response.headers()['cache-control'], path).toBe('public, max-age=86400, s-maxage=604800')
      const png = await response.body()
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
    }
  })
}
test('unknown social cards return 404', async ({ request }) => {
  for (const path of ['/en/og/unknown.png?title=Hello', '/ja/og/guide/public.png', '/fr/og/home.png']) {
    const response = await request.get(path, { maxRedirects: 0 })
    expect(response.status(), path).toBe(404)
  }
})

test('social cards redirect query strings to canonical pathname and serve repeated PNG hits from cache', async ({
  request,
}) => {
  for (const query of ['?cachebust=1', '?cachebust=2&foo=bar']) {
    const redirect = await request.get('/zh/og/home.png' + query, { maxRedirects: 0 })
    expect(redirect.status(), query).toBe(308)
    expect(redirect.headers()['location'], query).toBe('/zh/og/home.png')
    expect(redirect.headers()['cache-control'], query).toBe('public, max-age=86400, s-maxage=604800')
  }

  const first = await request.get('/zh/og/home.png', { maxRedirects: 0 })
  const second = await request.get('/zh/og/home.png', { maxRedirects: 0 })
  for (const response of [first, second]) {
    expect(response.status()).toBe(200)
    expect(response.headers()['content-type']).toBe('image/png')
    expect(response.headers()['cache-control']).toBe('public, max-age=86400, s-maxage=604800')
  }
  const firstPng = await first.body()
  const secondPng = await second.body()
  expect(firstPng.toString('hex', 0, 8)).toBe('89504e470d0a1a0a')
  expect(secondPng.equals(firstPng)).toBe(true)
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
  expect(manifest).toBeTruthy()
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
    choice: '心跳☆高中',
    condition: '完全进入琴美线',
    variant: '最后就交给智代',
    headline: '4月20日',
  },
  {
    prefix: 'en',
    lang: 'en',
    cookie: 'ja',
    accepted: 'zh-CN',
    choice: 'Heartbeat ☆ High School',
    condition: 'Committed to Kotomi’s route',
    variant: 'Give Tomoyo the last shot',
    headline: 'April 20',
  },
  {
    prefix: 'ja',
    lang: 'ja',
    cookie: 'zh-CN',
    accepted: 'en',
    choice: 'ときめき☆ハイスクール',
    condition: 'ことみルート確定',
    variant: '最後は智代に',
    headline: '4月20日',
  },
]) {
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
  expect(node, 'Requested node heading').toMatch(/心跳☆高中/)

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

test('immutable client module and split self-hosted fonts are served', async ({ request }) => {
  const prologue = await get(request, '/zh/guide/public/apr-14')
  const scriptPath = prologue.match(/src="([^"]+\.js)"/)?.[1]
  if (!scriptPath) throw new Error('SSR HTML did not reference a client module')
  const asset = await request.get(scriptPath)
  await expect(asset).toBeOK()
  expect(asset.headers()['content-type'] ?? '').toMatch(/javascript/)
  expect(asset.headers()['cache-control'] ?? '').toMatch(/\bimmutable\b/)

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

test('SSR starts without browser progress', async ({ request }) => {
  const ssr = await get(request, '/en/guide/after-story')
  expect(ssr.includes('data-node="after_story_0460"'), 'SSR renders the orb condition').toBeTruthy()
  expect(!ssr.includes('data-met="true"'), 'SSR starts without browser progress').toBeTruthy()
})

test('SSR deep links keep reading markup and serialize only the relevant node index entries', async ({ request }) => {
  const deepLinkHtml = await get(request, '/en/guide/nagisa?node=nagisa_0010')
  expect(chapterReading(deepLinkHtml)).toContain('id="nagisa_0010"')
  const deepLinkScripts = [...deepLinkHtml.matchAll(/<script\b[^>]*>([\s\S]*?)<\/script>/g)].map((m) => m[1]).join('\n')
  expect(deepLinkScripts).toContain('nagisa_0010')
  expect(deepLinkScripts).not.toContain('after_story_1750')
  expect(deepLinkScripts).not.toContain('kotomi_0010')
})
