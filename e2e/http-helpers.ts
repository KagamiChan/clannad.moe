import { expect, type APIRequestContext } from '@playwright/test'
import { boundMenus } from '@clannad/core/menu-table'
import { loadGuide } from '../scripts/planner/guide-loader.ts'

export const { sections, menuTable, catalogs, chunkValues } = loadGuide()

export const origin = 'https://clannad.moe'
export const signal = 'search=yes, ai-input=yes, ai-train=yes'
export const chapterIds = [...sections.keys()]
const menus = boundMenus(menuTable)
export const live = new Set(menus.filter((menu) => menu.role === 'live-choice').map((menu) => menu.parentId))
const languageTags = { zh: 'zh-Hans', en: 'en', ja: 'ja', 'x-default': 'zh-Hans' }
export const prefixes = ['zh', 'en', 'ja'] as const
export const pagePaths = [
  '/',
  '/about',
  '/buy',
  '/timeline',
  '/staff',
  '/guide/intro',
  ...chapterIds.map((id) => '/guide/' + id),
]
export const unresolvedMarkup = /\{(?:\d+|route)\}|(?:<|&lt;)\/?(?:red|blue)(?:>|&gt;)/
const types = {
  html: /^text\/html(?:;|$)/i,
  xml: /^application\/xml; charset=utf-8$/i,
  markdown: /^text\/markdown; charset=utf-8$/i,
  text: /^text\/plain; charset=utf-8$/i,
}

export const pageUrls = prefixes.flatMap((prefix) => pagePaths.map((path) => origin + '/' + prefix + path))
export const exportUrls = prefixes.flatMap((prefix) =>
  chapterIds.map((id) => origin + '/' + prefix + '/guide-markdown/' + id),
)
export const conflicting = { Cookie: 'clannad:lang=ja', 'Accept-Language': 'en-US' }
export const nodeQuery = '?node=apr20_0360'

export async function get(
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

export function expectedAlternates(path: string) {
  return Object.entries(languageTags).map(([prefix, hreflang]) => [
    prefix === 'x-default' ? prefix : hreflang,
    origin + '/' + (prefix === 'x-default' ? 'zh' : prefix) + path,
  ])
}

export function checkHead(html: string, prefix: (typeof prefixes)[number], path: string) {
  const head = html.split('</head>')[0]
  const url = origin + '/' + prefix + path
  expect([...head.matchAll(/<link rel="canonical" href="([^"]+)"/g)].map((match) => match[1])).toEqual([url])
  const titles = [...head.matchAll(/<title>([^<]+)<\/title>/g)]
  expect(titles.length, url + ' title').toBe(1)
  const sep = prefix === 'ja' ? '・' : ' · '
  if (path === '/') expect(titles[0][1]).toBe('CLANNAD.MOE' + sep + catalogs[prefix].editorial.home.cardSubtitle)
  else expect(titles[0][1].endsWith(sep + 'CLANNAD.MOE'), url + ' title').toBe(true)
  if (path === '/buy') {
    const buy = { zh: '购买 CLANNAD', en: 'Buy CLANNAD', ja: 'CLANNAD を購入' }[prefix]
    expect(titles[0][1], url).toBe(buy + sep + 'CLANNAD.MOE')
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
    const items: { name: string; item: string }[] = breadcrumbs.itemListElement
    expect(new Set(items.map((crumb) => crumb.item)).size, url).toBe(items.length)
    for (const crumb of items) expect(crumb.name, url).toMatch(/\S/)
    expect(items[0].item).toBe(origin + '/' + prefix + '/')
    expect(items.at(-1)?.item).toBe(url)
    if (chapter) {
      expect(page.mainEntityOfPage).toBe(url)
      expect(items[1].item).toBe(origin + '/' + prefix + '/guide/intro')
      if (path.startsWith('/guide/public/')) expect(items[2].item).toBe(origin + '/' + prefix + '/guide/public/apr-14')
      const section = sections.get(path.slice('/guide/'.length))!
      const routeName = chunkValues(prefix, 'core')['route.' + section.route + '.label']
      expect(routeName, url + ' route label').toMatch(/\S/)
      expect(
        items.slice(2).some((crumb) => crumb.name.includes(routeName)),
        url + ' breadcrumb route context',
      ).toBe(true)
    }
  }
  return descriptions[0][1]
}

export function chapterReading(html: string) {
  const reading = html.match(/<details class="chapter-reading [\s\S]*?<\/details>/)?.[0]
  if (!reading) throw new Error('Missing chapter reading section')
  expect(reading).not.toMatch(unresolvedMarkup)
  return reading
}

export function decodeHtml(text: string) {
  const entities = { amp: '&', lt: '<', gt: '>', quot: '"', '#x27': "'", '#x2F': '/' }
  return text.replace(/&(amp|lt|gt|quot|#x27|#x2F);/g, (_, key: keyof typeof entities) => entities[key])
}

export function markdownLinks(markdown: string) {
  return [...markdown.matchAll(/\]\((https:\/\/[^)]+)\)/g)].map((match) => match[1])
}

export async function expectRedirect(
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

export async function entryAssets(request: APIRequestContext) {
  const html = await get(request, '/en/')
  const jsPath = html.match(/(?:src|href)="(\/assets\/[^"]+\.js)"/)?.[1]
  if (!jsPath) throw new Error('Missing entry JS asset in /en/ HTML')
  const cssPath = html.match(/href="(\/assets\/[^"]+\.css)"/)?.[1]
  if (!cssPath) throw new Error('Missing entry CSS asset in /en/ HTML')
  return [
    [jsPath, /javascript/],
    [cssPath, /^text\/css\b/],
  ] as const
}
