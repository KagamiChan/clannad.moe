import { test, expect } from '@playwright/test'
import {
  chapterIds,
  checkHead,
  conflicting,
  expectedAlternates,
  exportUrls,
  get,
  markdownLinks,
  pagePaths,
  pageUrls,
  prefixes,
} from './http-helpers.ts'

test('sitemap.xml advertises every localized page with hreflang alternates', async ({ request }) => {
  const [sitemap, repeat] = await Promise.all([
    get(request, '/sitemap.xml', undefined, 'xml'),
    get(request, '/sitemap.xml', conflicting, 'xml'),
  ])
  const entries = [...sitemap.matchAll(/<url>([\s\S]*?)<\/url>/g)].map((match) => match[1])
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
  expect(repeat).toBe(sitemap)
})

test('llms.txt documents policies and links every page and Markdown export', async ({ request }) => {
  const [llms, repeat] = await Promise.all([
    get(request, '/llms.txt', undefined, 'text'),
    get(request, '/llms.txt', conflicting, 'text'),
  ])
  expect(llms.split('## ')[0]).toContain('spoilers')
  expect(llms.split('## ')[0]).toContain('CC BY-NC-SA 4.0')
  expect(llms.split('## ')[0]).toMatch(
    /Separate access policy: .*Anthropic, PBC, Claude models, and Claude Code\..*workspace tools/,
  )
  expect(llms).toContain('The Introduction and other editorial pages are HTML-only.')
  expect(markdownLinks(llms).sort(), 'llms.txt link set').toEqual([...pageUrls, ...exportUrls].sort())
  expect(repeat).toBe(llms)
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
  } else if (prefix === 'ja') {
    expect(html, path + section + ' self-hosted IBM Plex Sans JP CSS').toMatch(/href="[^"]*plex-jp[^"]*\.css"/)
    expect(html, path + section + ' must not load SC font CSS').not.toMatch(/href="[^"]*plex-sc[^"]*\.css"/)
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
