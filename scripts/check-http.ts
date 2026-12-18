#!/usr/bin/env node
// Raw HTTP checks against the real local Workers runtime.
//
//   pnpm build
//   node scripts/check-http.ts [base-url]
//
// Without a base URL this starts the built app in workerd through Vite preview.
import assert from 'node:assert/strict'
import { crc32, inflateSync } from 'node:zlib'
import manifest from '../data/manifest.json' with { type: 'json' }
import { startLocalWorker } from './local-worker.ts'
import type { LocalWorker } from './local-worker.ts'

let baseUrl = process.argv[2] || ''
let worker: LocalWorker | undefined

const origin = 'https://clannad.moe'
const chapterIds = manifest.routes.flatMap(route => route.sections.map(section => section.sectionId))
const languageTags = { zh: 'zh-Hans', en: 'en', ja: 'ja', 'x-default': 'zh-Hans' }
const prefixes = ['zh', 'en', 'ja'] as const
const pagePaths = ['/', '/about', '/buy', '/timeline', '/staff', '/guide/intro', ...chapterIds.map(id => '/guide/' + id)]
const unresolvedMarkup = /\{(?:\d+|route)\}|(?:<|&lt;)\/?(?:red|blue)(?:>|&gt;)/
const types = {
  html: /^text\/html(?:;|$)/i,
  xml: /^application\/xml; charset=utf-8$/i,
  markdown: /^text\/markdown; charset=utf-8$/i,
  text: /^text\/plain; charset=utf-8$/i,
}

async function get(pathname: string, headers?: HeadersInit, type: keyof typeof types = 'html') {
  const response = await fetch(baseUrl + pathname, { redirect: 'manual', headers })
  assert.equal(response.status, 200, pathname)
  assert.match(response.headers.get('content-type') ?? '', types[type], pathname)
  assert.doesNotMatch(response.headers.get('x-robots-tag') ?? '', /noindex|none/i, pathname)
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
  assert.deepEqual([...head.matchAll(/<link rel="canonical" href="([^"]+)"/g)].map(match => match[1]), [url])
  const titles = [...head.matchAll(/<title>([^<]+)<\/title>/g)]
  assert.equal(titles.length, 1, url + ' title')
  if (path === '/') assert.equal(titles[0][1], 'CLANNAD.MOE')
  else assert.match(titles[0][1], / · CLANNAD\.MOE$/)
  if (path === '/buy') {
    const buy = { zh: '购买 CLANNAD', en: 'Buy CLANNAD', ja: 'CLANNAD を購入' }[prefix]
    assert.equal(titles[0][1], buy + ' · CLANNAD.MOE', url)
  } else if (!path.startsWith('/guide/')) {
    assert.equal(titles[0][1].match(/CLANNAD/g)?.length, 1, url + ' single brand in title')
  }
  const descriptions = [...head.matchAll(/<meta name="description" content="([^"]+)"/g)]
  assert.equal(descriptions.length, 1, url + ' description')
  const og = Object.fromEntries([...head.matchAll(/<meta property="og:([^"]+)" content="([^"]+)"/g)]
    .map(match => [match[1], match[2]]))
  assert.deepEqual(og, {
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
  }, url + ' OpenGraph metadata')
  const twitter = Object.fromEntries([...head.matchAll(/<meta name="twitter:([^"]+)" content="([^"]+)"/g)]
    .map(match => [match[1], match[2]]))
  assert.deepEqual(twitter, {
    card: 'summary_large_image', title: og.title, description: og.description,
    image: og.image, 'image:alt': titles[0][1],
  }, url + ' Twitter card')
  assert.match(head, /<link rel="manifest" href="\/manifest\.webmanifest"/, url)
  assert.match(head, /<link rel="icon" href="\/favicon\.ico" sizes="32x32"/, url)
  assert.match(head, /<link rel="icon" type="image\/svg\+xml" href="\/favicon\.svg"/, url)
  assert.match(head, /<link rel="apple-touch-icon" sizes="180x180" href="\/apple-touch-icon\.png"/, url)
  assert.match(head, /<meta name="theme-color" content="#fbfcfa"/, url)
  assert.doesNotMatch(head, /<meta\b[^>]*(?:robots|googlebot)[^>]*(?:noindex|none)/i, url)
  const alternates = [...head.matchAll(/<link rel="alternate" hrefLang="([^"]+)" href="([^"]+)"/gi)]
  assert.deepEqual(alternates.map(match => match.slice(1)), expectedAlternates(path), url + ' alternates')
  return descriptions[0][1]
}

async function checkSocialCards() {
  const paths = prefixes.flatMap(prefix => pagePaths.map(path =>
    '/' + prefix + '/og' + (path === '/' ? '/home' : path) + '.png'))
  for (const path of paths) {
    const response = await fetch(baseUrl + path, { redirect: 'manual' })
    assert.equal(response.status, 200, path)
    assert.equal(response.headers.get('content-type'), 'image/png', path)
    assert.equal(response.headers.get('cache-control'), 'public, max-age=86400, s-maxage=604800', path)
    const png = Buffer.from(await response.arrayBuffer())
    assert.equal(png.toString('hex', 0, 8), '89504e470d0a1a0a', path)
    assert.equal(png.toString('ascii', 12, 16), 'IHDR', path)
    assert.equal(png.readUInt32BE(16), 1200, path)
    assert.equal(png.readUInt32BE(20), 630, path)
    const idat = png.indexOf('IDAT')
    assert.ok(idat > 0, path)
    const end = idat + 4 + png.readUInt32BE(idat - 4)
    assert.equal(crc32(png.subarray(idat, end)), png.readUInt32BE(end), path + ' image checksum')
    assert.equal(inflateSync(png.subarray(idat + 4, end)).length, (1200 * 4 + 1) * 630, path + ' RGBA scanlines')
    assert.ok(png.length < 60 * 1024, path + ' stays under 60 KiB')
  }
  for (const path of ['/en/og/unknown.png?title=Hello', '/ja/og/guide/public.png', '/fr/og/home.png']) {
    const response = await fetch(baseUrl + path, { redirect: 'manual' })
    assert.equal(response.status, 404, path)
  }
}

async function checkPwa() {
  const robots = await get('/robots.txt', undefined, 'text')
  assert.equal(robots, 'User-agent: *\nAllow: /\nSitemap: ' + origin + '/sitemap.xml\n')
  assert.match(await get('/offline.html'), /You’re offline/)

  const manifest = await fetch(baseUrl + '/manifest.webmanifest', { redirect: 'manual' })
  assert.equal(manifest.status, 200)
  assert.match(manifest.headers.get('content-type') ?? '', /^application\/manifest\+json\b/)
  const pwa = await manifest.json()
  assert.equal(pwa.name, 'CLANNAD.MOE')
  assert.equal(pwa.short_name, 'CLANNAD.MOE')
  assert.equal(pwa.display, 'standalone')
  assert.equal(pwa.start_url, '/')
  assert.equal(pwa.scope, '/')
  assert.equal(pwa.theme_color, '#fbfcfa')
  assert.equal(pwa.background_color, '#fbfcfa')
  const icons = [
    { src: '/icon-192.png', sizes: '192x192', type: 'image/png', purpose: 'any' },
    { src: '/icon-512.png', sizes: '512x512', type: 'image/png', purpose: 'any' },
    { src: '/icon-maskable-192.png', sizes: '192x192', type: 'image/png', purpose: 'maskable' },
    { src: '/icon-maskable-512.png', sizes: '512x512', type: 'image/png', purpose: 'maskable' },
  ]
  assert.deepEqual(pwa.icons, icons)
  for (const { src, sizes } of [...icons, { src: '/apple-touch-icon.png', sizes: '180x180' }]) {
    const response = await fetch(baseUrl + src)
    assert.equal(response.status, 200, src)
    assert.match(response.headers.get('content-type') ?? '', /^image\/png\b/, src)
    const png = Buffer.from(await response.arrayBuffer())
    assert.equal(png.toString('ascii', 12, 16), 'IHDR', src)
    assert.equal(png.readUInt32BE(16) + 'x' + png.readUInt32BE(20), sizes, src)
  }
  const ico = await fetch(baseUrl + '/favicon.ico')
  assert.equal(ico.status, 200)
  assert.match(ico.headers.get('content-type') ?? '', /^image\/(?:x-icon|vnd\.microsoft\.icon)(?:;|$)/i)
  const bytes = Buffer.from(await ico.arrayBuffer())
  assert.ok(bytes.length > 6)
  assert.deepEqual(bytes.subarray(0, 6), Buffer.from([0, 0, 1, 0, 2, 0]))

  const favicon = await fetch(baseUrl + '/favicon.svg')
  assert.equal(favicon.status, 200)
  assert.match(favicon.headers.get('content-type') ?? '', /^image\/svg\+xml\b/)
  assert.match(await favicon.text(), /<svg\b/)
  const worker = await fetch(baseUrl + '/sw.js', { redirect: 'manual' })
  assert.equal(worker.status, 200)
  assert.match(worker.headers.get('content-type') ?? '', /javascript/)
  assert.equal(worker.headers.get('cache-control'), 'no-cache')
  const source = await worker.text()
  assert.match(source, /^const config = \{"version":"[a-f0-9]{20}"/)
  const config = JSON.parse(source.split('\n', 1)[0].slice('const config = '.length, -1))
  const cjkSlice = /^\/assets\/IBMPlexSans(SC|JP)-.+\.woff2$/
  for (const family of ['SC', 'JP']) {
    assert.ok(config.immutable.some((asset: string) => asset.match(cjkSlice)?.[1] === family),
      'IBM Plex ' + family + ' slices stay cacheable on demand')
  }
  const latin = config.immutable.filter((asset: string) => /^\/assets\/IBMPlexSans-.+\.woff2$/.test(asset))
  assert.ok(latin.length > 0)
  for (const lang of prefixes) {
    const pack = config.guides[lang]
    assert.deepEqual(pack.pages, [...chapterIds, 'intro'].map(id => '/' + lang + '/guide/' + id))
    assert.deepEqual(pack.markdown, chapterIds.map(id => '/' + lang + '/guide-markdown/' + id))
    assert.deepEqual(pack.assets.filter((asset: string) => /guide-search-/.test(asset))
      .map((asset: string) => asset.match(/guide-search-(\w+)-/)?.[1]), [lang])
    assert.equal(pack.assets.filter((asset: string) => /node-index-/.test(asset)).length, 1)
    assert.ok(pack.assets.some((asset: string) => /companion-panel-/.test(asset)))
    assert.ok(pack.assets.some((asset: string) => /^\/assets\/plex-sans-/.test(asset)))
    assert.deepEqual(pack.assets.filter((asset: string) => asset.endsWith('.woff2')), latin)
    assert.deepEqual(pack.assets.filter((asset: string) => /^\/assets\/plex-(sc|jp)-/.test(asset))
      .map((asset: string) => asset.split('-')[1]), lang === 'zh' ? ['sc'] : lang === 'ja' ? ['jp'] : [])
  }
}

function chapterReading(html: string) {
  const reading = html.match(/<details class="chapter-reading [\s\S]*?<\/details>/)?.[0]
  assert.ok(reading, 'Missing chapter reading section')
  assert.doesNotMatch(reading, unresolvedMarkup)
  return reading
}

function decodeHtml(text: string) {
  const entities = { amp: '&', lt: '<', gt: '>', quot: '"', '#x27': "'", '#x2F': '/' }
  return text.replace(/&(amp|lt|gt|quot|#x27|#x2F);/g, (_, key: keyof typeof entities) => entities[key])
}

function markdownLinks(markdown: string) {
  return [...markdown.matchAll(/\]\((https:\/\/[^)]+)\)/g)].map(match => match[1])
}

async function checkDiscovery() {
  const [sitemap, llms] = await Promise.all([get('/sitemap.xml', undefined, 'xml'), get('/llms.txt', undefined, 'text')])
  const entries = [...sitemap.matchAll(/<url>([\s\S]*?)<\/url>/g)].map(match => match[1])
  const pageUrls = prefixes.flatMap(prefix => pagePaths.map(path => origin + '/' + prefix + path))
  const exportUrls = prefixes.flatMap(prefix => chapterIds.map(id => origin + '/' + prefix + '/guide-markdown/' + id))
  assert.equal(chapterIds.length, 24)
  const locations = entries.map(entry => entry.match(/<loc>([^<]+)<\/loc>/)?.[1] ?? '')
  assert.deepEqual([...locations].sort(), [...pageUrls].sort())
  assert.match(sitemap, /xmlns:xhtml="http:\/\/www.w3.org\/1999\/xhtml"/)
  assert.doesNotMatch(sitemap, /\?node=|https:\/\/clannad\.moe\/(?:about|guide)(?:[/<]|$)/)
  for (const [index, entry] of entries.entries()) {
    const { pathname } = new URL(locations[index])
    const alternates = [...entry.matchAll(/<xhtml:link rel="alternate" hreflang="([^"]+)" href="([^"]+)"/g)]
    assert.deepEqual(alternates.map(match => match.slice(1)), expectedAlternates(pathname.slice(3)), pathname)
  }
  assert.deepEqual(markdownLinks(llms).sort(), [...pageUrls, ...exportUrls].sort(), 'llms.txt link set')

  const conflicting = { Cookie: 'clannad:lang=ja', 'Accept-Language': 'en-US' }
  assert.equal(await get('/sitemap.xml', conflicting, 'xml'), sitemap)
  assert.equal(await get('/llms.txt', conflicting, 'text'), llms)

  const anchors = new Map<string, string[]>()
  const chapterLinks = new Set<string>()
  const skipped = new Set<string>()
  for (const path of pagePaths) {
    const descriptions = await Promise.all(prefixes.map(async prefix => {
      const pathname = '/' + prefix + path
      const html = await get(pathname)
      const description = checkHead(html, prefix, path)
      if (path === '/guide/intro') {
        assert.match(html, /<h1[^>]*>(前言|Introduction|はじめに)<\/h1>/)
        assert.ok(html.includes('href="/' + prefix + '/guide/public/apr-14"'))
        assert.ok(html.includes('event-legend'))
      } else if (path.startsWith('/guide/')) {
        const sectionId = path.slice('/guide/'.length)
        const exportPath = '/' + prefix + '/guide-markdown/' + sectionId
        const reading = chapterReading(html)
        assert.ok(reading.includes('href="' + exportPath + '"'), pathname + ' visible export link')
        const [markdown, repeat] = await Promise.all([
          get(exportPath, undefined, 'markdown'), get(exportPath, conflicting, 'markdown'),
        ])
        if (sectionId === 'tomoyo') {
          const labels = {
            tomoyo_0720: { zh: '剧情事件', en: 'Story Event', ja: 'ストーリーイベント' },
            tomoyo_0940: { zh: '光玉', en: 'Light Orb', ja: '光の玉' },
          }
          for (const [id, names] of Object.entries(labels)) {
            const label = names[prefix]
            assert.ok(reading.split('id="' + id + '"')[1].split('</p>')[0].includes('>' + label), pathname + '#' + id)
            assert.ok(markdown.includes('`' + id + '` · ' + label + ' · '), exportPath + '#' + id)
          }
        }
        if (sectionId === 'after-story' && prefix === 'en') {
          assert.doesNotMatch(decodeHtml(reading), /Ushio/)
          assert.match(reading, /#after_story_1750">Late Branch<\/a>/)
          assert.match(markdown, /Ushio Ending/)
        }
        const qualifier = { zh: '含未触发', en: 'including skipped choices', ja: '未発生を含む' }[prefix]
        for (const id of ['after_story_0660', 'gunfight_0350', 'nagisa_0730', 'nagisa_1540',
          'apr23_0990', 'apr24_0650', 'sunohara_0510']) {
          if (!reading.includes('id="' + id + '"')) continue
          skipped.add(prefix + '/' + id)
          assert.ok(reading.split('id="' + id + '"')[1].split('</h2>')[0].includes(qualifier), id)
          assert.ok(markdown.split('`' + id + '`')[0].split('## ').at(-1)?.includes(qualifier), id)
        }
        assert.equal(markdown, repeat, exportPath + ' deterministic response')
        assert.doesNotMatch(markdown, unresolvedMarkup, exportPath)
        assert.match(markdown, /2008 KamiKey\/KeyFC.*Lean 4.*Steam build 6751983/)
        assert.ok(markdown.includes('- sectionId: `' + sectionId + '`'), exportPath)
        assert.ok(markdown.includes('- Locale: `' + (prefix === 'zh' ? 'zh-CN' : prefix) + '`'), exportPath)
        assert.ok(markdown.includes('- Canonical source: `' + origin + pathname + '`'), exportPath + ' canonical source')
        const warnings = { zh: '剧透警告', en: 'Spoiler warning', ja: 'ネタバレ注意' }
        assert.ok(markdown.split('\n')[2].startsWith('> ' + warnings[prefix]), exportPath)
        assert.doesNotMatch(markdown, /\]\([^)]*\/(zh|en|ja)\/guide\//)
        for (const [id, question, answer] of [
          ['fuuko_0850', 'fuuko_0820', 'fuuko_0830'],
          ['misae_0060', 'misae_0020', 'misae_0030'],
          ['yukine_0160', 'yukine_0130', 'yukine_0140'],
        ]) {
          if (!id.startsWith(sectionId + '_')) continue
          const card = markdown.split('`' + id + '` · ')[1].split('\n## ')[0]
          assert.ok(card.includes(exportPath + '#' + question + ') → [') && card.includes(exportPath + '#' + answer + ')'), id)
        }

        const ids = [...reading.matchAll(/<li id="([^"]+)"/g)].map(match => match[1])
        const targets = [...markdown.matchAll(/<a id="([^"]+)"><\/a>/g)].map(match => match[1])
        assert.deepEqual(targets, ids, exportPath + ' Markdown anchor coverage')
        anchors.set(exportPath, targets)
        const nodes = [...markdown.matchAll(/^`([a-z0-9_]+)` · [^\n]+$/gm)].map(match => match[1])
        assert.ok(ids.length > 0)
        assert.equal(new Set(ids).size, ids.length, pathname + ' anchor uniqueness')
        assert.deepEqual(nodes, ids, pathname + ' Markdown node coverage and order')
        for (const link of markdownLinks(markdown)) chapterLinks.add(link)
      }
      return description
    }))
    assert.equal(new Set(descriptions).size, 3, path + ' localized descriptions')
  }
  assert.equal(skipped.size, 7 * prefixes.length, 'All skipped answers are qualified in every locale')
  for (const link of chapterLinks) {
    const target = new URL(link)
    assert.equal(target.origin, origin)
    assert.ok(exportUrls.includes(target.origin + target.pathname), link)
    if (target.hash) assert.ok(anchors.get(target.pathname)?.includes(decodeURIComponent(target.hash.slice(1))), link)
  }
}

async function expectRedirect(pathname: string, target: string, headers?: HeadersInit) {
  const response = await fetch(baseUrl + pathname, { redirect: 'manual', headers })
  assert.equal(response.status, 307, pathname)
  assert.equal(response.headers.get('location'), target, pathname)
  assert.match(response.headers.get('vary') ?? '', /Cookie, Accept-Language/i, pathname)
}

try {
  if (!baseUrl) {
    worker = await startLocalWorker()
    baseUrl = worker.baseUrl
  }
  console.log('Raw HTTP checks against ' + baseUrl)

  // An unmatched URL can render the root before any localized page has loaded.
  for (const [lang, message] of Object.entries({
    en: 'Page not found', ja: 'ページが見つかりません', zh: '找不到这个页面',
  })) {
    const response = await fetch(baseUrl + '/' + lang + '/missing', { redirect: 'manual' })
    assert.equal(response.status, 404)
    const html = await response.text()
    assert.match(html, /class="site-shell [^"]*"[\s\S]*<header[\s\S]*<main id="main"[\s\S]*role="alert"[\s\S]*<footer/)
    const alert = html.slice(html.indexOf('role="alert"'), html.indexOf('</main>'))
    assert.ok(alert.includes('>' + message + '</h1>'), lang + ' localized 404')
    assert.ok(alert.includes('href="/' + lang + '/"'))
    assert.ok(alert.includes('href="/' + lang + '/guide/intro"'))
  }

  await checkSocialCards()
  await checkPwa()
  await expectRedirect('/', '/zh/')
  await expectRedirect('/', '/en/', {
    Cookie: 'clannad:lang=en',
    'Accept-Language': 'ja',
  })
  await expectRedirect('/', '/ja/', {
    Cookie: 'clannad:lang=unknown',
    'Accept-Language': 'fr, EN-US;q=0.4, ja-JP;q=0.9, zh-CN;q=0',
  })
  await expectRedirect('/', '/zh/', { 'Accept-Language': 'en;q=0, fr' })
  await expectRedirect('/about', '/ja/about', { 'Accept-Language': 'ja' })
  await expectRedirect('/guide/public', '/zh/guide/public/apr-14')
  const nodeQuery = '?node=apr20_0360'
  await expectRedirect('/guide/public/apr-20' + nodeQuery, '/en/guide/public/apr-20' + nodeQuery, {
    Cookie: 'clannad:lang=en',
    'Accept-Language': 'zh-CN',
  })
  await expectRedirect('/guide/nagisa?node=nagisa_0450', '/ja/guide/nagisa?node=nagisa_0450', {
    'Accept-Language': 'ja',
  })

  for (const { prefix, lang, cookie, accepted, overview, headline, timeline, staff, buy, credits, choice, condition, variant } of [
    {
      prefix: 'zh', lang: 'zh-CN', cookie: 'en', accepted: 'ja',
      choice: '心跳☆高中', condition: '完全进入琴美线', variant: '最后就交给智代',
      overview: '故事从四月的坡道开始。', headline: '4月20日', timeline: '发行时间线', staff: '制作人员与配音阵容',
      buy: '购买 CLANNAD', credits: '原版制作人员',
    },
    {
      prefix: 'en', lang: 'en', cookie: 'ja', accepted: 'zh-CN',
      choice: 'Heartbeat ☆ High School', condition: 'Committed to Kotomi’s route', variant: 'Give Tomoyo the last shot',
      overview: 'unfolds slowly, through ordinary spring days', headline: 'April 20', timeline: 'Release timeline', staff: 'Staff &amp; cast',
      buy: 'Where to buy CLANNAD', credits: 'Original Staff &amp; Credits',
    },
    {
      prefix: 'ja', lang: 'ja', cookie: 'zh-CN', accepted: 'en',
      choice: 'ときめき☆ハイスクール', condition: 'ことみルート確定', variant: '最後は智代に',
      overview: '坂道のある町で始まる、穏やかな春の日常。', headline: '4月20日', timeline: '発売年表', staff: 'スタッフ・キャスト',
      buy: 'CLANNAD の購入', credits: '原版制作スタッフ',
    },
  ]) {
    const path = '/' + prefix
    const headers = { Cookie: 'clannad:lang=' + cookie, 'Accept-Language': accepted }
    const htmlLang = '<html lang="' + lang + '">'
    for (const [section, copy] of [['/', overview], ['/timeline', timeline], ['/staff', staff], ['/buy', buy], ['/about', credits]]) {
      const html = await get(path + section, headers)
      assert.ok(html.includes(htmlLang), path + section + ' document language')
      assert.ok(html.includes(copy), path + section + ' localized content')
      assert.equal(html.match(/<h1\b/g)?.length, 1, path + section + ' single page heading')
      assert.match(html, /class="site-shell /, path + section + ' site shell')
      assert.doesNotMatch(html, /class="chart-shell /, path + section + ' guide workspace')
      const footers = html.match(/<footer\b[^>]*>[\s\S]*?<\/footer>/g) ?? []
      assert.equal(footers.length, 1)
      const footer = footers[0]!
      assert.doesNotMatch(footer, /href="\/[^/]+\/(guide\/intro|timeline|staff|buy|about)"/)
      assert.ok(footer.includes('href="https://github.com/KagamiChan/clannad.moe">GitHub</a>'))
      const sha = footer.match(/\/commit\/([a-f0-9]{40})"/i)?.[1]
      assert.ok(sha)
      assert.match(footer, new RegExp('<code[^>]*>' + sha.slice(0, 7) + '</code>'))
      const stamp = footer.match(/<time[^>]*datetime="([^"]+)"[^>]*>([^<]+)<\/time>/i)
      assert.ok(stamp)
      const utc = new Date(stamp[1]!).toISOString()
      assert.equal(stamp[2], utc.slice(0, 10) + ' ' + utc.slice(11, 16) + ' UTC')
      const guideLinks = html.split('href="' + path + '/guide/intro"').length - 1
      assert.equal(guideLinks, section === '/' || section === '/buy' ? 2 : 1, path + section + ' guide links')
      assert.doesNotMatch(html, /fonts\.googleapis\.com|fonts\.gstatic\.com/i, path + section + ' zero Google Fonts links')
      assert.match(html, /href="[^"]*plex-sans[^"]*\.css"/, path + section + ' self-hosted IBM Plex Sans CSS')
      if (prefix === 'zh') {
        assert.match(html, /href="[^"]*plex-sc[^"]*\.css"/, path + section + ' self-hosted IBM Plex Sans SC CSS')
        assert.doesNotMatch(html, /href="[^"]*plex-jp[^"]*\.css"/, path + section + ' must not load JP font CSS')
      } else if (prefix === 'ja') {
        assert.match(html, /href="[^"]*plex-jp[^"]*\.css"/, path + section + ' self-hosted IBM Plex Sans JP CSS')
        assert.doesNotMatch(html, /href="[^"]*plex-sc[^"]*\.css"/, path + section + ' must not load SC font CSS')
      } else {
        assert.doesNotMatch(html, /href="[^"]*plex-(sc|jp)[^"]*\.css"/, path + section + ' English must not load CJK font CSS')
      }
      if (section === '/') {
        assert.doesNotMatch(html, /spoiler-callout|6751983|Lean 4/)
        assert.doesNotMatch(html, /Visual Art(?:'|&apos;|&#x27;|&#39;)s \/ Key · 2004/)
        assert.match(html, /class="home-hero-backdrop /)
        assert.ok(html.includes('href="' + path + '/timeline"'), path + '/ timeline entry link')
        assert.ok(html.includes('href="' + path + '/buy"'), path + '/ buy entry link')
      }
      assert.ok(html.includes('href="' + path + '/staff"'))
      if (section === '/staff') {
        for (const id of ['game', 'tv-anime', 'film', 'side-stories', 'tomoyo-after', 'audio-manga']) {
          assert.ok(html.includes('href="#' + id + '"') && html.includes('id="' + id + '"'))
        }
        assert.match(html, /CLANNAD ~After Story~/)
        assert.match(html, /CLANNAD Side Stories/)
      }
      if (section === '/timeline') {
        assert.ok(html.includes('href="https://game.watch.impress.co.jp/docs/news/560524.html"'))
        for (const date of ['2004-04-28', '2004-08-13', '2004-09', '2005-11-25', '2007-04-25', '2007-07-25', '2007-10-04', '2007-11-26', '2008-01-16', '2008-05-29', '2008-08-28', '2010-05-28', '2012-09-18', '2015-11-23', '2018-06-14', '2019-07-04', '2019-10-18', '2020-04-30']) {
          assert.match(html, new RegExp('<time datetime="' + date + '"[\\s>]', 'i'), path + '/timeline date ' + date)
        }
        assert.match(html, /href="https:\/\/www\.prot\.co\.jp\/switch\/clannad\/"/)
      }
      if (section === '/buy') {
        assert.ok(html.includes('href="https://play.google.com/store/apps/details?id=jp.co.prot.clannad"'))
        assert.match(html, /href="https:\/\/store\.steampowered\.com\/app\/324160\/CLANNAD\/"/)
        assert.match(html, /href="https:\/\/www\.prot\.co\.jp\/ps4\/clannad\/"/)
        if (prefix === 'en') {
          assert.match(html, /href="https:\/\/www\.nintendo\.com\/us\/store\/products\/clannad-switch\/"/)
        } else {
          assert.match(html, /href="https:\/\/store-jp\.nintendo\.com\/item\/software\/D70010000016445"/)
        }
        assert.equal(html.match(/href="https:\/\/store\.playstation\.com\/[^"]+\/product\//g)?.length, 30)
        for (const app of ['420100', '462990', '416930']) {
          assert.ok(html.includes('href="https://store.steampowered.com/app/' + app + '/'))
        }
        assert.doesNotMatch(html, /\.sav\b|RealLive v10002|G\[0\]|save import|存档|读档|セーブ/i)
        assert.match(html, {
          zh: /底座模式最高 1080p，掌机模式最高 720p/,
          en: /up to 1080p when docked and 720p in handheld mode/,
          ja: /TVモードでは最大1080p、携帯モードでは最大720p/,
        }[prefix as typeof prefixes[number]])
      }
      if (section === '/about') {
        assert.doesNotMatch(html, /\*\*/, path + ' rendered About emphasis')
        assert.doesNotMatch(html.replace(footer, ''), /<aside|<code|href="(?:mailto:|http:\/\/)/)
        assert.doesNotMatch(html, /<figcaption|archive-contact|<table/)
        for (const logo of ['Misc_Logo_01', 'Misc_Logo_02', 'Misc_Logo_03']) {
          assert.match(html, new RegExp('<img[^>]*src="[^"]*' + logo))
        }
        assert.match(html, /href="https:\/\/github\.com\/KagamiChan\/clannad\.moe"/)
        assert.match(html, /Lean 4/)
        assert.match(html, /6751983/)
      }
    }

    for (const requestHeaders of [undefined, headers]) {
      const chapterPath = '/guide/public/apr-20'
      const chapterHtml = await get(path + chapterPath, requestHeaders)
      const reading = chapterReading(chapterHtml)
      assert.ok(chapterHtml.includes(htmlLang), path + ' guide document language')
      assert.ok(chapterHtml.includes(headline + '</h1>'), path + ' chapter heading')
      for (const wording of [choice, condition, 'Game Over 1']) {
        assert.ok(decodeHtml(reading).includes(wording), path + ' readable SSR wording: ' + wording)
      }
      assert.ok(reading.includes('id="apr20_0360"'), path + ' node anchor')
      assert.ok(reading.includes('href="' + path + '/guide/kotomi#kotomi_0010"'), path + ' ordinary transition link')
      checkHead(chapterHtml, prefix, chapterPath)
      const variantReading = chapterReading(await get(path + '/guide/nagisa', requestHeaders))
      assert.ok(decodeHtml(variantReading).includes(variant), path + ' non-default variant choice')
    }

    const chapter = await get(path + '/guide/public/apr-20' + nodeQuery, headers)
    assert.ok(chapter.includes(htmlLang), lang + ' guide document language')
    assert.ok(chapter.includes(headline + '</h1>'), lang + ' chapter heading')
    assert.match(chapter, /class="chart-shell /, lang + ' chart SSR')
    assert.match(chapter, /class="drawer /, lang + ' node drawer SSR')
    checkHead(chapter, prefix, '/guide/public/apr-20')
    assert.ok(chapter.includes('href="' + path + '/"'), lang + ' link back to the site')
    assert.doesNotMatch(chapter, /fonts\.googleapis\.com|fonts\.gstatic\.com/i, lang + ' guide zero Google Fonts links')
    assert.match(chapter, /href="[^"]*plex-sans[^"]*\.css"/, lang + ' guide self-hosted IBM Plex Sans CSS')
    if (prefix === 'zh') {
      assert.match(chapter, /href="[^"]*plex-sc[^"]*\.css"/, lang + ' guide self-hosted IBM Plex Sans SC CSS')
    } else if (prefix === 'ja') {
      assert.match(chapter, /href="[^"]*plex-jp[^"]*\.css"/, lang + ' guide self-hosted IBM Plex Sans JP CSS')
    }
  }

  const common = await fetch(baseUrl + '/en/guide/public', { redirect: 'manual' })
  assert.equal(common.status, 307)
  assert.equal(common.headers.get('location'), '/en/guide/public/apr-14')

  const prologue = await get('/zh/guide/public/apr-14')
  assert.match(prologue, /data-node="apr14_/)
  assert.match(prologue, /href="\/zh\/guide\/public\/apr-20"/)
  assert.doesNotMatch(prologue, /<div id="root">/, 'Empty SPA shell')

  const node = await get('/zh/guide/public/apr-20' + nodeQuery)
  assert.match(node, /心跳☆高中/, 'Requested node heading')

  const basketball = await get('/zh/guide/nagisa')
  for (const entry of ['nagisa_0300', 'nagisa_1420']) {
    assert.ok(basketball.includes('data-node="' + entry + '"'), 'Missing inline basketball entry ' + entry)
  }

  for (const path of ['/zh/guide/public/42', '/zh/guide/public/999', '/fr/', '/fr/about', '/xx/guide-markdown/nagisa', '/en/guide-markdown/public', '/en/guide-markdown/nagisa/extra']) {
    const response = await fetch(baseUrl + path, { redirect: 'manual' })
    assert.equal(response.status, 404, path)
  }

  const scriptPath = prologue.match(/src="([^"]+\.js)"/)?.[1]
  assert.ok(scriptPath, 'SSR HTML did not reference a client module')
  const asset = await fetch(new URL(scriptPath, baseUrl))
  assert.ok(asset.ok, 'Client module returned HTTP ' + asset.status)
  assert.match(asset.headers.get('content-type') ?? '', /javascript/)
  assert.match(asset.headers.get('cache-control') ?? '', /\bimmutable\b/)

  // Verify self-hosted IBM Plex stylesheets and unicode-range split woff2 assets serve cleanly with font-display: swap.
  for (const fontPattern of [/href="([^"]*plex-sans[^"]*\.css)"/, /href="([^"]*plex-sc[^"]*\.css)"/]) {
    const cssPath = prologue.match(fontPattern)?.[1]
    assert.ok(cssPath, 'Missing self-hosted font stylesheet matching ' + fontPattern)
    const cssResponse = await fetch(new URL(cssPath, baseUrl))
    assert.ok(cssResponse.ok, 'Font stylesheet returned HTTP ' + cssResponse.status + ': ' + cssPath)
    assert.match(cssResponse.headers.get('content-type') ?? '', /text\/css/)
    const cssText = await cssResponse.text()
    assert.match(cssText, /font-display:\s*swap/i, cssPath + ' must declare font-display: swap')
    assert.match(cssText, /unicode-range:/i, cssPath + ' must serve unicode-range split subsets')
    const woffPath = cssText.match(/url\(([^)]+\.woff2)\)/)?.[1]?.replace(/^['"]|['"]$/g, '')
    assert.ok(woffPath, cssPath + ' did not reference a woff2 asset')
    const woffUrl = new URL(woffPath, new URL(cssPath, baseUrl))
    const woffResponse = await fetch(woffUrl)
    assert.ok(woffResponse.ok, 'Font woff2 returned HTTP ' + woffResponse.status + ': ' + woffUrl)
  }

  await checkDiscovery()
  console.log('Raw Worker HTTP passed: PWA assets, service worker headers, localized social tags, robots, discovery, SSR, redirects, fonts, MDX pages, and client assets.')
} finally {
  worker?.stop()
}
