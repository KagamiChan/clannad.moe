import { languageFromPrefix } from '@clannad/core/language'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { guide } from './guide-fixture.ts'
import { getSharedPresentationFixture, type LocaleKey } from './presentation-fixture.ts'

interface SvgElement {
  tag: string
  attrs: Record<string, string>
}

function parseSvgElements(markup: string): SvgElement[] {
  const elements: SvgElement[] = []
  for (const match of markup.matchAll(/<([A-Za-z][A-Za-z0-9:_-]*)([^>]*?)\/?\s*>/g)) {
    const tag = match[1]
    const attrs: Record<string, string> = {}
    for (const attr of match[2].matchAll(/([A-Za-z_:][A-Za-z0-9:._-]*)\s*=\s*"([^"]*)"/g)) {
      attrs[attr[1]] = attr[2]
    }
    elements.push({ tag, attrs })
  }
  return elements
}

function innerGroupMarkup(svgMarkup: string): string {
  const match = svgMarkup.match(/<g\b[^>]*>([\s\S]*?)<\/g>/)
  assert.ok(match, 'Expected a <g> element containing dango geometry')
  return match[1]
}

test('Markdown pairs local answers with their fork in each language', async () => {
  const fixture = await getSharedPresentationFixture()
  for (const [prefix, warning] of [
    ['zh', '剧透警告'],
    ['en', 'Spoiler warning'],
    ['ja', 'ネタバレ注意'],
  ] as const) {
    for (const [id, question, answer] of [
      ['fuuko_0230', 'fuuko_0180', 'fuuko_0220'],
      ['fuuko_0850', 'fuuko_0820', 'fuuko_0830'],
      ['misae_0060', 'misae_0020', 'misae_0030'],
      ['yukine_0160', 'yukine_0130', 'yukine_0140'],
    ]) {
      const sectionId = id.split('_')[0]
      const markdown = '/' + prefix + '/guide-markdown/' + sectionId
      const output = await fixture.getMarkdownHttp(prefix, sectionId)
      assert.ok(output.startsWith('# ') && output.split('\n')[2].startsWith('> ' + warning))
      const card = output.split('`' + id + '` · ')[1].split('\n## ')[0]
      for (const key of [question, answer]) assert.ok(card.includes(markdown + '#' + key + ')'))
      if (id === 'fuuko_0230') {
        assert.deepEqual(card.match(/#fuuko_\d+\) → /g)?.sort(), ['#fuuko_0180) → ', '#fuuko_0190) → '])
      }
      assert.doesNotMatch(output, /\]\([^)]*\/guide\//)
    }
  }
})

test('chapter Markdown localizes node-kind labels for event and orb cards', async () => {
  const fixture = await getSharedPresentationFixture()
  const labels = {
    tomoyo_0720: { zh: '剧情事件', en: 'Story Event', ja: 'ストーリーイベント' },
    tomoyo_0940: { zh: '光玉', en: 'Light Orb', ja: '光の玉' },
  }
  for (const prefix of ['zh', 'en', 'ja'] as const satisfies readonly LocaleKey[]) {
    const output = await fixture.getMarkdownHttp(prefix, 'tomoyo')
    for (const [id, names] of Object.entries(labels)) {
      const label = names[prefix]
      assert.ok(output.includes('`' + id + '` · ' + label + ' · '), prefix + ' ' + id + ' -> ' + label)
    }
  }
})

test('SEO head builders use the locale separator in document and social titles', async () => {
  const fixture = await getSharedPresentationFixture()
  const { editorialHead, chapterHead, introHead, loadCore, m, routeLabel } = fixture.mods
  const titleFields = (head: { meta?: Array<Record<string, string>> }) => {
    const meta = head.meta ?? []
    return {
      title: meta.find((entry) => 'title' in entry)?.title,
      ogTitle: meta.find((entry) => entry.property === 'og:title')?.content,
      ogAlt: meta.find((entry) => entry.property === 'og:image:alt')?.content,
      twitterTitle: meta.find((entry) => entry.name === 'twitter:title')?.content,
      twitterAlt: meta.find((entry) => entry.name === 'twitter:image:alt')?.content,
    }
  }
  for (const prefix of ['ja', 'zh', 'en'] as const satisfies readonly LocaleKey[]) {
    const { lang, sep } = await fixture.getUi(prefix)
    await loadCore(lang)
    const catalog = guide.catalogs[prefix]
    const homeTitle = 'CLANNAD.MOE' + sep + catalog.editorial.home.cardSubtitle
    const buyTitle = catalog.editorial.buy.title + sep + 'CLANNAD.MOE'
    const introTitle = m.ui_intro({}, { locale: lang }) + sep + 'CLANNAD.MOE'
    const chapter = await fixture.getChapter(prefix, 'public/apr-14')
    const chapterTitle = routeLabel(lang, chapter.section.route) + sep + chapter.section.title + sep + 'CLANNAD.MOE'
    for (const [name, head, expected] of [
      ['home', editorialHead('home')({ match: { context: { lang } } }), homeTitle],
      ['buy', editorialHead('buy')({ match: { context: { lang } } }), buyTitle],
      ['intro', introHead({ match: { context: { lang } } }), introTitle],
      ['chapter', chapterHead({ loaderData: { lang, section: chapter.section } }), chapterTitle],
    ] as const) {
      assert.deepEqual(
        titleFields(head),
        { title: expected, ogTitle: expected, ogAlt: expected, twitterTitle: expected, twitterAlt: expected },
        lang + ' ' + name,
      )
    }
  }
})

test('chapterHead BreadcrumbList preserves localized route names without duplicating them', async () => {
  const fixture = await getSharedPresentationFixture()
  const { chapterHead, loadCore, routeLabel } = fixture.mods
  const breadcrumbsOf = (head: { scripts?: Array<{ children?: string }> }) => {
    const jsonLd = JSON.parse(head.scripts?.[0]?.children ?? '{}')
    const list = jsonLd['@graph']?.find((node: { '@type'?: string }) => node['@type'] === 'BreadcrumbList')
    assert.ok(list, 'missing BreadcrumbList')
    return list.itemListElement as Array<{ position: number; name: string; item: string }>
  }
  for (const prefix of ['zh', 'en', 'ja'] as const satisfies readonly LocaleKey[]) {
    const { lang, sep } = await fixture.getUi(prefix)
    await loadCore(lang)
    const load = async (sectionId: string) => {
      const chapter = await fixture.getChapter(prefix, sectionId)
      const items = breadcrumbsOf(chapterHead({ loaderData: { lang, section: chapter.section } }))
      assert.equal(
        new Set(items.map((crumb) => crumb.item)).size,
        items.length,
        lang + ' ' + sectionId + ' unique URLs',
      )
      return { section: chapter.section, route: routeLabel(lang, chapter.section.route), items }
    }

    const apr14 = await load('public/apr-14')
    assert.equal(apr14.items.length, 3, lang + ' public/apr-14 crumb count')
    assert.equal(apr14.items[2].name, apr14.route + sep + apr14.section.title, lang + ' public/apr-14 final crumb')

    const apr15 = await load('public/apr-15')
    assert.equal(apr15.items.length, 4, lang + ' public/apr-15 crumb count')
    assert.equal(apr15.items[2].name, apr15.route, lang + ' public/apr-15 parent crumb')
    assert.equal(apr15.items[3].name, apr15.section.title, lang + ' public/apr-15 final crumb')

    const yukine = await load('yukine')
    const sunohara = await load('sunohara')
    assert.equal(yukine.items.length, 3, lang + ' yukine crumb count')
    assert.equal(sunohara.items.length, 3, lang + ' sunohara crumb count')
    assert.equal(yukine.items[2].name, yukine.route + sep + yukine.section.title, lang + ' yukine final crumb')
    assert.equal(sunohara.items[2].name, sunohara.route + sep + sunohara.section.title, lang + ' sunohara final crumb')
    assert.notEqual(yukine.items[2].name, sunohara.items[2].name, lang + ' yukine vs sunohara distinct')

    for (const id of ['fuuko', 'after-story'] as const) {
      const single = await load(id)
      assert.equal(single.items.length, 3, lang + ' ' + id + ' crumb count')
      assert.equal(single.items[2].name, single.route, lang + ' ' + id + ' avoids duplicate route name')
    }
  }
})

test('chapter Markdown headers and 404 responses are localized per locale', async () => {
  const fixture = await getSharedPresentationFixture()
  const { chapterMarkdown, negotiateChapter } = fixture.mods
  const englishHeaderTokens = [
    'Spoiler warning:',
    '2008 KamiKey/KeyFC guide',
    'Project content license:',
    'Separate access policy:',
    '- Locale: ',
    '- Section ID: ',
    '- Route: ',
    '- Canonical source: ',
  ]
  for (const prefix of ['zh', 'ja', 'en'] as const satisfies readonly LocaleKey[]) {
    const lang = languageFromPrefix(prefix)!
    const { ui } = await fixture.getUi(prefix)
    const catalog = guide.catalogs[prefix].markdown
    const header = (await fixture.getMarkdownHttp(prefix, 'nagisa')).split('\n## ')[0]
    assert.ok(header.includes('> ' + catalog.warning), prefix + ' warning')
    assert.ok(header.includes('> ' + catalog.credit), prefix + ' credit')
    assert.ok(header.includes('> ' + catalog.llmPolicyNotice), prefix + ' llmPolicyNotice')
    assert.ok(header.includes('- ' + catalog.locale + ': `' + lang + '`'), prefix + ' locale')
    assert.ok(header.includes('- ' + catalog.sectionId + ': `nagisa`'), prefix + ' sectionId')
    assert.ok(header.includes('- ' + catalog.route + ': '), prefix + ' route')
    assert.ok(
      header.includes('- ' + catalog.canonicalSource + ': `https://clannad.moe/' + prefix + '/guide/nagisa`'),
      prefix + ' canonicalSource',
    )
    if (prefix !== 'en') {
      for (const token of englishHeaderTokens) {
        assert.ok(!header.includes(token), prefix + ' should not include English header token: ' + token)
      }
    }

    const direct404 = await chapterMarkdown(prefix, 'nonexistent-section')
    assert.equal(direct404.status, 404)
    assert.equal(direct404.headers.get('content-type'), 'text/plain; charset=utf-8')
    assert.equal(await direct404.text(), ui.ui_not_found)

    const negotiated404 = await negotiateChapter(
      new Request('https://clannad.moe/' + prefix + '/guide/nonexistent-section', {
        headers: { Accept: 'text/markdown' },
      }),
      { lang: prefix, route: 'nonexistent-section' },
    )!
    assert.equal(negotiated404.status, 404)
    assert.equal(negotiated404.headers.get('content-type'), 'text/plain; charset=utf-8')
    assert.equal(await negotiated404.text(), ui.ui_not_found)
  }

  for (const invalidResponse of [
    await chapterMarkdown('fr', 'nagisa'),
    await negotiateChapter(
      new Request('https://clannad.moe/fr/guide/nagisa', { headers: { Accept: 'text/markdown' } }),
      { lang: 'fr', route: 'nagisa' },
    )!,
  ]) {
    assert.equal(invalidResponse.status, 404)
    assert.equal(invalidResponse.headers.get('content-type'), 'text/plain; charset=utf-8')
    assert.equal(await invalidResponse.text(), 'Chapter not found')
  }

  assert.equal(
    negotiateChapter(new Request('https://clannad.moe/zh/guide/nagisa', { headers: { Accept: 'text/html' } }), {
      lang: 'zh',
      route: 'nagisa',
    }),
    undefined,
  )
})

test('English count messages use singular and plural MF2 forms', async () => {
  const fixture = await getSharedPresentationFixture()
  await fixture.getUi('en')
  const { m } = fixture.mods
  const locale = { locale: 'en' as const }

  assert.equal(m.ui_plan_need_orbs_max({ count: 1, held: 2 }, locale), 'Requires at most 1 Light Orb (currently 2)')
  assert.equal(m.ui_plan_need_orbs_max({ count: 2, held: 3 }, locale), 'Requires at most 2 Light Orbs (currently 3)')
  assert.equal(m.ui_save_scanned({ count: 1 }, locale), 'Scanned 1 .sav file')
  assert.equal(m.ui_save_scanned({ count: 2 }, locale), 'Scanned 2 .sav files')
  assert.equal(m.ui_save_targets({ count: 1 }, locale), 'Synced 1 ending and event record')
  assert.equal(m.ui_save_targets({ count: 2 }, locale), 'Synced 2 ending and event records')
  assert.equal(m.ui_event_count({ count: 1 }, locale), '+1 event')
  assert.equal(m.ui_event_count({ count: 2 }, locale), '+2 events')
})

test('brand dango mark and favicon stay lineless, flat, and geometrically synced', async () => {
  const fixture = await getSharedPresentationFixture()
  const favicon = fs.readFileSync('packages/web/public/favicon.svg', 'utf8')
  const renderedDango = renderSurface(fixture.mods.DangoSvg, { id: 'test', size: 32, tone: 'sakura' })

  for (const [name, markup] of [
    ['favicon.svg', favicon],
    ['DangoSvg', renderedDango],
  ] as const) {
    const allElements = parseSvgElements(markup)
    assert.ok(allElements.length > 0, `${name} must contain SVG elements`)
    for (const el of allElements) {
      assert.ok(!/gradient|clippath/i.test(el.tag), `${name} must stay flat without <${el.tag}>`)
      for (const attrName of Object.keys(el.attrs)) {
        assert.ok(!/^stroke(?:-|$)/i.test(attrName), `${name} must stay lineless (found ${attrName})`)
      }
    }
  }

  const faviconDango = parseSvgElements(innerGroupMarkup(favicon))
  const renderedDangoEls = parseSvgElements(innerGroupMarkup(renderedDango))
  const pathDs = (els: SvgElement[]) => els.filter((el) => el.tag === 'path').map((el) => el.attrs.d)
  const ellipses = (els: SvgElement[]) =>
    els
      .filter((el) => el.tag === 'ellipse')
      .map((el) => ({ cx: el.attrs.cx, cy: el.attrs.cy, rx: el.attrs.rx, ry: el.attrs.ry }))
  const fills = (els: SvgElement[]) =>
    els.filter((el) => el.tag === 'path' || el.tag === 'ellipse').map((el) => (el.attrs.fill ?? '').toLowerCase())

  assert.equal(pathDs(faviconDango).length, 4)
  assert.deepEqual(pathDs(renderedDangoEls), pathDs(faviconDango))
  assert.equal(ellipses(faviconDango).length, 2)
  assert.deepEqual(ellipses(renderedDangoEls), ellipses(faviconDango))

  const faviconFills = fills(faviconDango)
  const renderedFills = fills(renderedDangoEls)
  assert.deepEqual(renderedFills, faviconFills)
  assert.equal(new Set(renderedFills).size, 4)
  for (const color of renderedFills) assert.match(color, /^#[0-9a-f]{6}$/)
})
