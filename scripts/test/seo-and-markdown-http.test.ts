import {
  languageFromPrefix,
  localeParenPair,
  localeParens,
  localeSentenceJoin,
  localeSeparator,
  localeSlash,
} from '@clannad/core/language'
import { boundMenus } from '@clannad/core/menu-table'
import type { GraphNode } from '@clannad/core/types'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { afterAll, beforeAll, test } from 'vitest'
import { presentationServer, renderSurface } from '../../packages/web/presentation-test.ts'
import { renderChapterMarkdown } from '../../packages/web/src/chapter-markdown.ts'
import type { ChapterContent } from '../../packages/web/src/chapter-types.ts'
import {
  deduplicateVisibleMenus,
  localizeMenus,
  localizeSection,
  menusForNode,
  type SteamMenu,
} from '../../packages/web/src/localize-guide.ts'
import { historyLabel } from '../../packages/web/src/presentation.ts'
import { resultContext } from '../../packages/web/src/search-match.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { commentContext, guide, menuTable, readLocale, sections } from './guide-fixture.ts'

let server: Awaited<ReturnType<typeof presentationServer>>

beforeAll(async () => {
  server = await presentationServer()
})

afterAll(async () => {
  await server.close()
})

test('Markdown pairs local answers with their fork in each language', async () => {
  const { chapterMarkdown } = await server.ssrLoadModule('/src/chapter-http.server.ts')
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
      const response: Response = await chapterMarkdown(prefix, sectionId)
      const output = await response.text()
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
  const { chapterMarkdown } = await server.ssrLoadModule('/src/chapter-http.server.ts')
  const labels = {
    tomoyo_0720: { zh: '剧情事件', en: 'Story Event', ja: 'ストーリーイベント' },
    tomoyo_0940: { zh: '光玉', en: 'Light Orb', ja: '光の玉' },
  }
  for (const prefix of ['zh', 'en', 'ja'] as const) {
    const response: Response = await chapterMarkdown(prefix, 'tomoyo')
    assert.equal(response.status, 200)
    const output = await response.text()
    for (const [id, names] of Object.entries(labels)) {
      const label = names[prefix]
      assert.ok(output.includes('`' + id + '` · ' + label + ' · '), prefix + ' ' + id + ' -> ' + label)
    }
  }
})

test('history and search labels use the locale separator', () => {
  const node = { kind: 'option' as const, sectionId: 's', nodeId: 'n', text: 'A' }
  const hit = { ...node, routeLabel: 'R', sectionTitle: 'S', parent: 'P' }
  assert.equal(localeSeparator('zh'), ' · ')
  for (const lang of ['ja', 'zh-CN', 'en'] as const) {
    const sep = lang === 'ja' ? '・' : ' · '
    assert.equal(localeSeparator(lang), sep)
    assert.equal(historyLabel('D', undefined, 'A', undefined, lang), 'D' + sep + 'A')
    assert.equal(resultContext(hit, lang), ['R', 'S', 'P'].join(sep))
  }
})

test('shared locale punctuation helpers match locale typography rules', () => {
  assert.equal(localeSlash('zh'), ' / ')
  assert.deepEqual(localeParenPair('zh'), ['（', '）'])
  assert.deepEqual(localeParenPair('zh', true), ['（', '）'])
  assert.equal(localeParens('zh', 'X'), '（X）')
  assert.equal(localeSentenceJoin('zh', ['A', '', undefined, 'B']), 'AB')

  for (const lang of ['ja', 'zh-CN', 'en'] as const) {
    assert.equal(localeSlash(lang), lang === 'ja' ? '／' : ' / ')
    assert.deepEqual(localeParenPair(lang), lang === 'en' ? ['(', ')'] : ['（', '）'])
    assert.deepEqual(localeParenPair(lang, true), lang === 'en' ? [' (', ')'] : ['（', '）'])
    assert.equal(localeParens(lang, 'X'), lang === 'en' ? ' (X)' : '（X）')
    assert.equal(localeSentenceJoin(lang, ['A', '', null, false, 'B']), lang === 'en' ? 'A B' : 'AB')
  }
})

test('SEO head builders use the locale separator in document and social titles', async () => {
  const { editorialHead, chapterHead, introHead } = await server.ssrLoadModule('/src/seo.ts')
  const { loadCore, loadUi, m, routeLabel } = await server.ssrLoadModule('/src/i18n.ts')
  const { loadChapter } = await server.ssrLoadModule('/src/chapter-content.ts')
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
  for (const [prefix, lang] of [
    ['ja', 'ja'],
    ['zh', 'zh-CN'],
    ['en', 'en'],
  ] as const) {
    await Promise.all([loadUi(lang), loadCore(lang)])
    const sep = lang === 'ja' ? '・' : ' · '
    const catalog = guide.catalogs[prefix]
    const homeTitle = 'CLANNAD.MOE' + sep + catalog.editorial.home.cardSubtitle
    const buyTitle = catalog.editorial.buy.title + sep + 'CLANNAD.MOE'
    const introTitle = m.ui_intro({}, { locale: lang }) + sep + 'CLANNAD.MOE'
    const chapter = await loadChapter('public/apr-14', lang)
    assert.ok(chapter)
    const chapterTitle = routeLabel(lang, chapter.section.route) + sep + chapter.section.title + sep + 'CLANNAD.MOE'
    for (const [name, head, expected] of [
      ['home', editorialHead('home')({ match: { context: { lang } } }), homeTitle],
      ['buy', editorialHead('buy')({ match: { context: { lang } } }), buyTitle],
      ['intro', introHead({ match: { context: { lang } } }), introTitle],
      ['chapter', chapterHead({ loaderData: { lang, section: chapter.section } }), chapterTitle],
    ] as const) {
      assert.deepEqual(
        titleFields(head),
        {
          title: expected,
          ogTitle: expected,
          ogAlt: expected,
          twitterTitle: expected,
          twitterAlt: expected,
        },
        lang + ' ' + name,
      )
    }
  }
})

test('chapterHead BreadcrumbList preserves localized route names without duplicating them', async () => {
  const { chapterHead } = await server.ssrLoadModule('/src/seo.ts')
  const { loadCore, loadUi, routeLabel } = await server.ssrLoadModule('/src/i18n.ts')
  const { loadChapter } = await server.ssrLoadModule('/src/chapter-content.ts')
  const breadcrumbsOf = (head: { scripts?: Array<{ children?: string }> }) => {
    const jsonLd = JSON.parse(head.scripts?.[0]?.children ?? '{}')
    const list = jsonLd['@graph']?.find((node: { '@type'?: string }) => node['@type'] === 'BreadcrumbList')
    assert.ok(list, 'missing BreadcrumbList')
    return list.itemListElement as Array<{ position: number; name: string; item: string }>
  }
  for (const lang of ['zh-CN', 'en', 'ja'] as const) {
    await Promise.all([loadUi(lang), loadCore(lang)])
    const sep = lang === 'ja' ? '・' : ' · '
    const load = async (sectionId: string) => {
      const chapter = await loadChapter(sectionId, lang)
      assert.ok(chapter, lang + ' ' + sectionId)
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
  const { chapterMarkdown, negotiateChapter } = await server.ssrLoadModule('/src/chapter-http.server.ts')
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
  for (const prefix of ['zh', 'ja', 'en'] as const) {
    const lang = languageFromPrefix(prefix)!
    const catalog = guide.catalogs[prefix].markdown
    const response: Response = await chapterMarkdown(prefix, 'nagisa')
    assert.equal(response.status, 200)
    const header = (await response.text()).split('\n## ')[0]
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

    const ui = JSON.parse(fs.readFileSync('packages/web/messages/' + lang + '.json', 'utf8'))
    const direct404: Response = await chapterMarkdown(prefix, 'nonexistent-section')
    assert.equal(direct404.status, 404)
    assert.equal(direct404.headers.get('content-type'), 'text/plain; charset=utf-8')
    assert.equal(await direct404.text(), ui.ui_not_found)

    const negotiated404: Response = await negotiateChapter(
      new Request('https://clannad.moe/' + prefix + '/guide/nonexistent-section', {
        headers: { Accept: 'text/markdown' },
      }),
      { lang: prefix, route: 'nonexistent-section' },
    )
    assert.equal(negotiated404.status, 404)
    assert.equal(negotiated404.headers.get('content-type'), 'text/plain; charset=utf-8')
    assert.equal(await negotiated404.text(), ui.ui_not_found)
  }

  for (const invalidResponse of [
    await chapterMarkdown('fr', 'nagisa'),
    await negotiateChapter(
      new Request('https://clannad.moe/fr/guide/nagisa', { headers: { Accept: 'text/markdown' } }),
      { lang: 'fr', route: 'nagisa' },
    ),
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

test('chapter Markdown keeps variants nested and retries attached to their choice', () => {
  const chapter: ChapterContent = {
    lang: 'en',
    title: 'Example [April 20]',
    route: 'Common Route',
    sectionId: 'example',
    nodes: [
      {
        id: 'example_0010',
        title: 'Decide',
        kind: 'Choice',
        cardKind: 'selection',
        semanticKind: 'choice-menu',
        isOption: false,
        notes: [{ id: 'example', text: 'Returns only when the condition is met.' }],
        groups: [
          {
            label: 'Game choices',
            ordered: true,
            items: [
              {
                parts: [
                  { text: 'Take a chance' },
                  { text: ' — Conditional retry', target: { sectionId: 'example', nodeId: 'example_0010' } },
                ],
              },
              { parts: [{ text: 'Leave' }] },
            ],
          },
          {
            label: 'Other teammate variants',
            items: [
              {
                parts: [{ text: 'Teammate A' }],
                groups: [{ label: '', ordered: true, items: [{ parts: [{ text: 'Pass to A & B' }] }] }],
              },
            ],
          },
        ],
      },
    ],
  }
  const markdown = renderChapterMarkdown(chapter, [])
  assert.equal(markdown, renderChapterMarkdown(structuredClone(chapter), []))
  assert.ok(markdown.startsWith('# Example \\[April 20\\]\n'))
  assert.ok(
    markdown.includes(
      '1. Take a chance[ — Conditional retry](https://clannad.moe/en/guide-markdown/example#example_0010)\n2. Leave\n',
    ),
  )
  assert.ok(markdown.includes('- Teammate A\n  1. Pass to A &amp; B\n'))
})

test('English count messages use singular and plural MF2 forms', async () => {
  const { loadUi, m } = await server.ssrLoadModule('/src/i18n.ts')
  await loadUi('en')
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

test('brand dango mark and favicon stay lineless, flat, and geometrically synced', async () => {
  const favicon = fs.readFileSync('packages/web/public/favicon.svg', 'utf8')
  const { DangoSvg } = await server.ssrLoadModule('/src/brand.tsx')
  const renderedDango = renderSurface(DangoSvg, { id: 'test', size: 32, tone: 'sakura' })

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
  for (const color of renderedFills) {
    assert.match(color, /^#[0-9a-f]{6}$/)
  }
})

test('localized exits fall back only for missing destinations and variants follow choice indices', () => {
  const choices = [0, 1].map((index) => ({
    index,
    serial: String(index),
    textId: 'option',
    outcome: { kind: 'exit' as const, textId: 'exit' },
  }))
  const {
    menus: [menu],
  } = localizeMenus(
    {
      alternatePrompts: {},
      menus: {
        m: {
          scene: 'scene',
          menuLine: 1,
          choices,
          variants: [
            { id: 'v', partnerId: 'partner', partnerNodeId: 'player', active: true, choices: [...choices].reverse() },
          ],
        },
      },
      bindings: [{ scriptMenuId: 'm', parentId: 'menu', role: 'live-choice', choiceNodes: [null, 'bound'] }],
      nodes: {},
    },
    { option: 'Leave', exit: 'Next day', partner: 'Partner' },
    undefined,
    { menu: 'next' },
    {},
    'en',
  )
  assert.deepEqual(
    menu.choices.map((c) => c.nodeId),
    ['next', 'bound'],
  )
  assert.deepEqual(
    menu.variants![0].choices.map((c) => c.nodeId),
    ['bound', undefined],
  )
})

test('conditions borrow a live menu as history only when no own menu is visible', () => {
  const node = {
    id: 'check',
    kind: 'condition',
    text: '',
    routeBadges: [],
    jumps: [],
    conditionRef: { sectionId: 'earlier', nodeId: 'source' },
  }
  const live: SteamMenu = {
    scriptMenuId: 'm',
    parentId: 'source',
    role: 'live-choice',
    choices: [{ index: 0, text: 'Go' }],
  }
  const own = { ...live, parentId: node.id, role: 'historical-choice' }
  assert.deepEqual(menusForNode(node, [live, { ...own, choices: [] }]), [{ ...live, role: 'historical-choice' }])
  assert.deepEqual(menusForNode(node, [live, own]), [own])
  assert.equal(live.role, 'live-choice')
})

test('bound menus preserve localized prompts and conditions show the matching choice history', () => {
  const bindings = boundMenus(menuTable)
  for (const lang of searchLocales) {
    const context = commentContext(lang)
    const { values } = readLocale(lang, 'menus.json')
    const { menus } = localizeMenus(menuTable, values, context.nodeIndex, guide.exits, context.core, lang)
    function checkPrompt(prompt: string | undefined, promptId: string | undefined, source: string) {
      assert.equal(prompt, promptId ? values[promptId] : undefined, source)
      if (promptId) {
        assert.ok(prompt && prompt.trim(), source)
        assert.doesNotMatch(prompt, /[\r\n]/, source)
      }
    }
    assert.equal(menus.length, bindings.length, lang)
    for (const menu of menus) {
      const source = lang + '/' + menu.parentId + ' ' + menu.scriptMenuId
      const script = menuTable.menus[menu.scriptMenuId]
      checkPrompt(menu.prompt, bindings[menus.indexOf(menu)].promptId, source)
      for (const variant of script.variants ?? []) {
        const localized = menu.variants?.find((item) => item.id === variant.id)
        assert.ok(localized, source + ' ' + variant.id)
        checkPrompt(localized.prompt, variant.promptId, source + ' ' + variant.id)
      }
      assert.ok(menu.choices.length, source)
      for (const choice of menu.choices) assert.ok(choice.text.trim(), source + ' choice ' + choice.index)
    }
    for (const section of sections) {
      const copy = readLocale(lang, 'sections/' + section.sectionId + '.json')
      for (const node of localizeSection(section, copy.values, context).nodes) {
        if (node.kind !== 'condition') continue
        const history = menusForNode(node, menus)
        const label = lang + '/' + node.id
        for (const menu of history) assert.notEqual(menu.role, 'live-choice', label)
      }
    }
  }
})

test('menusForNode handles own visible menus, condition fallback, empty filtering, and deduplication', () => {
  const makeNode = (id: string, kind: GraphNode['kind'], conditionRef?: GraphNode['conditionRef']): GraphNode => ({
    id,
    kind,
    text: id,
    routeBadges: [],
    jumps: [],
    ...(conditionRef && { conditionRef }),
  })
  const choiceA = { index: 0, text: 'Go', nodeId: 'a' }
  const choiceB = { index: 1, text: 'Stay', nodeId: 'b' }

  const ownHistorical: SteamMenu = {
    scriptMenuId: 'own-1',
    parentId: 'cond_own',
    role: 'historical-choice',
    choices: [choiceA, choiceB],
  }
  const ownDuplicate: SteamMenu = {
    scriptMenuId: 'own-2',
    parentId: 'cond_own',
    role: 'historical-choice',
    choices: [choiceB, choiceA],
  }
  const emptyOwn: SteamMenu = {
    scriptMenuId: 'empty-1',
    parentId: 'cond_fallback',
    role: 'historical-choice',
    choices: [],
  }
  const sourceLive: SteamMenu = {
    scriptMenuId: 'src-live-1',
    parentId: 'source_menu',
    role: 'live-choice',
    prompt: 'Which way?',
    choices: [choiceA, choiceB],
  }
  const sourceLiveDuplicate: SteamMenu = {
    scriptMenuId: 'src-live-2',
    parentId: 'source_menu',
    role: 'live-choice',
    prompt: 'Ignored prompt on historical',
    choices: [choiceB, choiceA],
  }
  const sourceEmptyLive: SteamMenu = {
    scriptMenuId: 'src-live-empty',
    parentId: 'source_menu',
    role: 'live-choice',
    choices: [],
  }
  const sourceHistorical: SteamMenu = {
    scriptMenuId: 'src-hist',
    parentId: 'source_menu',
    role: 'historical-choice',
    note: 'Should not be copied by condition fallback',
    choices: [{ index: 0, text: 'Other', nodeId: 'c' }],
  }
  const noteOnly: SteamMenu = {
    scriptMenuId: 'note-only',
    parentId: 'event_note',
    role: 'historical-choice',
    note: 'Visible via note',
    choices: [],
  }
  const menus = [
    ownHistorical,
    ownDuplicate,
    emptyOwn,
    sourceLive,
    sourceLiveDuplicate,
    sourceEmptyLive,
    sourceHistorical,
    noteOnly,
  ]

  // Own visible menus take precedence over conditionRef and are deduplicated.
  const condOwn = makeNode('cond_own', 'condition', { sectionId: 's', nodeId: 'source_menu' })
  assert.deepEqual(menusForNode(condOwn, menus), [ownHistorical])

  // Condition without visible own menus (empty own menu filtered out) falls back to source live-choice menus
  // rewritten as historical-choice, ignoring empty and non-live-choice source menus, and deduplicating results.
  const condFallback = makeNode('cond_fallback', 'condition', { sectionId: 's', nodeId: 'source_menu' })
  assert.deepEqual(menusForNode(condFallback, menus), [{ ...sourceLive, role: 'historical-choice' }])

  // Condition without conditionRef and non-condition nodes do not fall back.
  assert.deepEqual(menusForNode(makeNode('cond_fallback', 'condition'), menus), [])
  assert.deepEqual(menusForNode(makeNode('event_empty', 'event', { sectionId: 's', nodeId: 'source_menu' }), menus), [])

  // Note-only menus remain visible while completely empty menus are filtered out.
  assert.deepEqual(menusForNode(makeNode('event_note', 'event'), menus), [noteOnly])
})

test('menu deduplication ignores source metadata and preserves every visible difference', () => {
  const choice = { index: 0, text: 'Go', nodeId: 'a' }
  const other = { index: 1, text: 'Stay', nodeId: 'b' }
  const variant = { id: 'v', partnerNodeId: 'player', active: false, partner: 'A', choices: [choice, other] }
  const menu: SteamMenu = {
    scriptMenuId: 'first',
    parentId: 'parent',
    role: 'live-choice',
    choices: [choice, other],
    variants: [variant],
  }
  const duplicate = {
    ...menu,
    scriptMenuId: 'second',
    note: '',
    choices: [other, choice],
    variants: [{ ...variant, id: 'other', choices: [other, choice] }],
  }
  const kept = deduplicateVisibleMenus([menu, duplicate])
  assert.equal(kept.length, 1)
  assert.equal(kept[0], menu)
  const distinct: SteamMenu[] = [
    menu,
    { ...menu, role: 'historical' },
    { ...menu, prompt: 'Where?' },
    { ...menu, note: 'Note' },
    { ...menu, variantNote: 'Variant' },
    { ...menu, choices: [{ ...choice, index: 2 }, other] },
    { ...menu, choices: [{ ...choice, text: 'Leave' }, other] },
    { ...menu, choices: [{ ...choice, nodeId: 'c' }, other] },
    { ...menu, choices: [{ ...choice, extra: true }, other] },
    { ...menu, choices: [{ ...choice, outcome: { kind: 'retry', text: 'Again' } }, other] },
    { ...menu, choices: [{ ...choice, outcome: { kind: 'conditional-retry', text: 'Again' } }, other] },
    { ...menu, choices: [{ ...choice, outcome: { kind: 'retry', text: 'Repeat' } }, other] },
    { ...menu, variants: [{ ...variant, active: true }] },
    { ...menu, variants: [{ ...variant, prompt: 'Why?' }] },
    { ...menu, variants: [{ ...variant, partner: 'B' }] },
    { ...menu, variants: [{ ...variant, choices: [{ ...choice, nodeId: 'c' }, other] }] },
  ]
  assert.deepEqual(deduplicateVisibleMenus(distinct), distinct)
})
