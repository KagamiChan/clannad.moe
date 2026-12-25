import { test, expect, type APIRequestContext } from '@playwright/test'
import { readFileSync } from 'node:fs'
import { localeSeparator } from '@clannad/core/language'
import {
  chapterIds,
  chapterReading,
  checkHead,
  conflicting,
  decodeHtml,
  get,
  live,
  markdownLinks,
  nodeQuery,
  origin,
  prefixes,
  sections,
  unresolvedMarkup,
} from './http-helpers.ts'

for (const prefix of prefixes) {
  test('negotiates chapter representations in ' + prefix, async ({ request }) => {
    const path = '/guide/nagisa'
    const pathname = '/' + prefix + path
    const direct = await get(request, '/' + prefix + '/guide-markdown/nagisa', undefined, 'markdown')
    expect(await get(request, pathname, { Accept: 'text/markdown' }, 'markdown')).toBe(direct)
    for (const Accept of ['text/html', '*/*']) checkHead(await get(request, pathname, { Accept }), prefix, path)
  })
}

test('Markdown requests respect chapter aliases', async ({ request }) => {
  const options = { maxRedirects: 0, headers: { Accept: 'text/markdown' } }
  const redirect = await request.get('/en/guide/public' + nodeQuery, options)
  expect(redirect.status()).toBe(307)
  expect(redirect.headers().location).toBe('/en/guide/public/apr-14' + nodeQuery)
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
  if (sectionId === 'after-story' && prefix === 'en') {
    expect(decodeHtml(reading)).toMatch(/Ushio Ending/)
    expect(reading.replace(/<svg\b.*?<\/svg>/gs, '')).toMatch(/href="#after_story_1750"[^>]*>Ushio<\/a>/)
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
        if (title.trimEnd().endsWith(localeSeparator(prefix) + label) !== (badge === label))
          problems.push(node.id + ' badge')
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

  const ids = [...reading.matchAll(/<li id="([^"]+)"/g)].map((match) => match[1])
  const targets = [...markdown.matchAll(/<a id="([^"]+)"><\/a>/g)].map((match) => match[1])
  expect(targets, exportPath + ' Markdown anchor coverage').toEqual(ids)
  const nodes = [...markdown.matchAll(/^`([a-z0-9_]+)` · [^\n]+$/gm)].map((match) => match[1])
  expect(ids.length).toBeGreaterThan(0)
  expect(new Set(ids).size, pathname + ' anchor uniqueness').toBe(ids.length)
  expect(nodes, pathname + ' Markdown node coverage and order').toEqual(ids)
  return { exportPath, targets, skipped, links: markdownLinks(markdown) }
}

test('representative chapter exports match SSR order and resolve Markdown links across locales', async ({
  request,
}) => {
  const smokeChapters = ['public/apr-20', 'fuuko', 'after-story']
  const validExportPaths = new Set(
    prefixes.flatMap((prefix) => chapterIds.map((id) => '/' + prefix + '/guide-markdown/' + id)),
  )
  const anchors = new Map<string, Set<string>>()
  const chapterLinks = new Set<string>()
  const skipped = new Set<string>()
  for (const sectionId of smokeChapters) {
    await test.step(sectionId, async () => {
      const chapters = await Promise.all(prefixes.map((prefix) => checkChapterExport(request, prefix, sectionId)))
      for (const chapter of chapters) {
        anchors.set(chapter.exportPath, new Set(chapter.targets))
        for (const link of chapter.links) chapterLinks.add(link)
        for (const id of chapter.skipped) skipped.add(id)
      }
    })
  }
  expect(skipped.size, 'Representative chapters qualify skipped answers across locales').toBeGreaterThan(0)
  const broken = [...chapterLinks].filter((link) => {
    const target = new URL(link)
    if (target.origin !== origin || !validExportPaths.has(target.pathname)) return true
    const ids = anchors.get(target.pathname)
    return Boolean(ids && target.hash && !ids.has(decodeURIComponent(target.hash.slice(1))))
  })
  expect(broken, 'Unresolved Markdown links').toEqual([])
})
