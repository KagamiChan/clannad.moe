import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { presentChapter } from '../../packages/web/src/presentation.ts'
import { routeTextResolver, liveChoiceNodes, localizeSection } from '../../packages/web/src/localize-guide.ts'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { test } from 'vitest'
import { resolveChoiceLabel, resolveCommentTitle } from '@clannad/core/choice-ref'
import { selectSegmentText } from '../../packages/web/src/comment-template.ts'
import { createSearcher, resultContext, visibleResults } from '../../packages/web/src/search-match.ts'
import {
  hydrateSearchIndex,
  searchLocales,
  type CompactSearchIndex,
  type SearchDoc,
  type SearchIndex,
} from '../../packages/web/src/search-types.ts'
import { generateSearchIndexes, serializeSearchIndex } from '../web/generate-search.ts'
import {
  guide,
  eventMarks,
  menuTable,
  buildNodeIndex,
  numberedEndingPattern,
  readLocale,
  liveChoices,
  sections,
  commentContext,
} from './guide-fixture.ts'

const searchIndexes = generateSearchIndexes(guide)
const searchers = {
  zh: createSearcher(searchIndexes.zh),
  en: createSearcher(searchIndexes.en),
  ja: createSearcher(searchIndexes.ja),
}

function searchableCopy(doc: SearchDoc): string {
  return [doc.text, ...(doc.fields ?? []).map((field) => field.text)].join('\n')
}

test('search indexes comment templates and their reference targets in every chapter', () => {
  for (const lang of searchLocales) {
    const nodeIndex = buildNodeIndex(lang)
    const core = readLocale(lang, 'core.json').values
    const docs = searchIndexes[lang].docs
    const byNode = new Map(docs.map((doc) => [doc.sectionId + '/' + doc.nodeId, doc]))
    const routeText = routeTextResolver(core)
    for (const section of sections) {
      for (const node of section.nodes) {
        const comment = node.comment
        if (!comment || (!comment.selectId && !comment.selectRefs?.length)) continue
        const doc = byNode.get(section.sectionId + '/' + node.id)
        assert.ok(doc, `${lang} search doc missing ${section.sectionId}/${node.id}`)
        assert.doesNotMatch(
          searchableCopy(doc),
          /\{\d+\}|<\/?(?:blue|red)>/,
          `${lang} search doc ${section.sectionId}/${node.id} keeps template markup`,
        )
        for (const ref of comment.selectRefs ?? []) {
          const expected = ref.kind === 'node' ? nodeIndex[ref.nodeId]?.text : routeText(ref.routeId)
          assert.ok(expected, `${lang} ${section.sectionId}/${node.id} cannot resolve ${ref.kind} ref`)
          assert.ok(
            doc.text === expected || doc.fields?.some((f) => f.text === expected),
            `${lang} search doc ${section.sectionId}/${node.id} misses resolved text ${expected}`,
          )
        }
      }
    }
  }
})

test('chapter search follows reading order and indexes events, formulas and localized notes', () => {
  const choices = liveChoiceNodes(menuTable)
  for (const lang of searchLocales) {
    const context = commentContext(lang)
    const docs = new Map(searchIndexes[lang].docs.map((doc) => [doc.nodeId, doc]))
    for (const section of sections) {
      const { values } = readLocale(lang, 'sections/' + section.sectionId + '.json')
      const localized = localizeSection(section, values, {
        ...context,
        choices,
        liveMenuIds: [...liveChoices],
      })
      const { reading, attribution } = presentChapter(localized, eventMarks)
      const chapter = searchIndexes[lang].docs.filter((doc) => doc.sectionId === section.sectionId)
      assert.deepEqual(
        chapter.map((doc) => doc.nodeId),
        reading.map((node) => node.id),
        section.sectionId,
      )
      for (const node of localized.nodes) {
        const doc = docs.get(node.id)!
        if (doc) assert.deepEqual(doc.eventMarks ?? [], attribution.eventMarksByNode.get(node.id) ?? [], node.id)
        if (node.conditionFormula) {
          const copy = searchableCopy(doc)
          assert.doesNotMatch(copy, /\{\d+\}|<\/?(?:blue|red)>/)
          for (const rule of node.formulaRules!) {
            for (const part of rule.segments) {
              if (part.kind === 'ref' && part.ref.kind === 'node')
                assert.ok(copy.includes(context.nodeIndex.get(part.ref.nodeId)!.text), node.id + ' ' + part.ref.nodeId)
            }
          }
        }
        function indexed(kind: 'comment' | 'caution' | 'note', text: string) {
          if (!text.trim() || text === doc.text) return
          assert.ok(
            doc.fields?.some((field) => field.text === text),
            lang + '/' + node.id + ' ' + kind,
          )
        }
        const comment = node.comment
        if (comment) {
          indexed('comment', comment.summary)
          indexed('comment', selectSegmentText(comment.selectSegments))
          indexed('caution', comment.cautionSegments ? selectSegmentText(comment.cautionSegments) : comment.caution)
        }
        for (const note of node.asideNotes ?? []) indexed('note', note)
        for (const row of node.formulaRules ?? []) {
          if (row.kind === 'outcome') indexed('comment', selectSegmentText(row.segments))
        }
      }
    }
  }
})

test('search preserves chapter ownership and localized and Chinese option labels', () => {
  const zh = buildNodeIndex('zh')
  for (const lang of searchLocales) {
    const index = searchIndexes[lang]
    assert.equal(index.schemaVersion, 8)
    assert.equal(index.lang, lang)
    const docs = new Map(index.docs.map((doc) => [doc.nodeId, doc]))
    assert.equal(docs.size, index.docs.length)
    for (const section of sections) {
      const options = new Set<string>()
      for (const node of section.nodes) {
        if (node.visibility !== 'hidden') assert.equal(docs.get(node.id)?.sectionId, section.sectionId, node.id)
        if (node.kind === 'option') options.add(node.id)
      }
      for (const { from, to } of section.edges) {
        const parent = docs.get(from)
        const child = docs.get(to)
        if (!parent || !child || !options.has(to)) continue
        for (const text of new Set([child.text, zh[to].text])) {
          if (text === parent.text) continue
          assert.ok(
            parent.fields?.some((f) => f.kind === 'successor' && f.text === text),
            `${lang} ${from} missing successor ${section.sectionId}/${to} (${text})`,
          )
        }
      }
    }
  }
})

test('menu labels resolve canonical nodes except for a retained occurrence override', () => {
  const index = new Map([
    ['apr22_0860', { text: '帮忙' }],
    ['apr24_0030', { text: '看窗外' }],
  ])
  assert.equal(resolveChoiceLabel({}, index, { nodeId: 'apr22_0860', textId: 'menu.override' }), '帮忙')
  assert.equal(
    resolveChoiceLabel({ 'menu.override': '帮他' }, index, { nodeId: 'apr22_0860', textId: 'menu.override' }),
    '帮他',
  )
  assert.equal(resolveChoiceLabel({ 'menu.shared': '去' }, index, { textId: 'menu.shared' }), '去')
  assert.equal(resolveChoiceLabel({}, index, { nodeId: 'missing' }), undefined)
})

test('comment titles fall back to the node label only when omitted', () => {
  assert.equal(resolveCommentTitle({}, {}, '帮忙'), '帮忙')
  assert.equal(
    resolveCommentTitle({ 'node.x.comment.title': '帮他' }, { titleId: 'node.x.comment.title' }, '帮忙'),
    '帮他',
  )
})

test('numbered ending full names resolve through the search index', () => {
  for (const lang of searchLocales) {
    const nodeIndex = buildNodeIndex(lang)
    const numbered = Object.entries(nodeIndex).filter(([, entry]) => numberedEndingPattern.test(entry.text))
    assert.ok(numbered.length > 0, `${lang} has numbered ending records`)
    for (const [nodeId, entry] of numbered) {
      const results = searchers[lang](entry.text)
      assert.ok(
        results.some((doc) => doc.sectionId === entry.sectionId && doc.nodeId === nodeId),
        `${lang} ${entry.text} should find ${entry.sectionId}/${nodeId}`,
      )
    }
  }
})

test('neutral search finds both Fuko truth choices and favors the affirmative choice', () => {
  const hits = searchers.en('truth')
  const affirmative = hits.findIndex((doc) => doc.sectionId === 'fuuko' && doc.nodeId === 'fuuko_0240')
  const negative = hits.findIndex((doc) => doc.sectionId === 'fuuko' && doc.nodeId === 'fuuko_0250')
  assert.ok(affirmative >= 0, 'truth should find Tell her the truth')
  assert.ok(negative > affirmative, "truth should find Don't tell her the truth below the affirmative choice")

  const explicitNegation = searchers.en("Don't tell her the truth")
  assert.equal(explicitNegation[0]?.nodeId, 'fuuko_0250')
  assert.ok(!explicitNegation.some((doc) => doc.nodeId === 'fuuko_0240'))
})

test('Spotlight ranks the playable choice before downstream checks', () => {
  const hits = searchers.zh('抱住她')
  assert.equal(hits[0].kind, 'option')
  assert.equal(hits[0].nodeId, 'apr24_0800')
  assert.equal(hits[1].nodeId, 'apr24_0780')
  assert.ok(hits.some((hit) => hit.kind === 'condition_branch'))
})

test('Spotlight pins route queries above cards and demotes condition branches', () => {
  for (const [lang, query] of [
    ['zh', '智代线'],
    ['zh', '智代路线'],
    ['en', 'Tomoyo route'],
    ['en', 'Tomoyo’s route'],
    ['ja', '智代ルート'],
  ] as const) {
    const matches = searchers[lang](query)
    const { hits } = visibleResults(matches, '', false, false)
    assert.equal(hits[0].kind, 'route')
    assert.equal(hits[0].sectionId, 'tomoyo')
    assert.equal(hits[0].routeLabel, searchIndexes[lang].sections.tomoyo.route)
    assert.doesNotMatch(hits[1].kind, /^condition/)
    assert.equal(visibleResults(matches, 'condition_branch', false, false).hits[0].kind, 'condition_branch')
  }
})

test('short character route aliases pin route jump cards and qualify route endings', () => {
  for (const [lang, query, route] of [
    ['zh', '杏线', 'fujibayashi'],
    ['ja', '杏ルート', 'fujibayashi'],
    ['zh', '椋线', 'fujibayashi'],
    ['ja', '椋ルート', 'fujibayashi'],
    ['zh', '藤林线', 'fujibayashi'],
    ['zh', '美佐枝线', 'misae'],
    ['ja', '美佐枝ルート', 'misae'],
    ['zh', '胜平线', 'kappei'],
    ['ja', '勝平ルート', 'kappei'],
    ['zh', '春原线', 'sunohara'],
    ['ja', '春原ルート', 'sunohara'],
    ['en', 'Koumura route', 'nagisa'],
    ['zh', '幸村线', 'nagisa'],
    ['ja', '幸村ルート', 'nagisa'],
  ] as const) {
    const matches = searchers[lang](query)
    const { hits } = visibleResults(matches, '', false, false)
    assert.equal(hits[0]?.kind, 'route', `${lang} "${query}" should return a route jump card at index 0`)
    assert.equal(hits[0]?.sectionId, route, `${lang} "${query}" should target ${route}`)
    assert.equal(hits[0]?.routeLabel, searchIndexes[lang].sections[route].route)
  }

  for (const [lang, query] of [
    ['zh', '春原 Good Ending'],
    ['ja', '春原 グッドエンド'],
  ] as const) {
    const hits = searchers[lang](query)
    const targetRank = hits.findIndex((hit) => hit.sectionId === 'sunohara' && hit.nodeId === 'sunohara_0560')
    const crossRouteRank = hits.findIndex((hit) => hit.routeId !== 'sunohara')
    assert.ok(targetRank >= 0 && targetRank < 3, `${lang} "${query}" ranked sunohara_0560 at ${targetRank}`)
    assert.ok(
      crossRouteRank === -1 || targetRank < crossRouteRank,
      `${lang} "${query}" ranked cross-route card at ${crossRouteRank} before sunohara_0560 at ${targetRank}`,
    )
  }
})

test('route-suffixed queries strip qualifiers at query boundaries without breaking literal matches', () => {
  for (const [lang, query, nodeId] of [
    ['en', 'Fuko route massage her nose', 'fuuko_0800'],
    ['en', 'Fuko’s route April 30 massage her nose', 'fuuko_0800'],
    ['en', 'massage her nose Fuko route', 'fuuko_0800'],
    ['en', 'Tomoyo route good ending', 'tomoyo_0950'],
    ['en', 'Tomoyo’s route good ending', 'tomoyo_0950'],
    ['en', 'good ending Tomoyo’s route', 'tomoyo_0950'],
    ['en', 'Kyou route bad ending', 'fujibayashi_0060'],
    ['zh', '智代线 Good Ending', 'tomoyo_0950'],
    ['zh', '智代路线 Good Ending', 'tomoyo_0950'],
    ['zh', 'Good Ending 智代线', 'tomoyo_0950'],
    ['ja', '風子ルート 鼻を揉む', 'fuuko_0800'],
    ['ja', '鼻を揉む 風子ルート', 'fuuko_0800'],
    ['ja', '智代ルート グッドエンド', 'tomoyo_0950'],
    ['ja', '渚ルート グッドエンド', 'nagisa_2010'],
    ['en', 'Cleared Misae’s route', 'tomoyo_0900'],
    ['en', 'Nagisa’s True Ending', 'after_story_1740'],
  ] as const) {
    assert.equal(searchers[lang](query)[0]?.nodeId, nodeId, `${lang}: ${query}`)
  }
  assert.deepEqual(searchers.en('Fuko routes massage her nose'), [])
  assert.deepEqual(searchers.en('notfuko route massage her nose'), [])
})

test('non-possessive English queries rank possessive endings and Light Orbs first', () => {
  for (const [query, nodeId] of [
    ['Nagisa True Ending', 'after_story_1740'],
    ['Akio Good Ending', 'after_story_0590'],
    ['Kyou Good Ending', 'fujibayashi_0680'],
    ['Koumura Good Ending', 'nagisa_1710'],
    ['Kyou route Good Ending', 'fujibayashi_0680'],
    ['Koumura route Good Ending', 'nagisa_1710'],
    ['Ryou Good Ending', 'fujibayashi_0490'],
    ['Ryou route Good Ending', 'fujibayashi_0490'],
    ['Nagisa Good Ending', 'nagisa_2010'],
    ['Nagisa route Good Ending', 'nagisa_2010'],
    ['Tomoyo Light Orb', 'tomoyo_0940'],
    ['Misae Light Orb', 'tomoyo_0930'],
    ['Fuko Light Orb', 'after_story_1830'],
    ['Sanae Light Orb', 'after_story_0630'],
    ['Yoshino Light Orb', 'after_story_0970'],
    ['Kouko Light Orb', 'after_story_1840'],
    ['Sunohara siblings’ Good Ending 1', 'sunohara_0560'],
    ['Sunohara siblings Good Ending 1', 'sunohara_0560'],
  ] as const) {
    assert.equal(searchers.en(query)[0]?.nodeId, nodeId, `en: ${query}`)
  }
})

test('full route names disambiguate short ending titles without catalog entries', () => {
  const find = (index: SearchIndex) =>
    createSearcher({
      ...index,
      docs: index.docs.filter((doc) => doc.kind === 'quit').map((doc) => ({ ...doc, fields: [] })),
      aggregates: [],
    })
  const endings = { en: find(searchIndexes.en), zh: find(searchIndexes.zh), ja: find(searchIndexes.ja) }
  for (const [lang, query, nodeId] of [
    ['en', 'Kyou Fujibayashi Good Ending', 'fujibayashi_0680'],
    ['en', 'Kyou Fujibayashi route Good Ending', 'fujibayashi_0680'],
    ['en', 'Toshio Koumura Good Ending', 'nagisa_1710'],
    ['zh', '藤林杏 Good Ending', 'fujibayashi_0680'],
    ['zh', '幸村俊夫 Good Ending', 'nagisa_1710'],
    ['ja', '藤林杏ルート グッドエンド', 'fujibayashi_0680'],
    ['ja', '幸村俊夫ルート グッドエンド', 'nagisa_1710'],
  ] as const) {
    assert.equal(endings[lang](query)[0]?.nodeId, nodeId, `${lang}: ${query}`)
  }
})

test('multi-character route ending queries prefer the requested character across locales', () => {
  for (const [lang, query, nodeId] of [
    ['en', 'Kyou Good Ending', 'fujibayashi_0680'],
    ['en', 'Kyou route Good Ending', 'fujibayashi_0680'],
    ['en', 'Ryou route Good Ending', 'fujibayashi_0490'],
    ['en', 'Koumura Good Ending', 'nagisa_1710'],
    ['en', 'Koumura route Good Ending', 'nagisa_1710'],
    ['en', 'Nagisa route Good Ending', 'nagisa_2010'],
    ['zh', '幸村线 Good Ending', 'nagisa_1710'],
    ['zh', '渚线 Good Ending', 'nagisa_2010'],
    ['zh', '杏线 Good Ending', 'fujibayashi_0680'],
    ['zh', '椋线 Good Ending', 'fujibayashi_0490'],
    ['ja', '幸村ルート グッドエンド', 'nagisa_1710'],
    ['ja', '渚ルート グッドエンド', 'nagisa_2010'],
    ['ja', '杏ルート グッドエンド', 'fujibayashi_0680'],
    ['ja', '椋ルート グッドエンド', 'fujibayashi_0490'],
  ] as const) {
    assert.equal(searchers[lang](query)[0]?.nodeId, nodeId, `${lang}: ${query}`)
  }
})

test('numbered titles match possessives with or without the apostrophe or suffix', () => {
  for (const query of ["Tomoyo's 64-hit combo", 'Tomoyo 64-hit combo', 'Tomoyos 64-hit combo']) {
    assert.ok(
      searchers.en(query).some((hit) => hit.nodeId === 'tomoyo_0520' && hit.rank === 0),
      query,
    )
  }
})

test('possessive normalization preserves contractions and negation filtering', () => {
  for (const query of ["Don't tell her the truth", 'Dont tell her the truth']) {
    const hits = searchers.en(query)
    assert.equal(hits[0]?.nodeId, 'fuuko_0250', query)
    assert.ok(!hits.some((doc) => doc.nodeId === 'fuuko_0240'), query)
  }
  for (const query of ["Don't help", 'Dont help']) {
    const hits = searchers.en(query)
    assert.equal(hits[0]?.nodeId, 'apr22_0870', query)
    assert.ok(!hits.some((doc) => doc.nodeId === 'apr22_0860'), query)
  }
  assert.ok(searchers.en("It's").length > 0)
  assert.ok(searchers.en("Let's").length > 0)
})

test('Spotlight sorts and filters before capping and groups without losing relevance within routes', () => {
  const matches = searchers.en('Fuko')
  assert.ok(matches.length > 60)
  const ranked = matches.slice(0, 60)
  assert.deepEqual(visibleResults(matches, '', false, false).hits, ranked)
  const story = visibleResults(matches, '', true, false)
  assert.deepEqual(story.hits, [...matches].sort((a, b) => a.order - b.order).slice(0, 60))
  const events = matches.filter((hit) => hit.kind === 'event')
  assert.ok(events.some((hit) => !ranked.includes(hit)))
  assert.deepEqual(visibleResults(matches, 'event', false, false), { total: events.length, hits: events.slice(0, 60) })
  const routes = [...new Set(ranked.map((hit) => hit.routeId))]
  assert.ok(routes.length > 1)
  assert.deepEqual(
    visibleResults(matches, '', false, true).hits,
    routes.flatMap((route) => ranked.filter((hit) => hit.routeId === route)),
  )
})

test('Spotlight distinguishes repeated cards within every section in all locales', () => {
  for (const lang of searchLocales) {
    const { docs, sections } = searchIndexes[lang]
    const seen = new Set<string>()
    for (const [order, doc] of docs.entries()) {
      const { routeId, route, title } = sections[doc.sectionId]
      const hit = { ...doc, order, score: 0, rank: 0, routeId, routeLabel: route, sectionTitle: title }
      const key = JSON.stringify([doc.sectionId, doc.kind, doc.text, resultContext(hit)])
      assert.ok(!seen.has(key), lang + '/' + doc.nodeId + ' repeats ' + key)
      seen.add(key)
    }
    for (const ids of [
      ['apr26_0140', 'apr26_0220'],
      ['apr26_0120', 'apr26_0200'],
    ]) {
      const query = docs.find((doc) => doc.nodeId === ids[0])!.text
      const hits = searchers[lang](query).filter((hit) => ids.includes(hit.nodeId))
      assert.equal(hits.length, 2)
      for (const hit of hits) {
        assert.ok(hit.parent)
        assert.ok(resultContext(hit).includes(hit.parent))
      }
      assert.equal(new Set(hits.map((hit) => resultContext(hit))).size, 2)
    }
  }
})

test('generated search preserves card labels and is byte-for-byte deterministic', () => {
  const generatedAgain = generateSearchIndexes()
  for (const lang of searchLocales) {
    const prior = Object.fromEntries(
      Object.entries(buildNodeIndex(lang)).map(([id, { sectionId, text }]) => [id, { sectionId, text }]),
    )
    const actual = Object.fromEntries(
      searchIndexes[lang].docs.map(({ sectionId, nodeId, text }) => [nodeId, { sectionId, text }]),
    )
    assert.deepEqual(actual, prior, lang)
    assert.equal(serializeSearchIndex(generatedAgain[lang]), serializeSearchIndex(searchIndexes[lang]), lang)
  }
})

test('search alias validation rejects stale or malformed targets', () => {
  const validate = (value: unknown) =>
    loadGuide((file) => (file === 'search-aliases.json' ? value : readGuideJson(file)))
  assert.throws(() => validate({ routes: { misspelled: ['ふうこ'] }, cards: [] }), /alias route/)
  assert.throws(
    () =>
      validate({
        routes: {},
        cards: [{ sectionId: 'kappei', nodeId: 'fuuko_0800', aliases: ['鼻を揉む'] }],
      }),
    /alias target/,
  )
})

type SearchBenchmarkCase = {
  category: string
  lang: (typeof searchLocales)[number]
  query: string
  expected: [sectionId: string, nodeId: string][]
  top?: 1 | 3
  reject?: string[]
}

test('search keeps calendar context compact without shortening route entry titles', () => {
  for (const lang of searchLocales) {
    const docs = new Map(searchIndexes[lang].docs.map((doc) => [doc.nodeId, doc]))
    for (const { nodes } of sections) {
      for (const node of nodes) {
        if (node.kind !== 'date') continue
        const doc = docs.get(node.id)!
        const date = /\d/.test(doc.text) ? doc.text.split(lang === 'en' ? ' · ' : ' ').at(-1) : undefined
        assert.equal(doc.date, date, lang + ' ' + node.id)
      }
    }
    assert.equal(docs.get('misae_0020')!.date, lang === 'en' ? 'April 21' : '4月21日')
  }
  for (const query of ['4月21日', '美佐枝线']) {
    assert.ok(
      searchers.zh(query).some((hit) => hit.nodeId === 'misae_0010'),
      query,
    )
  }
})

test('labeled multilingual search benchmark', () => {
  const cases = JSON.parse(
    fs.readFileSync(new URL('./fixtures/search-benchmark.json', import.meta.url), 'utf8'),
  ) as SearchBenchmarkCase[]
  const releasedSearchers = Object.fromEntries(
    searchLocales.map((lang) => [
      lang,
      createSearcher(hydrateSearchIndex(JSON.parse(serializeSearchIndex(searchIndexes[lang])) as CompactSearchIndex)),
    ]),
  )
  const totals = new Map<string, { count: number; top1: number; top3: number }>()
  for (const { category, lang, query, expected, top, reject } of cases) {
    const hits = releasedSearchers[lang](query)
    const rank = expected.length
      ? hits.findIndex((hit) => expected.some(([section, node]) => hit.sectionId === section && hit.nodeId === node))
      : hits.length
        ? -1
        : 0
    const row = totals.get(category) ?? { count: 0, top1: 0, top3: 0 }
    row.count++
    if (rank === 0) row.top1++
    if (rank >= 0 && rank < 3) row.top3++
    totals.set(category, row)
    const summary = `${category} ${lang} "${query}" returned ${hits
      .slice(0, 3)
      .map((hit) => hit.nodeId)
      .join(', ')}`
    assert.ok(rank >= 0 && rank < (top ?? 1), summary)
    assert.ok(!hits.some((hit) => reject?.includes(hit.nodeId)), summary + ' with a rejected near-neighbor')
  }
  for (const [category, { count, top1, top3 }] of totals) {
    console.info(`${category}: top-1 ${top1}/${count}, top-3 ${top3}/${count}`)
  }
})

test('localized ending and Light Orb titles are searchable', () => {
  assert.ok(searchers.en('Nagisa’s True Ending').some((d) => d.nodeId === 'after_story_1740'))
  assert.ok(searchers.en('Light Orb').some((d) => d.nodeId === 'tomoyo_0940'))
  assert.ok(searchers.ja('バッドエンド').some((d) => d.nodeId === 'tomoyo_0470'))
  assert.ok(searchers.ja('共通バッドエンド').some((d) => d.nodeId === 'misae_0150'))
  assert.ok(searchers.zh('光').some((d) => d.nodeId === 'tomoyo_0940'))
  assert.ok(searchers.ja('「光」').some((d) => d.nodeId === 'tomoyo_0940'))
})

test('released indexes rank route spellings and the Master achievement in every locale', () => {
  for (const lang of searchLocales) {
    const find = createSearcher(
      hydrateSearchIndex(JSON.parse(serializeSearchIndex(searchIndexes[lang])) as CompactSearchIndex),
    )
    for (const [query, section] of [
      ['AFTERSTORY', 'after-story'],
      ['Fūko', 'fuuko'],
      ['Ryo', 'fujibayashi'],
      ['Yohei', 'sunohara'],
      ['じゅうげきせん', 'gunfight'],
    ]) {
      assert.equal(find(query)[0]?.sectionId, section, lang + ': ' + query)
    }
    for (const query of ['Master', '大师', 'マスター']) {
      assert.equal(find(query)[0]?.nodeId, 'fuuko_0850', lang + ': ' + query)
    }
    const orb = find({ zh: '光玉', ja: '光の玉', en: 'light orb' }[lang])
    assert.ok(orb.slice(0, 60).some((hit) => hit.nodeId === 'after_story_1812'))
    assert.ok(find('光玉').some((hit) => hit.nodeId === 'after_story_1812'))
    assert.ok(find(lang === 'en' ? 'Ushio' : '汐').some((hit) => hit.nodeId === 'after_story_0800'))
    assert.ok(find('AFTERSTORY').some((hit) => hit.parent))
    assert.ok(find('4/20').some((hit) => hit.date))
  }
})

test('glossary alternate spellings resolve to their target routes in released search indexes', () => {
  // Alternate spellings listed in docs/glossary.md (arc aliases on line 19 and character spellings on line 80).
  const glossaryAliases = [
    ['After Story', 'after-story'],
    ['后日谈', 'after-story'],
    ['後日談', 'after-story'],
    ['アフターストーリー', 'after-story'],
    ['Kyo', 'fujibayashi'],
    ['Fuuko', 'fuuko'],
    ['Yukimura', 'nagisa'],
  ] as const
  for (const lang of searchLocales) {
    const find = createSearcher(
      hydrateSearchIndex(JSON.parse(serializeSearchIndex(searchIndexes[lang])) as CompactSearchIndex),
    )
    for (const [query, section] of glossaryAliases) {
      const top = find(query)[0]
      assert.equal(top?.kind, 'route', `${lang}: ${query} should rank a route result first`)
      assert.equal(top?.sectionId, section, `${lang}: ${query} should resolve to ${section}`)
    }
  }
})

test('serialized search indexes omit unread provenance keys and duplicate body texts', () => {
  const bodyKinds = new Set(['condition', 'comment', 'caution', 'note', 'successor', 'reference'])
  for (const lang of searchLocales) {
    const compact = JSON.parse(serializeSearchIndex(searchIndexes[lang])) as CompactSearchIndex
    assert.equal(compact.schemaVersion, 8)
    const parsed = hydrateSearchIndex(compact)
    assert.equal(parsed.schemaVersion, 8)
    for (const doc of [...parsed.docs, ...parsed.aggregates]) {
      assert.ok(!('parentNodeId' in doc), `${lang}/${doc.nodeId} unexpectedly contains parentNodeId`)
      assert.ok(!('dateNodeId' in doc), `${lang}/${doc.nodeId} unexpectedly contains dateNodeId`)
      if (doc.ancestors) {
        for (const entry of doc.ancestors) {
          assert.equal(typeof entry, 'string', `${lang}/${doc.nodeId} ancestor must be a string`)
        }
      }
      const seenBodyTexts = new Set<string>()
      for (const field of doc.fields ?? []) {
        assert.ok(!('source' in field), `${lang}/${doc.nodeId} field unexpectedly contains source`)
        if (bodyKinds.has(field.kind)) {
          assert.ok(
            !seenBodyTexts.has(field.text),
            `${lang}/${doc.nodeId} repeats body text (${field.kind}): ${field.text}`,
          )
          seenBodyTexts.add(field.text)
        }
      }
    }
  }
})

test('all Steam titles, minigame aliases and ending fields reach their declared destinations', () => {
  for (const lang of searchLocales) {
    const catalog = guide.catalogs[lang]
    const raw = searchers[lang]
    const minigame = { zh: '小游戏', en: 'minigame', ja: 'ミニゲーム' }[lang]
    assert.equal(guide.achievements.length, 22)
    assert.equal(searchIndexes[lang].aggregates.length, 3)
    for (const item of guide.achievements) {
      const { title, description } = catalog.achievements[item.id]
      const destination = item.kind === 'target' ? item.targetId : item.kind === 'prologue' ? item.nodeId : undefined
      const owns = (hit: SearchDoc) =>
        destination
          ? hit.nodeId === destination
          : hit.kind === 'achievement' && hit.achievementId === item.id && !hit.nodeId && !hit.sectionId
      for (const query of [title, description]) {
        assert.ok(raw(query).some(owns), lang + ' ' + query)
      }
    }
    assert.equal(raw(minigame)[0]?.nodeId, 'gunfight_0760')
    const endings = Object.entries(guide.buildNodeIndex(lang)).filter(([, entry]) => entry.endingMeta)
    assert.equal(endings.length, 51)
    for (const [id, entry] of endings) {
      const { safeTag, guideNote } = entry.endingMeta!
      for (const text of [safeTag, guideNote]) {
        assert.ok(
          raw(text).some((hit) => hit.nodeId === id),
          lang + '/' + id + ' ' + text,
        )
      }
    }
    console.info(lang + ': 22 achievements, ' + endings.length + ' ending owners')
  }
})

test('deferred snippet generation only computes previews for visible results', () => {
  const matches = searchers.en('a')
  assert.ok(matches.length > 60)
  assert.equal(
    matches.filter((hit) => hit.snippet !== undefined).length,
    0,
    'createSearcher must not eagerly compute snippets',
  )

  const visible = visibleResults(matches, '', false, false)
  assert.equal(visible.total, matches.length)
  assert.equal(visible.hits.length, 60)
  assert.ok(
    matches.filter((hit) => hit.snippet !== undefined).length <= 60,
    'visibleResults must materialize snippets for at most 60 results',
  )

  // Verify a query with > 60 matches and snippet-bearing visible hits ("the")
  // only materializes snippets for the visible slice and leaves non-visible hits uncomputed.
  const theMatches = searchers.en('the')
  assert.ok(theMatches.length > 60)
  assert.equal(theMatches.filter((hit) => hit.snippet !== undefined).length, 0)
  const theVisible = visibleResults(theMatches, '', false, false)
  const materializedDefault = theMatches.filter((hit) => hit.snippet !== undefined)
  assert.ok(materializedDefault.length > 0 && materializedDefault.length <= 60)
  const visibleSet = new Set(theVisible.hits)
  for (const hit of theMatches) {
    if (!visibleSet.has(hit)) {
      assert.equal(hit.snippet, undefined, `non-visible hit ${hit.nodeId} must not compute a snippet`)
    }
  }

  // Verify switching to story order, kind filter, or grouped view produces identical snippets
  // and keeps long clause previews intact.
  const routeMatches = searchers.en('route')
  assert.equal(routeMatches.filter((hit) => hit.snippet !== undefined).length, 0)
  const routeVisible = visibleResults(routeMatches, '', false, false)
  assert.ok(
    routeVisible.hits.some((hit) => hit.snippet?.includes('…')),
    'long snippets must still be truncated',
  )

  for (const [kind, story, grouped] of [
    ['', true, false],
    ['', false, true],
    ['event', false, false],
  ] as const) {
    const fresh = searchers.en('a')
    const slice = visibleResults(fresh, kind, story, grouped)
    const reused = visibleResults(matches, kind, story, grouped)
    assert.equal(reused.total, slice.total, `${kind}/${story}/${grouped} total`)
    assert.deepEqual(
      reused.hits.map((hit) => ({ id: hit.achievementId || hit.nodeId || hit.routeId, snippet: hit.snippet })),
      slice.hits.map((hit) => ({ id: hit.achievementId || hit.nodeId || hit.routeId, snippet: hit.snippet })),
      `${kind}/${story}/${grouped} hits and snippets`,
    )
    assert.ok(fresh.filter((hit) => hit.snippet !== undefined).length <= 60)
  }
})
