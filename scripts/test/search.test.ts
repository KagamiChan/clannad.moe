import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { presentChapter } from '../../packages/web/src/presentation.ts'
import { visibleBadge } from '../../packages/web/src/visibility.ts'
import { routeTextResolver, liveChoiceNodes, localizeSection } from '../../packages/web/src/localize-guide.ts'
import type { NeutralSection } from '@clannad/core/types'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { test } from 'vitest'
import { resolveChoiceLabel, resolveCommentTitle } from '@clannad/core/choice-ref'
import { selectSegmentText } from '../../packages/web/src/comment-template.ts'
import { createSearcher, resultContext, visibleResults } from '../../packages/web/src/search-match.ts'
import { searchLocales, type SearchDoc, type SearchIndex } from '../../packages/web/src/search-types.ts'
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
          const source = ref.kind === 'node' ? ref.sectionId + '/' + ref.nodeId : 'route.' + ref.routeId
          assert.ok(
            doc.text === expected ||
              doc.fields?.some((f) => f.kind === 'reference' && f.source === source && f.text === expected),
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
            doc.fields?.some((field) => field.kind === kind && field.text === text),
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

test('search preserves chapter ownership and localized and Chinese option labels with provenance', () => {
  const zh = buildNodeIndex('zh')
  for (const lang of searchLocales) {
    const index = searchIndexes[lang]
    assert.equal(index.schemaVersion, 5)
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
        const source = section.sectionId + '/' + to
        for (const text of new Set([child.text, zh[to].text])) {
          if (text === parent.text) continue
          assert.ok(
            parent.fields?.some((f) => f.kind === 'successor' && f.source === source && f.text === text),
            `${lang} ${from} missing successor ${source} (${text})`,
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
    ['en', 'Tomoyo route'],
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

const hiddenTitle = { zh: '剧透已隐藏', en: 'Spoiler hidden', ja: 'ネタバレ非表示' }

test('Spotlight distinguishes repeated cards within every section in all locales', () => {
  for (const lang of searchLocales) {
    const hidden = hiddenTitle[lang]
    const { docs, sections, publicDocs } = searchIndexes[lang]
    const seen = new Set<string>()
    for (const [order, doc] of docs.entries()) {
      const { routeId, route, title } = sections[doc.sectionId]
      const hit = { ...doc, order, score: 0, rank: 0, routeId, routeLabel: route, sectionTitle: title }
      for (const shield of [false, true]) {
        const key = JSON.stringify([shield, doc.sectionId, doc.kind, doc.text, resultContext(hit, hidden, shield)])
        assert.ok(!seen.has(key), lang + '/' + doc.nodeId + ' repeats ' + key)
        seen.add(key)
      }
    }
    const projected = new Set<string>()
    for (const entry of publicDocs) {
      const doc = typeof entry === 'number' ? docs[entry] : entry
      const { route, title } = sections[doc.sectionId]
      const key = JSON.stringify([
        doc.sectionId,
        doc.kind,
        doc.text,
        resultContext({ ...doc, routeLabel: route, sectionTitle: title }, hidden, true),
      ])
      assert.ok(!projected.has(key), lang + '/' + doc.nodeId + ' repeats ' + key)
      projected.add(key)
    }
    for (const ids of [
      ['apr26_0140', 'apr26_0220'],
      ['apr26_0120', 'apr26_0200'],
    ]) {
      const query = docs.find((doc) => doc.nodeId === ids[0])!.text
      const hits = searchers[lang](query).filter((hit) => ids.includes(hit.nodeId))
      assert.equal(hits.length, 2)
      for (const hit of hits) {
        assert.ok(hit.parent && hit.parentNodeId)
        assert.ok(resultContext(hit, hidden, true).includes(hit.parent))
      }
      assert.equal(new Set(hits.map((hit) => resultContext(hit, hidden, true))).size, 2)
    }
  }
})

test('shielded search matches only visible titles, badges, context and comment references', () => {
  for (const lang of searchLocales) {
    const index = searchIndexes[lang]
    const entries = guide.buildNodeIndex(lang)
    const masked = createSearcher(index, true)
    const raw = searchers[lang]
    const label = (id: string) => index.docs.find((doc) => doc.nodeId === id)!.text
    const hidden = hiddenTitle[lang]
    const protectedIds = Object.keys(entries).filter((id) => entries[id].spoiler)
    assert.equal(protectedIds.length, 14)
    for (const id of ['after_story_1650', 'after_story_1740', 'after_story_1770']) assert.ok(protectedIds.includes(id))
    const hits = masked(hidden)
    for (const id of protectedIds) {
      const title = label(id)
      const hit = hits.find((hit) => hit.nodeId === id)
      assert.equal(hit?.text, hidden, id)
      assert.ok(hit?.spoiler)
      assert.ok(!masked(title).some((hit) => hit.nodeId === id), title)
      assert.equal(raw(title)[0]?.nodeId, id, title)
    }
    for (const term of ['汐', 'Ushio', '直幸', 'Naoyuki', '诞生篇', 'Birth arc', '誕生編'])
      assert.deepEqual(masked(term), [], term)
    for (const term of [label('after_story_1750'), label('after_story_1610'), lang === 'en' ? 'Naoyuki' : '直幸'])
      assert.ok(raw(term).length)
    const tag = entries.after_story_1860.endingMeta!.safeTag
    assert.equal(masked(tag).find((hit) => hit.nodeId === 'after_story_1860')?.text, hidden)
    const ending = hidden
    for (const id of ['after_story_0640', 'apr20_0120']) {
      const hit = masked(ending).find((hit) => hit.nodeId === id)!
      assert.ok(hit.snippet?.includes(ending))
      assert.ok(!searchableCopy(hit).includes(label('after_story_1860')))
    }
    for (const id of ['nagisa_1330', 'nagisa_1360']) {
      const caution = (doc: SearchDoc) => doc.fields!.find((field) => field.kind === 'caution')!.text
      for (const orb of ['after_story_1830', 'after_story_1840']) {
        const safe = hidden
        const hit = masked(safe).find((hit) => hit.nodeId === id)!
        assert.ok(caution(hit).includes(safe))
        assert.doesNotMatch(searchableCopy(hit), /wedding|婚礼|結婚式/)
        assert.ok(!searchableCopy(hit).includes(label(orb)))
        assert.ok(!masked(label(orb)).some((hit) => hit.nodeId === id))
        assert.ok(caution(raw(label(orb)).find((hit) => hit.nodeId === id)!).includes(label(orb)))
      }
    }
  }
})

test('Spotlight masks protected parent titles in repeated branch contexts', () => {
  for (const lang of searchLocales) {
    const hidden = hiddenTitle[lang]
    const query = searchIndexes[lang].docs.find((doc) => doc.nodeId === 'after_story_1812')!.text
    const hit = searchers[lang](query).find((hit) => hit.nodeId === 'after_story_1812')!
    assert.ok(hit.parent && hit.parentNodeId && hit.parentSpoiler)
    assert.ok(resultContext(hit, hidden, false).includes(hit.parent))
    assert.ok(!resultContext(hit, hidden, true).includes(hit.parent))
    assert.ok(resultContext(hit, hidden, true).includes(hidden))
  }
})

test('generated search preserves public card labels and is byte-for-byte deterministic', () => {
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
      createSearcher(JSON.parse(serializeSearchIndex(searchIndexes[lang])) as SearchIndex),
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
    const find = createSearcher(JSON.parse(serializeSearchIndex(searchIndexes[lang])))
    for (const [query, section] of [
      ['AFTERSTORY', 'after-story'],
      ['Fūko', 'fuuko'],
      ['Ryo', 'fujibayashi'],
    ]) {
      assert.equal(find(query)[0]?.sectionId, section, lang + ': ' + query)
    }
    assert.equal(find('Master')[0]?.nodeId, 'fuuko_0850')
    const orb = find({ zh: '光玉', ja: '光の玉', en: 'light orb' }[lang])
    assert.equal(orb.slice(0, 60).find((hit) => hit.nodeId === 'after_story_1812')?.sourceNodeId, 'after_story_1830')
    assert.equal(find('光玉').find((hit) => hit.nodeId === 'after_story_1812')?.sourceNodeId, 'after_story_1830')
    const badge = find(lang === 'en' ? 'Ushio' : '汐').find((hit) => hit.nodeId === 'after_story_0800')
    assert.equal(badge?.sourceBadgeKey, 'ushio')
    const entry = guide.buildNodeIndex('en')[badge!.nodeId]
    const label = { label: 'Ushio', spoiler: entry.spoilerBadges?.includes(badge!.sourceBadgeKey!) }
    assert.equal(visibleBadge(label, true, hiddenTitle.en), hiddenTitle.en)
    assert.equal(visibleBadge(label, false, hiddenTitle.en), 'Ushio')
    assert.equal(
      visibleBadge({ label: 'Nagisa', spoiler: entry.spoilerBadges?.includes('nagisa') }, true, hiddenTitle.en),
      'Nagisa',
    )
    assert.ok(find('AFTERSTORY').some((hit) => hit.parent && hit.parentNodeId))
    assert.ok(find('4/20').some((hit) => hit.date && hit.dateNodeId))
  }
})

test('all Steam titles, minigame aliases and ending fields reach their declared destinations', () => {
  for (const lang of searchLocales) {
    const catalog = guide.catalogs[lang]
    const raw = searchers[lang]
    const safe = createSearcher(searchIndexes[lang], true)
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
        // Some public scenes share a title with a hidden achievement.
        // Only the independently public fields may remain in those results.
        const hits = safe(query)
        if (item.hidden)
          assert.ok(
            !hits.some((hit) => hit.achievementId === item.id || hit.fields?.some((field) => field.source === item.id)),
            query,
          )
        else assert.ok(hits.some(owns), query)
      }
    }
    for (const search of [raw, safe]) assert.equal(search(minigame)[0]?.nodeId, 'gunfight_0760')
    const endings = Object.entries(guide.buildNodeIndex(lang)).filter(([, entry]) => entry.endingMeta)
    assert.equal(endings.length, 51)
    for (const [id, entry] of endings) {
      const { safeTag, guideNote, spoilerNote } = entry.endingMeta!
      assert.equal(Boolean(spoilerNote), entry.sectionId === 'after-story', id)
      for (const text of [safeTag, guideNote, spoilerNote]) {
        if (!text) continue
        assert.ok(
          raw(text).some((hit) => hit.nodeId === id),
          lang + '/' + id + ' ' + text,
        )
        if (text !== spoilerNote)
          assert.ok(
            safe(text).some((hit) => hit.nodeId === id),
            text,
          )
      }
    }
    console.info(lang + ': 22 achievements, ' + endings.length + ' ending owners')
  }
})

test('shared badge names remain searchable only at public occurrences under the shield', () => {
  const sentinel = 'SharedBadgeSentinel'
  const changed = loadGuide((file) => {
    const data = readGuideJson(file)
    if (file.endsWith('/core.json')) {
      const { values } = data as { values: Record<string, string> }
      values['badge.fuko.label'] = sentinel
    }
    return data
  })
  const indexes = generateSearchIndexes(changed)
  for (const lang of searchLocales) {
    const entries = Object.values(changed.buildNodeIndex(lang))
    assert.equal(entries.flatMap((entry) => entry.spoilerBadges ?? []).length, 22)
    const index = indexes[lang]
    const raw = createSearcher(index, false)(sentinel)
    const safe = createSearcher(index, true)(sentinel)
    assert.ok(raw.some((hit) => hit.sectionId === 'after-story'))
    assert.ok(safe.length)
    assert.ok(safe.every((hit) => hit.sectionId !== 'after-story'))
  }
})

test('regenerating with every protected field changed preserves complete shielded results', () => {
  const sentinels = new Set<string>()
  function sentinel() {
    const value = 'ProtectedSentinel' + sentinels.size
    sentinels.add(value)
    return value
  }
  const protectedBadges: string[] = []
  const changed = loadGuide((file) => {
    const data = readGuideJson(file)
    // Give protected occurrences their own test labels so a shared public badge stays unchanged.
    if (file.startsWith('sections/')) {
      for (const node of (data as NeutralSection).nodes) {
        for (const badge of node.routeBadges) {
          if (!badge.spoiler) continue
          badge.key = 'protected' + protectedBadges.length
          protectedBadges.push('badge.' + badge.key + '.label')
        }
      }
    }
    if (file.endsWith('/core.json')) {
      const { values } = data as { values: Record<string, string> }
      for (const key of protectedBadges) values[key] = sentinel()
    }
    if (file.endsWith('/catalog.json')) {
      const catalog = data as typeof guide.catalogs.en
      for (const item of guide.achievements) {
        if (item.hidden) Object.assign(catalog.achievements[item.id], { title: sentinel(), description: sentinel() })
      }
    }
    if (file.includes('/sections/')) {
      const { values } = data as { values: Record<string, string> }
      for (const { node } of guide.nodeIndex.values()) {
        if (node.spoiler && Object.hasOwn(values, node.textId)) values[node.textId] = sentinel()
        const meta = node.endingMeta
        if (meta && 'spoilerNoteId' in meta && Object.hasOwn(values, meta.spoilerNoteId))
          values[meta.spoilerNoteId] = sentinel()
      }
    }
    return data
  })
  assert.equal(protectedBadges.length, 22)
  assert.equal(sentinels.size, 3 * (4 + 40 + 14 + 22))
  const regenerated = generateSearchIndexes(changed)
  for (const lang of searchLocales) {
    const materialize = (index: (typeof searchIndexes)[typeof lang]) =>
      index.publicDocs.map((doc) => (typeof doc === 'number' ? index.docs[doc] : doc))
    assert.deepEqual(materialize(regenerated[lang]), materialize(searchIndexes[lang]))
    assert.deepEqual(regenerated[lang].publicAggregates, searchIndexes[lang].publicAggregates)
    const before = createSearcher(searchIndexes[lang], true)
    const after = createSearcher(regenerated[lang], true)
    assert.equal(JSON.stringify(regenerated[lang].publicDocs), JSON.stringify(searchIndexes[lang].publicDocs))
    assert.equal(
      JSON.stringify(regenerated[lang].publicAggregates),
      JSON.stringify(searchIndexes[lang].publicAggregates),
    )
    const { achievements, eventAliases } = guide.catalogs[lang]
    const queries = new Set([
      '4/20',
      'Fuko',
      '光',
      'Tomoyo route',
      'endign',
      'ProtectedSentinel',
      ...sentinels,
      ...Object.values(eventAliases),
      ...Object.values(achievements).flatMap((a) => [a.title, a.description, ...(a.safeAliases ?? [])]),
    ])
    for (const entry of Object.values(guide.buildNodeIndex(lang))) {
      for (const value of Object.values(entry.endingMeta ?? {})) queries.add(value)
      if (entry.spoiler) queries.add(entry.text)
    }
    queries.add(hiddenTitle[lang])
    for (const query of queries) assert.deepEqual(after(query), before(query), lang + ' ' + query)
    console.info(lang + ': ' + queries.size + ' identical ranked result sets including scores and previews')
  }
})
