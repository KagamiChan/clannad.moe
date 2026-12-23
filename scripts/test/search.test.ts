import { expect, test } from 'vitest'
import { createSearcher, resultContext, visibleResults } from '../../packages/web/src/search-match.ts'
import { generateSearchIndexes } from '../web/generate-search.ts'
import { guide } from './guide-fixture.ts'

const indexes = generateSearchIndexes(guide)
const zh = createSearcher(indexes.zh)
const en = createSearcher(indexes.en)
const ja = createSearcher(indexes.ja)

test('localized titles, choices, aliases and notes are searchable', () => {
  expect(zh('找篮球队友：新楼还是旧楼', 'and')).toContainEqual(expect.objectContaining({ nodeId: 'nagisa_0300' }))
  expect(ja('鼻を揉む', 'and')).toContainEqual(expect.objectContaining({ nodeId: 'fuuko_0800' }))
  expect(en('找猫', 'and')).toContainEqual(expect.objectContaining({ nodeId: 'apr20_0810' }))
  expect(zh('升级').some((hit) => hit.snippet?.includes('升级'))).toBe(true)
})

test('achievement results retain their destination in each locale', () => {
  for (const search of [zh, en, ja]) {
    expect(search('CLANNAD')).toContainEqual(
      expect.objectContaining({ kind: 'achievement', achievementId: expect.any(String) }),
    )
  }
})

test('OR is the default and AND requires every term', () => {
  const query = 'massage zzzqxwxyz'
  const matches = en(query)
  expect(matches.length).toBeGreaterThan(0)
  expect(en(query, 'or')).toEqual(matches)
  expect(en(query, 'and')).toEqual([])
})

test('AND can combine route context with other fields', () => {
  expect(zh('风子 升级', 'and')).toContainEqual(expect.objectContaining({ nodeId: 'fuuko_0660' }))
  expect(en('伊吹風子 massage her nose', 'and')).toContainEqual(expect.objectContaining({ nodeId: 'fuuko_0800' }))
  expect(en('Common Route reference room', 'and')).toContainEqual(expect.objectContaining({ nodeId: 'apr19_0260' }))
})

test('typos, width, kana and apostrophe variants find the intended cards', () => {
  expect(en('Massge her nose', 'and')).toContainEqual(expect.objectContaining({ nodeId: 'fuuko_0800' }))
  for (const query of ['ハイスクール', 'ﾊｲｽｸｰﾙ', 'はいすくーる']) {
    const orHits = ja(query)
    const andHits = ja(query, 'and')
    expect(orHits).toEqual(andHits)
    expect(orHits.length).toBeLessThan(10)
    expect(orHits[0]).toMatchObject({ nodeId: 'apr20_0360' })
  }
  const afterHits = ja('アフター')
  expect(afterHits).toEqual(ja('アフター', 'and'))
  expect(afterHits.length).toBeGreaterThan(0)
  expect(afterHits.length).toBeLessThan(300)
  expect(afterHits[0]).toMatchObject({ routeId: 'after-story' })

  const afterStoryHits = ja('アフターストーリー')
  expect(afterStoryHits).toEqual(ja('アフターストーリー', 'and'))
  expect(afterStoryHits.length).toBeLessThan(300)
  expect(afterStoryHits[0]).toMatchObject({ kind: 'route', routeId: 'after-story' })
  expect(afterStoryHits[1]).toMatchObject({ routeId: 'after-story' })

  const sceneHits = ja('シーン')
  expect(sceneHits).toEqual(ja('シーン', 'and'))
  expect(sceneHits.length).toBeLessThan(20)
  expect(sceneHits[0]).toMatchObject({ nodeId: 'apr23_0460' })

  const saveHits = ja('セーブ')
  expect(saveHits).toEqual(ja('セーブ', 'and'))
  expect(saveHits.length).toBeLessThan(10)
  expect(saveHits[0]).toMatchObject({ nodeId: 'misae_0020' })

  expect(ja('スポーツ')).toEqual([])
  expect(ja('スポーツ', 'and')).toEqual([])

  const endings = en("Nagisa's Bad Ending").filter((hit) => hit.text === 'Nagisa’s Bad Ending')
  expect(new Set(endings.map((hit) => hit.nodeId))).toEqual(new Set(['apr26_0140', 'apr26_0220']))
})

test('route names and aliases pin the route jump', () => {
  for (const [search, query, title] of [
    [zh, '智代线', '坂上智代'],
    [zh, '风子', '伊吹风子'],
    [en, 'Fuko', 'Fuko Ibuki'],
    [en, 'Common Route', 'Common Route'],
  ] as const) {
    expect(search(query)[0]).toMatchObject({ kind: 'route', text: title })
  }
})

test('filtering and story order precede the display cap', () => {
  const matches = en('Fuko')
  const events = matches.filter((hit) => hit.kind === 'event')
  const { total, hits } = visibleResults(matches, 'event', true, false)
  expect(total).toBe(events.length)
  expect(hits).toEqual(events.sort((a, b) => a.order - b.order).slice(0, 60))
  expect(visibleResults(matches, '', false, false).hits).toHaveLength(60)
})

test('grouping keeps the jump pinned and each route contiguous', () => {
  const matches = en('Fuko')
  const { hits } = visibleResults(matches, '', false, true)
  const [jump, ...cards] = hits
  expect(jump.kind).toBe('route')
  const groups = cards.filter((hit, i) => hit.routeId !== cards[i - 1]?.routeId)
  expect(groups.length).toBeGreaterThan(1)
  expect(groups.length).toBe(new Set(cards.map((hit) => hit.routeId)).size)
  expect(new Set(hits)).toEqual(new Set(matches.slice(0, 60)))
})

test('a long note previews the earliest match with surrounding context', () => {
  const text = 'before '.repeat(30) + 'Needle ' + 'after '.repeat(30) + 'later'
  const search = createSearcher({
    ...indexes.en,
    docs: [{ kind: 'event', sectionId: 'example', nodeId: 'note', text: 'Title', fields: [{ kind: 'note', text }] }],
    sections: { example: { title: 'Chapter', routeId: 'example', route: 'Route', routeTerms: [] } },
    aggregates: [],
  })
  const [hit] = search('later needle')
  expect(hit.snippet).toMatch(/^…before before before before Needle after .*…$/)
  expect(hit.snippet!.length).toBeLessThanOrEqual(134)
})

test('context removes repeated labels and uses the locale separator', () => {
  const hit = {
    kind: 'event' as const,
    sectionId: 'example',
    nodeId: 'example',
    text: 'Title',
    routeLabel: 'A',
    sectionTitle: 'B',
    parent: 'B',
    ancestors: ['C', 'A'],
  }
  expect(resultContext(hit, 'en')).toBe('A · B · C')
  expect(resultContext(hit, 'ja')).toBe('A・B・C')
})

test('blank and unmatched queries yield no hits', () => {
  for (const query of ['', '  \t ', 'zzzqxwxyz']) expect(en(query)).toEqual([])
})
