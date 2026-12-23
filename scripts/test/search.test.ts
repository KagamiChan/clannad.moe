import { expect, test } from 'vitest'
import {
  createSearcher,
  normalizeForSegment,
  resultContext,
  visibleResults,
} from '../../packages/web/src/search-match.ts'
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

test('Japanese segmentation keeps trailing hiragana separate from katakana loanwords', () => {
  for (const phrase of ['メンバーになる', 'シーンだけで', 'セーブします', 'アフターに']) {
    expect(normalizeForSegment(phrase, 'ja')).toBe(phrase)
  }
})

test('Japanese segmentation promotes hiragana with prolonged sounds after width normalization', () => {
  expect(normalizeForSegment('はいすくーる', 'ja')).toBe('ハイスクール')
  expect(normalizeForSegment('ﾊｲｽｸｰﾙ', 'ja')).toBe('ハイスクール')
  expect(normalizeForSegment('あふたーすとーりー', 'ja')).toBe('アフターストーリー')
  expect(normalizeForSegment('風子ますたー', 'ja')).toBe('風子マスター')
})

test('typos and apostrophe variants find the intended cards', () => {
  expect(en('Massge her nose', 'and')).toContainEqual(expect.objectContaining({ nodeId: 'fuuko_0800' }))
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

  const distinctDate = {
    ...hit,
    sectionTitle: 'April 25–May 11',
    date: 'May 2',
    parent: undefined,
    ancestors: undefined,
  }
  expect(resultContext(distinctDate, 'en')).toBe('A · April 25–May 11 · May 2')
  const sameDate = { ...distinctDate, sectionTitle: 'April 15', date: 'April 15' }
  expect(resultContext(sameDate, 'en')).toBe('A · April 15')
})

test('all 31 in-game dates rank a matching date card first across formats, locales, and modes', () => {
  const allDates = [...new Set(indexes.en.docs.map((doc) => doc.date).filter((date): date is string => Boolean(date)))]
  expect(allDates).toHaveLength(31)

  const monthNames = { 4: 'April', 5: 'May' } as const
  const abbrMonthNames = { 4: 'Apr', 5: 'May' } as const
  const searchers = [
    ['en', en],
    ['zh', zh],
    ['ja', ja],
  ] as const

  for (const label of allDates) {
    const [, monthName, dayStr] = label.match(/^(April|May) (\d{1,2})$/)!
    const month = monthName === 'April' ? 4 : 5
    const day = Number(dayStr)
    const paddedMonth = String(month).padStart(2, '0')
    const paddedDay = String(day).padStart(2, '0')
    const queries = [
      `${month}/${day}`,
      `${paddedMonth}/${paddedDay}`,
      `${month}-${day}`,
      `${month}.${day}`,
      `${month}月${day}日`,
      `${monthNames[month]} ${day}`,
      `${abbrMonthNames[month]} ${day}`,
    ]
    for (const [lang, search] of searchers) {
      const expectedDate = lang === 'en' ? label : `${month}月${day}日`
      for (const query of queries) {
        for (const mode of ['or', 'and'] as const) {
          const [top] = search(query, mode)
          expect(top, `${lang} ${mode} "${query}"`).toMatchObject({ kind: 'date', date: expectedDate })
        }
      }
    }
  }
})

test('zero-padded, abbreviated, cross-locale, and mixed date queries return expected hits', () => {
  for (const [query, enDate, cjkDate] of [
    ['04/15', 'April 15', '4月15日'],
    ['04/20', 'April 20', '4月20日'],
    ['05/01', 'May 1', '5月1日'],
    ['05/08', 'May 8', '5月8日'],
  ] as const) {
    for (const mode of ['or', 'and'] as const) {
      expect(en(query, mode)[0]).toMatchObject({ kind: 'date', date: enDate })
      expect(zh(query, mode)[0]).toMatchObject({ kind: 'date', date: cjkDate })
      expect(ja(query, mode)[0]).toMatchObject({ kind: 'date', date: cjkDate })
    }
  }

  for (const mode of ['or', 'and'] as const) {
    expect(en('Apr 14', mode)[0]).toMatchObject({ kind: 'date', nodeId: 'apr14_0010' })
    expect(en('4月14日', mode)[0]).toMatchObject({ kind: 'date', nodeId: 'apr14_0010' })
  }

  const mixed = en('4/16 Nagisa', 'and')
  expect(mixed.length).toBeGreaterThan(0)
  expect(mixed.some((hit) => hit.sectionId === 'public/apr-16' && hit.date === 'April 16')).toBe(true)
  expect(en('4/31', 'and')).toEqual([])
  expect(en('round 4', 'and').every((hit) => hit.kind !== 'date')).toBe(true)
})

test('common route dates rank chapter starts first and exclude previous-day transition stubs', () => {
  const stubIds = new Set([
    'apr14_0110',
    'apr15_0330',
    'apr16_0470',
    'apr17_0580',
    'apr18_0890',
    'apr19_0490',
    'apr20_0800',
    'apr21_0630',
    'apr22_0880',
    'apr23_1210',
    'apr24_0900',
    'apr25_0270',
  ])
  for (const localeIndex of [indexes.en, indexes.zh, indexes.ja]) {
    expect(localeIndex.docs.some((doc) => stubIds.has(doc.nodeId))).toBe(false)
  }

  for (let day = 15; day <= 26; day++) {
    const expected = { kind: 'date', sectionId: `public/apr-${day}`, nodeId: `apr${day}_0010` }
    for (const query of [`April ${day}`, `4月${day}日`, `4/${day}`]) {
      for (const search of [en, zh, ja]) {
        for (const mode of ['or', 'and'] as const) {
          const hits = search(query, mode)
          expect(hits[0], `${mode} "${query}"`).toMatchObject(expected)
          expect(hits.some((hit) => stubIds.has(hit.nodeId))).toBe(false)
        }
      }
    }
  }
})

test('blank and unmatched queries yield no hits', () => {
  for (const query of ['', '  \t ', 'zzzqxwxyz']) expect(en(query)).toEqual([])
})

test('光玉 finds all 14 orb cards in en and ja without Chinese successor snippets', () => {
  const enOrbs = new Set(indexes.en.docs.filter((doc) => doc.kind === 'orb').map((doc) => doc.nodeId))
  const jaOrbs = new Set(indexes.ja.docs.filter((doc) => doc.kind === 'orb').map((doc) => doc.nodeId))
  expect(enOrbs.size).toBe(14)
  expect(jaOrbs.size).toBe(14)

  for (const mode of ['or', 'and'] as const) {
    const hits = en('光玉', mode)
    const matchedOrbs = new Set(hits.filter((hit) => hit.kind === 'orb').map((hit) => hit.nodeId))
    expect(matchedOrbs).toEqual(enOrbs)
    expect(hits.filter((hit) => hit.snippet && /\p{Script=Han}/u.test(hit.snippet))).toEqual([])
  }

  const jaHits = ja('光玉')
  const jaMatchedOrbs = new Set(jaHits.filter((hit) => hit.kind === 'orb').map((hit) => hit.nodeId))
  expect(jaMatchedOrbs).toEqual(jaOrbs)
  expect(jaHits.find((hit) => hit.nodeId === 'apr23_0430')).toBeUndefined()
})
