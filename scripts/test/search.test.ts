import { expect, test } from 'vitest'
import {
  buildKatakanaLexicon,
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
const jaLexicon = buildKatakanaLexicon(indexes.ja)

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
    expect(normalizeForSegment(phrase, 'ja', jaLexicon)).toBe(phrase)
  }
})

test('Japanese segmentation promotes corpus katakana terms without merging trailing particles', () => {
  expect(normalizeForSegment('はいすくーる', 'ja', jaLexicon)).toBe('ハイスクール')
  expect(normalizeForSegment('ﾊｲｽｸｰﾙ', 'ja', jaLexicon)).toBe('ハイスクール')
  expect(normalizeForSegment('あふたーすとーりー', 'ja', jaLexicon)).toBe('アフターストーリー')
  expect(normalizeForSegment('風子ますたー', 'ja', jaLexicon)).toBe('風子マスター')

  for (const [hiragana, katakana] of [
    ['ぼたん', 'ボタン'],
    ['れべるあっぷ', 'レベルアップ'],
    ['ばいおりん', 'バイオリン'],
    ['ひっとこんぼ', 'ヒットコンボ'],
    ['ぷれぜんと', 'プレゼント'],
    ['めんばーになる', 'メンバーになる'],
    ['ますたーになる', 'マスターになる'],
    ['あふたーに', 'アフターに'],
    ['るーとに入る', 'ルートに入る'],
    ['くりあして', 'クリアして'],
    ['ぐっどえんどの', 'グッドエンドの'],
    ['げーむして', 'ゲームして'],
    ['あいこんで', 'アイコンで'],
    ['るーとか', 'ルートか'],
    ['レベルあっぷ', 'レベルアップ'],
    ['ばっどエンド', 'バッドエンド'],
    ['ハイすくーる', 'ハイスクール'],
    ['はいスクール', 'ハイスクール'],
    ['あふた', 'アフタ'],
    ['ぷれぜ', 'プレゼ'],
    ['ばいお', 'バイオ'],
    ['いべん', 'イベン'],
    ['ぱん', 'パン'],
    ['どあ', 'ドア'],
    ['きす', 'キス'],
    ['ぐー', 'グー'],
    ['ぱー', 'パー'],
  ] as const) {
    expect(normalizeForSegment(hiragana, 'ja', jaLexicon)).toBe(katakana)
  }

  for (const nativePhrase of [
    'おまじない',
    'このままじゃいけないと思った',
    '初回はグッドエンド',
    '見たいと言う',
    'ばれなければいいと開き直る',
    '会わせたくないふたり',
    '聞きすぎた',
    '上書きする',
    '「はい」で引き継ぎデータを上書きする。',
    '掻きむしりながら',
    '授業をさぼって',
  ]) {
    expect(normalizeForSegment(nativePhrase, 'ja', jaLexicon)).toBe(nativePhrase)
  }
})

test('Japanese hiragana queries match katakana equivalents in both AND and OR modes', () => {
  const resultIds = (query: string, mode: 'or' | 'and') =>
    new Set(ja(query, mode).map((hit) => `${hit.kind}:${hit.sectionId}:${hit.nodeId || hit.achievementId || ''}`))

  for (const [hiragana, katakana] of [
    ['ぼたん', 'ボタン'],
    ['れべるあっぷ', 'レベルアップ'],
    ['ばいおりん', 'バイオリン'],
    ['ひっとこんぼ', 'ヒットコンボ'],
    ['ぷれぜんと', 'プレゼント'],
    ['めんばーになる', 'メンバーになる'],
    ['ますたーになる', 'マスターになる'],
    ['あふたーに', 'アフターに'],
    ['るーとに入る', 'ルートに入る'],
    ['はいすくーる', 'ハイスクール'],
    ['ﾊｲｽｸｰﾙ', 'ハイスクール'],
    ['あふたーすとーりー', 'アフターストーリー'],
    ['風子ますたー', '風子マスター'],
    ['くりあして', 'クリアして'],
    ['ぐっどえんどの', 'グッドエンドの'],
    ['げーむして', 'ゲームして'],
    ['あいこんで', 'アイコンで'],
    ['るーとか', 'ルートか'],
    ['レベルあっぷ', 'レベルアップ'],
    ['ばっどエンド', 'バッドエンド'],
    ['ハイすくーる', 'ハイスクール'],
    ['はいスクール', 'ハイスクール'],
    ['あふた', 'アフタ'],
    ['ぷれぜ', 'プレゼ'],
    ['ばいお', 'バイオ'],
    ['いべん', 'イベン'],
  ] as const) {
    for (const mode of ['and', 'or'] as const) {
      const katakanaHits = resultIds(katakana, mode)
      const hiraganaHits = resultIds(hiragana, mode)
      expect(katakanaHits.size).toBeGreaterThan(0)
      expect(hiraganaHits).toEqual(katakanaHits)
    }
  }

  for (const nativePhrase of ['おまじない', 'このままじゃいけないと思った']) {
    expect(ja(nativePhrase, 'and').length).toBeGreaterThan(0)
  }

  for (const [query, nodeId] of [
    ['ばれなければいいと開き直る', 'after_story_0060'],
    ['ばれなければいいと開き直る', 'after_story_1040'],
    ['会わせたくないふたり', 'apr18_0800'],
    ['聞きすぎた', 'apr15_0140'],
    ['上書きする', 'after_story_1250'],
    ['「はい」で引き継ぎデータを上書きする。', 'after_story_1250'],
    ['掻きむしりながら', 'apr17_0540'],
  ] as const) {
    expect(ja(query, 'and')).toContainEqual(expect.objectContaining({ nodeId }))
  }

  expect(ja('掻きむしりながら', 'or')).toContainEqual(expect.objectContaining({ nodeId: 'apr17_0540' }))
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
    [zh, '古河渚 路线', '古河渚 / 幸村俊夫'],
    [en, 'Fuko', 'Fuko Ibuki'],
    [en, 'Common Route', 'Common Route'],
    [ja, '渚 ルート', '古河渚／幸村俊夫'],
    [ja, 'なぎさ るーと', '古河渚／幸村俊夫'],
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

test('date formats match the same note without expanding ordinary prefixes to dates', () => {
  const text = 'Meet on April 15'
  const search = createSearcher({
    ...indexes.en,
    sections: { example: { title: 'Chapter', routeId: 'example', route: 'Route', routeTerms: [] } },
    docs: [
      { kind: 'event', sectionId: 'example', nodeId: 'note', text: 'Meeting', fields: [{ kind: 'note', text }] },
      { kind: 'event', sectionId: 'example', nodeId: 'word', text: 'Dates' },
      { kind: 'event', sectionId: 'example', nodeId: 'other', text: 'April 1' },
    ],
    aggregates: [],
  })

  for (const query of ['date', 'dat']) {
    expect(search(query).map((hit) => hit.nodeId)).toEqual(['word'])
  }
  for (const query of ['4/15', '０４／１５', '4-15', '4.15', '4月15日', 'Apr. 15', 'April 15']) {
    expect(search(query)).toMatchObject([{ nodeId: 'note', snippet: text }])
  }
  expect(search('4/1')).toMatchObject([{ nodeId: 'other' }])
  expect(search('4/15 meeting', 'and')).toMatchObject([{ nodeId: 'note' }])
  expect(search('4/15 dates', 'and')).toEqual([])
})

test('invalid calendar dates do not match and ordinary numbers remain searchable', () => {
  expect(en('4/31', 'and')).toEqual([])
  expect(en('round 4', 'and').every((hit) => hit.kind !== 'date')).toBe(true)
})

test('search indexes exclude previous-day transition stubs', () => {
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

test('search indexes omit suppressed derived script notes while keeping side-effect counterexamples', () => {
  const cases = [
    {
      index: indexes.en,
      search: en,
      suppressedApr23Outcome: 'not sufficient on its own',
      suppressedApr20Chain: '→',
      preservedOutcome: 'Restores Nagisa as a Fake Girlfriend candidate',
    },
    {
      index: indexes.ja,
      search: ja,
      suppressedApr23Outcome: 'これだけでは「はい」に到達しない',
      suppressedApr20Chain: '→',
      preservedOutcome: '渚が偽彼女の候補に戻る',
    },
    {
      index: indexes.zh,
      search: zh,
      suppressedApr23Outcome: '单独不足以达成“是”',
      suppressedApr20Chain: '→',
      preservedOutcome: '恢复渚的伪女友候选资格',
    },
  ] as const

  for (const { index, search, suppressedApr23Outcome, suppressedApr20Chain, preservedOutcome } of cases) {
    const docById = new Map(index.docs.map((doc) => [doc.nodeId, doc]))

    const apr23_0500 = docById.get('apr23_0500')!
    expect(apr23_0500.fields?.some((field) => field.text.includes(suppressedApr23Outcome))).toBe(false)
    expect(search(suppressedApr23Outcome, 'and').some((hit) => hit.nodeId === 'apr23_0500')).toBe(false)

    const apr20_0120 = docById.get('apr20_0120')!
    expect(apr20_0120.fields?.some((field) => field.kind === 'note' && field.text.includes(suppressedApr20Chain))).toBe(
      false,
    )

    for (const nodeId of ['apr23_0570', 'sunohara_0180'] as const) {
      const doc = docById.get(nodeId)!
      expect(doc.fields?.some((field) => field.kind === 'note' && field.text.includes(preservedOutcome))).toBe(true)
      expect(search(preservedOutcome, 'and')).toContainEqual(expect.objectContaining({ nodeId }))
    }
  }
})
