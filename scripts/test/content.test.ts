import { generateSearchIndexes } from '../web/generate-search.ts'
import {
  matchesMenuTitle,
  checkRouteTitleFormat,
  checkJapaneseRegister,
  checkCommentTemplates,
} from '../web/validate-ui.ts'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { detailStoryExamples, cardStoryExamples } from '../../packages/web/src/stories/node-examples.ts'
import { classifyDetailNode } from '@clannad/core/node-schema'
import { cardKinds, showChoiceDestination, visualKind } from '../../packages/web/src/node-schema.ts'
import { formulaBranches, formatConditionFormula } from '@clannad/core/condition-formula'
import { buildOptionAttribution, hasRemainingCommentBody } from '@clannad/core/option-events'
import { presentationServer } from '../../packages/web/presentation-test.ts'
import { displayKinds } from '../../packages/web/src/presentation.ts'
import { markdownLink } from '../../packages/web/src/chapter-markdown.ts'
import { languageFromPrefix } from '@clannad/core/language'
import { cardSlots } from '../../packages/web/src/card-slots.ts'
import { measureCardHeight } from '../../packages/web/src/layout.ts'
import {
  routeTextResolver,
  localizeComment,
  liveChoiceNodes,
  localizeSection,
} from '../../packages/web/src/localize-guide.ts'
import { boundMenus } from '@clannad/core/menu-table'
import type { CommentSelectSegment, ConditionFormula, NeutralComment, NeutralSection } from '@clannad/core/types'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { test, onTestFinished } from 'vitest'
import { selectSegmentText } from '../../packages/web/src/comment-template.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import {
  validCommentTarget,
  checkConditionFormula,
  schemas,
  checkNodeSchema,
  checkMenuBranch,
  checkSectionRouteBadges,
} from '../planner/validate-fields.ts'
import {
  guide,
  collect,
  eventMarks,
  menuTable,
  buildNodeIndex,
  localeKey,
  readLocale,
  liveChoices,
  sections,
  commentContext,
} from './guide-fixture.ts'
import { data as plannerData } from './planner-snapshot.ts'

test('all 49 endings use uniform casing and script across zh, en, and ja', () => {
  const quitIds = sections.flatMap((section) =>
    section.nodes.filter((node) => node.kind === 'quit').map((node) => node.id),
  )
  assert.equal(quitIds.length, 49)
  const indexes = {
    zh: buildNodeIndex('zh'),
    en: buildNodeIndex('en'),
    ja: buildNodeIndex('ja'),
  }
  for (const id of quitIds) {
    if (id === 'apr23_0560') continue
    const zhText = indexes.zh[id].text
    const enText = indexes.en[id].text
    const jaText = indexes.ja[id].text
    assert.doesNotMatch(zhText, /\b(?:GOOD|BAD|TRUE)?\s*ENDING\b/, `zh ${id}: ${zhText}`)
    assert.match(zhText, /(?:Good|Bad|True) Ending|汐 Ending/, `zh ${id}: ${zhText}`)
    assert.doesNotMatch(
      enText,
      /\b(?:GOOD|BAD|TRUE)?\s*ENDING\b|\b(?:Nagisa|Fuko|Akio|Kappei|Tomoyo|Yukine|Kotomi|Misae|Kyou|Ryou|Koumura) (?:Good|Bad|True) Ending|Common Route Bad Ending|Sandlot Baseball|amateur baseball/,
      `en ${id}: ${enText}`,
    )
    assert.match(enText, /(?:Good|Bad|True) Ending|Ushio Ending/, `en ${id}: ${enText}`)
    assert.doesNotMatch(jaText, /ending|共通ルート/i, `ja ${id}: ${jaText}`)
    assert.match(jaText, /(?:グッド|バッド|トゥルー)エンド|汐エンド/, `ja ${id}: ${jaText}`)
  }
})

const forbiddenCopy = {
  zh: /正在走|(?:普通|公共|渚|风子|胜平|智代|美佐枝|有纪宁|琴美|春原|幸村|杏|椋)分支|线路|光玉获得|光之玉|光的玉|“光”|「光」|春园|学院篇|草野球|后日谈|(?:BAD|GOOD|TRUE) ENDING|真结局|Bad\s*结局|指南进度|(?:渚|风子|胜平|智代|美佐枝|有纪宁|琴美|春原|幸村|杏|椋|秋生|公共|AFTER STORY)的?[好坏]结局|汐的?结局/,
  en: /\b(?:Kyo|(?:Nagisa|Fuko|Kappei|Tomoyo|Yukine|Kotomi|Misae|Kyou|Ryou|Sunohara|Koumura|[Cc]ommon)(?:’s|'s)? branch|(?:Good|Bad|True) End|orbs? of light|Light orbs?|light orbs?|Kotomi's Affection)\b/,
  ja: /琴美|「光」|光玉|(?:渚|共通|通常)の分岐|\bEnding\b|アフターストーリー|ガンゲーム|後日談|略去|ルートプランナー|ルート案内|(?<!攻略)プラン|(?:グッド|バッド|トゥルー)エンド\d|AFTER STORYのバッドエンド/,
}

function checkGlossary(lang: keyof typeof forbiddenCopy, text: string, source: string, condition = false) {
  // A dated safe tag distinguishes local branches within an ending group.
  const wording =
    lang === 'en' && source.endsWith('.safeTag')
      ? text.replace(/^(?:Apr|May) \d{1,2} · ((?!Common\b)[A-Z][a-z]+)’s branch$/, '$1')
      : text
  assert.doesNotMatch(wording, forbiddenCopy[lang], source)
  if (lang === 'en') assert.doesNotMatch(text, /\b(?:sandlot baseball|Fuuko|Yukimura)\b|'s route\b/i, source)
  if (lang === 'zh' && source.endsWith('.safeTag')) assert.doesNotMatch(text, /是否/, source)
  if (lang === 'ja' && source.startsWith('ja/sections/')) assert.doesNotMatch(text, /·/, source)
  const editorial = [
    'TBS official site (After Story)',
    'TBS 官方专题页（After Story）',
    'TBS 公式サイト（After Story）',
    'CLANNAD ~After Story~',
    'CLANNAD ～After Story～',
    'CLANNAD 〜After Story〜',
  ].reduce((value, allowed) => value.replaceAll(allowed, ''), text)
  assert.doesNotMatch(editorial, /\bAfter Story\b/, source)
  assert.doesNotMatch(text, /\b(?:TRUE|GOOD)\b/, source)
  if (!condition) return
  if (lang === 'zh') assert.doesNotMatch(text, /是否|线(?:完全)?进入$/, source)
  if (lang === 'en') assert.doesNotMatch(text, /'/, source)
  assert.doesNotMatch(text, /[?？]\s*$/, source)
}

test('guide copy follows the trilingual glossary, including condition titles', () => {
  const content = new URL('../../packages/web/src/content/', import.meta.url)
  for (const lang of searchLocales) {
    const locale = languageFromPrefix(lang)!
    const checkValues = (file: string, values: Record<string, string>, conditions = new Set<string>()) => {
      for (const [key, text] of Object.entries(values)) {
        checkGlossary(
          lang,
          typeof text === 'string' ? text : JSON.stringify(text),
          file + ' ' + key,
          conditions.has(key),
        )
      }
    }
    const messages = new URL(`../../packages/web/messages/${locale}.json`, import.meta.url)
    checkValues(messages.pathname, JSON.parse(fs.readFileSync(messages, 'utf8')))
    for (const file of fs.readdirSync(content)) {
      if (file.endsWith(`.${locale}.mdx`)) checkGlossary(lang, fs.readFileSync(new URL(file, content), 'utf8'), file)
    }
    const root = new URL(`../../data/locales/${lang}/`, import.meta.url)
    for (const path of fs.readdirSync(root, { recursive: true, encoding: 'utf8' })) {
      const file = localeKey(path)
      if (!file.endsWith('.json') || file === 'menus.json') continue
      if (file === 'catalog.json') {
        // Preserve the published Steam strings verbatim, like the official menu labels.
        const { editorial, introCard, discovery, markdown, eventAliases } = guide.catalogs[lang]
        for (const [key, entry] of Object.entries({
          editorial,
          introCard,
          discovery,
          markdown,
          eventAliases,
        })) {
          checkGlossary(lang, JSON.stringify(entry), file + '/' + key)
        }
        continue
      }
      const { values } = readLocale(lang, file)
      const conditions = new Set<string>()
      const selections = new Set<string>()
      const options = new Set<string>()
      const nonPublicRoute = file.startsWith('sections/') && !file.startsWith('sections/public/')
      if (file.startsWith('sections/')) {
        const section: NeutralSection = guide.sections.get(file.slice('sections/'.length, -5))!
        for (const node of section.nodes) {
          if (node.kind === 'condition') conditions.add(node.textId)
          else if (node.kind === 'selection') selections.add(node.textId)
          else if (node.kind === 'option') options.add(node.textId)
        }
      }
      checkValues(lang + '/' + file, values, conditions)
      if (nonPublicRoute) {
        for (const [key, text] of Object.entries(values)) {
          if (typeof text !== 'string') continue
          const source = `${lang}/${file} ${key}`
          if (conditions.has(key)) assert.deepEqual(checkRouteTitleFormat(lang, text, 'condition'), [], source)
          else if (selections.has(key)) assert.deepEqual(checkRouteTitleFormat(lang, text, 'selection'), [], source)
          if (lang === 'ja' && !options.has(key)) assert.deepEqual(checkJapaneseRegister(text), [], source)
        }
      }
    }
  }
})

test('route badges distinguish direct options and assign each key only once per node', () => {
  const enter = { side: 'left', effect: 'enter', key: 'misae' } as const
  const exit = { side: 'right', effect: 'exit', key: 'misae' } as const
  type Badge = typeof enter | typeof exit
  function failures(left: Badge[], right: Badge[]) {
    return collect((check) =>
      checkSectionRouteBadges(
        {
          nodes: [
            { id: 'menu', kind: 'selection', routeBadges: [] },
            { id: 'a', kind: 'option', routeBadges: left },
            { id: 'b', kind: 'option', routeBadges: right },
          ],
          edges: [
            { from: 'menu', to: 'a' },
            { from: 'menu', to: 'b' },
          ],
        },
        check,
      ),
    )
  }
  assert.deepEqual(failures([enter], [exit]), [])
  assert.deepEqual(failures([enter], []), [])
  for (const badge of [enter, exit]) {
    assert.deepEqual(failures([badge], [badge]), [
      ...(badge === exit ? ['menu:missing-enter:misae'] : []),
      `all options of menu carry ${badge.effect}:misae`,
    ])
    assert.deepEqual(failures([enter, badge], []), [
      'duplicate route badge misae on a',
      ...(badge === exit ? ['menu:missing-enter:misae'] : []),
    ])
  }
})

test('a regenerated three-option menu rejects exits without a matching sibling entry', () => {
  const changed = loadGuide((file) => {
    const data = readGuideJson(file)
    if (file === 'sections/public/apr-18.json') {
      const option = (data as NeutralSection).nodes.find((n) => n.id === 'apr18_0310')!
      option.routeBadges = option.routeBadges.filter((b) => b.key !== 'fuko' || b.effect !== 'enter')
    }
    return data
  })
  const section = changed.sections.get('public/apr-18')!
  assert.equal(section.edges.filter((edge) => edge.from === 'apr18_0290').length, 3)
  assert.deepEqual(
    collect((check) => checkSectionRouteBadges(section, check)),
    ['apr18_0290:missing-enter:fuko'],
  )
})

test('menu conditions reject stale titles in every locale', () => {
  for (const [lang, prefix, source, stale] of [
    ['zh', '23日，', '下午上课犯困', '无聊的午后时光'],
    ['en', 'April 23: ', 'Drowsy in afternoon class', 'A dull afternoon'],
    ['ja', '23日、', '午後の授業で眠くなる', '退屈な午後'],
  ]) {
    assert.ok(matchesMenuTitle(lang, source, source))
    assert.ok(matchesMenuTitle(lang, prefix + source.toLowerCase(), source))
    assert.equal(matchesMenuTitle(lang, prefix + stale, source), false)
    assert.equal(matchesMenuTitle(lang, prefix + source + '…', source), false)
  }
})

test('non-public route checks enforce trilingual date prefixes, separators, spacing, and Japanese register', () => {
  // English positive cases
  assert.deepEqual(checkRouteTitleFormat('en', 'April 28: Tomoyo joined the team', 'condition'), [])
  assert.deepEqual(checkRouteTitleFormat('en', 'School Life, April 28: Tomoyo joined the team', 'condition'), [])
  assert.deepEqual(
    checkRouteTitleFormat('en', 'May 4 check, April 30: Kotomi freezes in front of a man', 'condition'),
    [],
  )
  assert.deepEqual(
    checkRouteTitleFormat('en', 'Kiss · April 24, morning: Running into Fuko again in the hall', 'condition'),
    [],
  )
  assert.deepEqual(checkRouteTitleFormat('en', 'Fortune teller: status with Ryou (1)', 'selection'), [])
  // English negative cases
  assert.ok(checkRouteTitleFormat('en', 'School Life, Apr 28: Tomoyo joined the team', 'condition').length)
  assert.ok(checkRouteTitleFormat('en', '23rd: Drowsy in afternoon class', 'condition').length)
  assert.ok(
    checkRouteTitleFormat('en', 'After the Nagisa check · 17th: Sunohara challenges Tomoyo (round 4)', 'condition')
      .length,
  )
  assert.ok(checkRouteTitleFormat('en', 'School Life, May 2 · Feelings for Sanae', 'condition').length)
  assert.ok(checkRouteTitleFormat('en', 'April 24 recap · Fuko slips into a daydream (4)', 'condition').length)
  assert.ok(checkRouteTitleFormat('en', 'May 4 check · April 30: Kotomi freezes in front of a man', 'condition').length)
  assert.ok(checkRouteTitleFormat('en', 'April 29 · Letting Mei see Yoshino from afar', 'selection').length)
  assert.ok(checkRouteTitleFormat('en', 'April 15: meeting Misae in the dorm hallway', 'condition').length)

  // Japanese positive cases
  assert.deepEqual(checkRouteTitleFormat('ja', '4月28日、長い髪と短い髪、どちらが好みか', 'condition'), [])
  assert.deepEqual(checkRouteTitleFormat('ja', '同棲編、父の態度に怒りを覚える', 'condition'), [])
  assert.deepEqual(checkRouteTitleFormat('ja', 'バスケ仲間探し：新校舎か旧校舎か', 'selection'), [])
  // Japanese negative cases
  assert.ok(checkRouteTitleFormat('ja', '4月28日：長い髪と短い髪、どちらが好みか', 'condition').length)
  assert.ok(checkRouteTitleFormat('ja', '同棲編：父の態度に怒りを覚える', 'condition').length)
  assert.ok(checkRouteTitleFormat('ja', '23日、午後の授業で眠くなる', 'condition').length)
  assert.ok(checkRouteTitleFormat('ja', '4月29日：芽衣と遠くから芳野を見るか', 'selection').length)

  // Chinese positive cases
  assert.deepEqual(checkRouteTitleFormat('zh', '学园篇 4月20日，芳野寻求帮手', 'condition'), [])
  assert.deepEqual(checkRouteTitleFormat('zh', '同栖篇，因父亲的态度而愤怒', 'condition'), [])
  assert.deepEqual(checkRouteTitleFormat('zh', '找篮球队友：新楼还是旧楼', 'selection'), [])
  // Chinese negative cases
  assert.ok(checkRouteTitleFormat('zh', '学园篇 4 月 20 日，芳野寻求帮手', 'condition').length)
  assert.ok(checkRouteTitleFormat('zh', '同栖篇：因父亲的态度而愤怒', 'condition').length)
  assert.ok(checkRouteTitleFormat('zh', '23日，下午上课犯困', 'condition').length)
  assert.ok(checkRouteTitleFormat('zh', '4月29日：要不要带芽衣远远看看芳野', 'selection').length)

  // Japanese editorial register: plain form, quote exclusion, and non-final false-positive guards
  assert.deepEqual(checkJapaneseRegister('4月30日に「風子マスター」へのクラスチェンジが表示されれば達成だ。'), [])
  assert.deepEqual(checkJapaneseRegister('5月3日に「ただの友人です」と答えているとバッドエンド 2へ。'), [])
  assert.deepEqual(checkJapaneseRegister('そこまでする必要はない。早めにおいとまする。'), [])
  for (const polite of [
    '達成です。',
    '幸村ルートへ進みます。',
    '幸村ルートには進めません。',
    '以前は可能でした。',
    'ここで選びましょう。',
    '先に確認してください。',
  ]) {
    assert.ok(checkJapaneseRegister(polite).length, polite)
  }
})

test('a menu condition answer still requires choiceRef when skipping is also allowed', () => {
  const section: NeutralSection = structuredClone(guide.sections.get('public/apr-16')!)
  const child = section.nodes.find((node) => node.id === 'apr16_0130')!
  assert.equal(child.includesSkipped, true)
  assert.deepEqual(
    collect((check) => checkMenuBranch(child, check)),
    [],
  )
  delete child.choiceRef
  assert.deepEqual(
    collect((check) => checkMenuBranch(child, check)),
    ['missing choiceRef on menu condition branch apr16_0130'],
  )
})

test('condition formulas reject invalid operands, routes and dead options', () => {
  const nodes = new Map(
    ['picked', 'other', 'scene'].map((id) => [
      id,
      {
        sectionId: 's',
        node: { kind: id === 'scene' ? 'selection' : 'option' },
      },
    ]),
  )
  const validate = (formula: ConditionFormula) =>
    collect((check) => checkConditionFormula(formula, nodes, new Map([['picked', 'scene']]), new Set(['r']), check))
  const picked = { kind: 'picked', ref: { sectionId: 's', nodeId: 'picked' } } as const
  assert.deepEqual(validate({ kind: 'all', routes: ['r'], items: [picked] }), [])
  const invalid: ConditionFormula[] = [
    { kind: 'any', items: [] },
    { kind: 'all', items: [] },
    { kind: 'any', routes: [], items: [picked] },
    { kind: 'any', routes: ['missing'], items: [picked] },
    { kind: 'observed', ref: { sectionId: 's', nodeId: 'missing' } },
    { kind: 'picked', ref: { sectionId: 'wrong', nodeId: 'picked' } },
    { kind: 'picked', ref: { sectionId: 's', nodeId: 'scene' } },
    { kind: 'picked', ref: { sectionId: 's', nodeId: 'other' } },
  ]
  for (const expr of invalid) assert.ok(validate({ kind: 'not', expr }).length)
})

const noteFixture: NeutralComment = {
  summaryId: 'summary',
  cautionId: 'caution',
  selectId: 'select',
  eventNoteId: 'note',
  rules: [{ kind: 'case', textId: 'rule' }],
  events: [],
  optionGroups: [{ choices: [], events: [], eventNoteId: 'option' }],
  selectRefs: [
    { kind: 'node', sectionId: 's', nodeId: 'choice', color: 'red' },
    { kind: 'route', routeId: 'r', effect: 'enter', color: 'blue' },
  ],
}
const noteTexts = { select: '', caution: '', rule: 'A', note: 'See {0}', option: 'See {1}' }
function templateErrors(changes: Record<string, string>) {
  return collect((check) => checkCommentTemplates(noteFixture, { ...noteTexts, ...changes }, check))
}

test('ending references are blue and cannot turn dates into comment targets', () => {
  assert.equal(validCommentTarget('blue', 'quit'), true)
  assert.equal(validCommentTarget('red', 'quit'), false)
  assert.equal(validCommentTarget('blue', 'date'), false)
  assert.equal(validCommentTarget('red', 'condition'), false)
})

test('route references use an explicit name, a formatted title or the route label', () => {
  const resolve = routeTextResolver({
    ui_route_name: '{route} route',
    'route.a.label': 'Common',
    'route.b.title': 'B',
    'route.c.label': 'C',
    'route.c.name': 'Sisters',
  })
  assert.deepEqual(['a', 'b', 'c'].map(resolve), ['Common', 'B route', 'Sisters'])
})

test('comment templates reject raw tags and unlinked guide references', () => {
  for (const field of Object.keys(noteTexts)) {
    for (const tag of ['red', 'blue', 'b']) {
      assert.ok(
        templateErrors({ [field]: '<' + tag + '>{0}{1}</' + tag + '>' }).some((error) => error.includes('markup')),
      )
    }
  }
  for (const field of ['select', 'caution', 'rule']) {
    for (const phrase of ['请参见「X」路线攻略', 'Continue in the X route guide', '「X」ルートを参照']) {
      assert.ok(templateErrors({ [field]: phrase }).length)
      assert.ok(templateErrors({ [field]: phrase.replace('X', '{0}') }).length)
      assert.deepEqual(templateErrors({ [field]: phrase.replace('X', '{1}') }), [])
    }
  }
})

test('event notes and option notes own validated and localized references', () => {
  assert.deepEqual(templateErrors({}), [])
  for (const field of ['note', 'option']) {
    assert.ok(templateErrors({ [field]: '{2}' }).some((error) => error.includes('out of range')))
    assert.ok(templateErrors({ [field]: '' }).some((error) => error.includes('drops')))
  }
  const comment = localizeComment(noteFixture, noteTexts, {
    nodeIndex: new Map([['choice', { text: 'Choice' }]]),
    routeText: () => 'Route',
  })!
  assert.equal(selectSegmentText(comment.eventNoteSegments!), 'See Choice')
  assert.equal(selectSegmentText(comment.optionGroups[0].eventNoteSegments!), 'See Route')
})

test('formula and skip links include both menu and choice labels', async () => {
  const server = await presentationServer()
  onTestFinished(() => server.close())
  const { skipExplanation } = await server.ssrLoadModule('/src/skip-explanation.ts')
  const { loadUi } = await server.ssrLoadModule('/src/i18n.ts')
  await loadUi('en')
  const sectionId = 'public/apr-15'
  const index = new Map([
    ['apr15_0140', { sectionId, text: 'Source' }],
    ['apr15_0110', { sectionId, text: 'Menu' }],
    ['apr15_0130', { sectionId, text: 'Choice', parentId: 'apr15_0110' }],
  ])
  const formula = formatConditionFormula(
    { kind: 'picked', ref: { sectionId, nodeId: 'apr15_0130' } },
    'en',
    index,
    guide.chunkValues('en', 'core'),
    { trueBranch: 'Y', falseBranch: 'N' },
  )
  const skip = skipExplanation({ id: 'apr15_0250' }, index, 'en')
  for (const segments of [formula[0].segments, skip.rules[0].segments] as CommentSelectSegment[][]) {
    assert.deepEqual(
      segments.filter((s) => s.kind === 'ref').map((s) => s.text),
      ['Menu', 'Choice'],
    )
  }
})

test('formula rows preserve alternatives, route links, observations and De Morgan negation in every locale', () => {
  const leaf = (nodeId: string): ConditionFormula => ({ kind: 'picked', ref: { sectionId: 'public/apr-21', nodeId } })
  const index = new Map([
    ['menu', { text: 'M' }],
    ['a', { text: 'A', parentId: 'menu' }],
    ['b', { text: 'B', parentId: 'menu' }],
    ['scene', { text: 'S' }],
  ])
  for (const lang of searchLocales) {
    const format = (formula: ConditionFormula) =>
      formatConditionFormula(
        formula,
        lang,
        index,
        { ...guide.chunkValues(lang, 'core'), 'route.r.label': 'R' },
        { trueBranch: 'Y', falseBranch: 'N' },
      )
    const rows = format({
      kind: 'any',
      items: [
        { kind: 'all', routes: ['r'], items: [leaf('a'), leaf('b')] },
        { kind: 'observed', ref: { sectionId: 'public/apr-23', nodeId: 'scene' } },
      ],
    })
    assert.deepEqual(
      rows.map((row) => row.kind),
      ['case', 'case', 'outcome'],
    )
    assert.deepEqual(
      rows[0].segments.filter((s) => s.kind === 'ref').map((s) => s.text),
      ['R', 'M', 'A', 'M', 'B'],
    )
    assert.match(selectSegmentText(rows[1].segments), /4\/23.*S/)
    assert.match(selectSegmentText(rows[2].segments), { zh: /任一/, en: /any/, ja: /いずれか/ }[lang])
    const all = format({
      kind: 'all',
      items: [
        { kind: 'not', expr: { kind: 'all', items: [leaf('a'), { kind: 'not', expr: leaf('b') }] } },
        { kind: 'not', expr: leaf('b') },
      ],
    })
    assert.deepEqual(
      all.map((row) => row.kind),
      ['require', 'require', 'outcome'],
    )
    const [first, second, outcome] = all.map((row) => selectSegmentText(row.segments))
    const skipped = { zh: '未触发', en: 'skipped menu', ja: '未発生' }[lang]
    assert.ok(first.includes(skipped) && second.includes(skipped))
    assert.ok(first.endsWith({ zh: ' 或 ', en: ' or ', ja: ' または ' }[lang] + '4/21 · M → B'))
    assert.match(outcome, { zh: /全部/, en: /all/, ja: /すべて/ }[lang])
  }
})

test('every formula follows its two script branches in each locale', () => {
  for (const lang of searchLocales) {
    const { nodeIndex, core } = commentContext(lang)
    let count = 0
    for (const section of sections) {
      const { values } = readLocale(lang, 'sections/' + section.sectionId + '.json')
      const data = localizeSection(section, values, { lang, nodeIndex, core })
      for (const node of data.nodes.filter((n) => n.conditionFormula)) {
        count++
        const rows = node.formulaRules!
        const links = rows.flatMap((row) =>
          row.segments.flatMap((segment) =>
            segment.kind === 'ref' && segment.ref.kind === 'node' ? [segment.ref.nodeId] : [],
          ),
        )
        const formula = node.conditionFormula
        if (
          formula?.kind === 'observed' &&
          section.edges.some((edge) => edge.from === node.id && edge.to === formula.ref.nodeId)
        ) {
          const check = selectSegmentText(rows[0].segments)
          assert.ok(check.includes(core['formula.revisit']) && !check.includes(core['formula.observed']), node.id)
        }
        if (node.id === 'apr18_0770') assert.deepEqual(links, ['apr18_0520', 'apr18_0530'])
        if (node.id === 'apr23_0500') {
          assert.ok(links.includes('apr19_0310') && !links.includes('apr18_0590'))
          assert.ok(
            links.includes('apr15_0310') && !selectSegmentText(rows[1].segments).includes(core['formula.skipped']),
          )
        }
        assert.equal(rows.at(-1)?.kind, 'outcome')
        const result = selectSegmentText(rows.at(-1)!.segments)
        const { yes, no } = formulaBranches(section, node.id)
        const [left, right] = [nodeIndex.get(yes.id)!.text, nodeIndex.get(no.id)!.text]
        assert.ok(
          result.includes(
            {
              zh: '进入「' + left + '」',
              en: 'follow “' + left + '”',
              ja: '「' + left + '」、',
            }[lang],
          ) &&
            result.endsWith(
              {
                zh: '进入「' + right + '」。',
                en: 'otherwise follow “' + right + '”.',
                ja: '「' + right + '」へ進みます。',
              }[lang],
            ),
          result,
        )
        assert.throws(() =>
          formulaBranches({ ...section, edges: section.edges.filter((e) => e.to !== yes.id) }, node.id),
        )
        assert.throws(() =>
          formulaBranches(
            { ...section, nodes: section.nodes.map((n) => (n === no ? { ...n, scriptPoints: yes.scriptPoints } : n)) },
            node.id,
          ),
        )
      }
    }
    assert.equal(count, 32)
  }
})

test('the complete drawer catalog follows the six semantic contracts', () => {
  assert.equal(sections.length, 24)
  const owners = new Map(
    sections.flatMap((section) => section.nodes.map((node) => [node.id, section.sectionId] as const)),
  )
  assert.equal(owners.size, 1933)
  const counts = { 'choice-menu': 0, 'choice-option': 0, condition: 0, 'condition-branch': 0, ending: 0, event: 0 }
  const menus = boundMenus(menuTable)
  const kinds = new Map<string, string>()
  const searchIndexes = generateSearchIndexes(guide)
  const saveMenus = new Map(plannerData.savePoints.map((point) => [point.menu, point.scope]))
  const drawerFeatures = new Map<string, Set<string>>()
  const cardFeatures = new Map<string, Set<string>>()
  const search = new Map(searchIndexes.zh.docs.map((doc) => [doc.nodeId, doc]))
  for (const section of sections) {
    const { values } = readLocale('zh', 'sections/' + section.sectionId + '.json')
    const localized = localizeSection(section, values, {
      choices: liveChoiceNodes(menuTable),
      liveMenuIds: [...liveChoices],
    })
    const attribution = buildOptionAttribution(localized, eventMarks)
    const chart = displayKinds(localized)
    for (const node of localized.nodes) {
      const model = classifyDetailNode(node, localized, liveChoices)
      assert.equal(chart.get(node.id), visualKind(model, node))
      assert.equal(search.get(node.id)?.kind, chart.get(node.id), node.id)
      for (const note of node.asideNotes ?? []) {
        assert.ok(
          search.get(node.id)?.fields?.some((field) => field.text === note),
          node.id,
        )
        assert.ok(!JSON.stringify(cardSlots(localized, node, attribution)).includes(note))
      }
      const id = node.id
      const kind = model.semanticKind
      const marks = attribution.eventMarksByNode.get(id) ?? []
      const paths = attribution.pathGroupsByParent.get(id) ?? []
      const comment = node.comment
      for (const group of comment?.optionGroups ?? []) {
        if (group.choices.length > 1) assert.ok(paths.includes(group), id + ' missing multi-step path')
      }
      const bindings = menus.filter((menu) => menu.parentId === id)
      const metadata = menuTable.nodes[id]
      const features = new Set<string>()
      function feature(name: string, present: unknown) {
        if (present) features.add(kind + '/' + name)
      }
      const scope = saveMenus.get(id)
      if (scope) feature(scope, true)
      feature('aside', node.asideNotes?.length)
      feature('script', metadata?.scriptNoteId)
      feature('routes', node.routeBadges.length)
      feature('events', marks.length)
      feature('title', comment?.title && comment.title !== node.text)
      feature('summary', comment?.summary)
      feature('caution', comment?.caution)
      feature('select', comment?.selectSegments.length)
      feature('rules', comment?.rules?.length)
      feature('event-note', comment?.eventNote && !comment.optionGroups.length)
      feature('option-groups', comment?.optionGroups.length)
      feature(
        'path',
        paths.some((group) => group.choices.length > 1),
      )
      feature('return-menu', metadata?.returnMenuId)
      for (const jump of node.jumps) feature(jump.kind, true)
      switch (model.semanticKind) {
        case 'choice-menu':
          feature('plain', !comment && !node.asideNotes?.length && bindings.length === 1)
          feature('alternatives', bindings.length > 1)
          feature(
            'variants',
            bindings.some((menu) => menu.variants?.length),
          )
          for (const choice of bindings.flatMap((menu) => menu.choices)) {
            if (choice.outcome) feature(choice.outcome.kind, true)
            feature('extra', choice.extra)
          }
          break
        case 'choice-option':
          feature(
            'parent-note',
            hasRemainingCommentBody(model.parent, attribution.pathGroupsByParent.get(model.parent.id) ?? []),
          )
          feature('attributed', attribution.attributedGroupsByNode.has(id))
          feature('parent-caution', model.parent.comment?.caution)
          feature('referenced-menus', metadata?.menuRefs?.length)
          feature('reduced', node.returnsToReducedMenu)
          break
        case 'condition':
          feature('reference', node.conditionRef)
          feature('historical-menu', bindings.length)
          feature('formula', node.conditionFormula)
          feature('formula-with-reference', node.conditionFormula && node.conditionRef)
          feature('formula-without-comment', node.conditionFormula && !comment)
          feature('named-branches', node.conditionFormula && values[formulaBranches(section, id).yes.textId] !== '是')
          if (node.progressRequirement?.kind === 'orbs') {
            const requirement = node.progressRequirement
            feature('orbs-minimum', 'minimum' in requirement)
            feature('orbs-exact', 'exact' in requirement)
            feature('orbs-maximum', 'maximum' in requirement)
          } else if (
            node.conditionBasis &&
            !node.conditionFormula &&
            !comment?.rules &&
            !comment?.selectSegments.length
          )
            feature(node.conditionBasis, true)
          break
        case 'condition-branch':
          feature('choice', node.choiceRef)
          feature('deduplicated', node.choiceRef && model.parent.conditionRef)
          feature('fallback', !node.choiceRef && model.parent.conditionRef)
          feature('no-source', !model.source)
          feature('includes-skipped', node.includesSkipped)
          feature('formula-skip', model.parent.conditionFormula && node.skipBadge)
          feature('skipped-only', section.nodes.find((n) => n.id === id)?.skippedOnly)
          break
        case 'ending':
          feature(/Bad Ending/.test(node.text) ? 'bad' : 'positive', true)
          break
        case 'event':
          feature(node.dateRole ?? node.optionStyle ?? 'narrative', true)
          feature('context', model.context)
          feature('event-requirement', node.progressRequirement?.kind === 'event')
          break
      }
      drawerFeatures.set(id, features)
      const slots = new Set<string>([visualKind(model, node)])
      for (const badge of node.routeBadges) slots.add('badge-' + badge.effect)
      if (node.skipBadge) slots.add(node.skipBadge)
      if (scope) slots.add('save-point')
      if (marks.length) slots.add('event-badge')
      if (marks.length > 2) slots.add('event-count')
      if (hasRemainingCommentBody(node, paths)) slots.add('note')
      if (node.conditionRef) slots.add('source')
      if (node.dateRole === 'exit') slots.add('date-exit')
      else for (const jump of node.jumps) slots.add('jump-' + jump.kind)
      if (node.returnsToReducedMenu) slots.add('reduced-return')
      cardFeatures.set(id, slots)
      counts[model.semanticKind]++
      kinds.set(node.id, model.semanticKind)
      if (model.semanticKind === 'condition-branch') {
        assert.deepEqual(model.source, node.choiceRef ?? model.parent.conditionRef)
        if (model.source) assert.equal(owners.get(model.source.nodeId), model.source.sectionId)
      }
      if (model.semanticKind === 'choice-menu') {
        const live = bindings.filter((menu) => menu.role === 'live-choice')
        assert.ok(live.length)
        for (const { choices } of live)
          for (const { nodeId } of choices) {
            if (!nodeId) continue
            const dest = owners.get(nodeId)
            assert.ok(dest)
            assert.equal(showChoiceDestination('current', section.sectionId, dest), dest !== section.sectionId)
          }
      }
    }
  }
  assert.deepEqual(counts, {
    'choice-menu': 297,
    'choice-option': 652,
    condition: 246,
    'condition-branch': 473,
    ending: 49,
    event: 216,
  })
  const story = (name: string) => fs.readFileSync('packages/web/src/stories/' + name + '.stories.tsx', 'utf8')
  const catalog = story('node-detail-panel')
  const cards = story('flowchart-node-card')
  for (const source of [catalog, cards, story('side-sheet')]) {
    assert.doesNotMatch(
      source,
      /Card state|Sample node|Tell Kyou you were worried|Mark as walked|Approach the school|label:\s*['"]['"]/,
    )
    assert.ok(source.includes('loadExamples(') && source.includes('storyLocale(globals)'))
  }
  for (const kind of Object.keys(cardKinds) as (keyof typeof cardKinds)[]) {
    const name = kind
      .split('-')
      .map((part) => part[0].toUpperCase() + part.slice(1))
      .join('')
    assert.ok(catalog.includes(`export const ${name} = gallery('${kind}')`))
    for (const id of detailStoryExamples[kind]) assert.equal(kinds.get(id), kind, id)
  }
  for (const name of Object.keys(cardStoryExamples))
    assert.ok(cards.includes(`export const ${name} = cards('${name}')`))
  function checkCoverage(examples: string[], features: Map<string, Set<string>>) {
    const all = new Set([...features.values()].flatMap((set) => [...set]))
    const shown = new Set(examples.flatMap((id) => [...features.get(id)!]))
    assert.deepEqual(shown, all)
    return shown.size
  }
  const detailIds = Object.values(detailStoryExamples).flat()
  assert.equal(new Set(detailIds).size, detailIds.length)
  const drawers = checkCoverage(detailIds, drawerFeatures)
  const surfaces = checkCoverage(Object.values(cardStoryExamples).flat(), cardFeatures)
  assert.ok(drawers >= 48)
  assert.ok(surfaces >= 20)
  console.log(`Storybook covers ${drawers} drawer capabilities and ${surfaces} card kinds and slots`)
  for (const file of ['node-detail-panel.tsx', 'node-schema.ts', 'game-menu.tsx', 'flowchart-node-card.tsx']) {
    const source = fs.readFileSync(new URL('../../packages/web/src/' + file, import.meta.url), 'utf8')
    assert.doesNotMatch(source, /\b[a-z][a-z0-9_]*_\d{4}\b/i)
  }
  assert.ok(showChoiceDestination('current', 'a', 'b'))
  assert.ok(showChoiceDestination('referenced', 'a', 'a'))
  assert.ok(showChoiceDestination('historical', 'a', 'a'))
})

test('strict Zod contracts reject unknown, missing, malformed and misplaced fields', () => {
  const section = guide.sections.get('public/apr-21')!
  const condition = section.nodes.find((n) => n.id === 'apr21_0530')!
  const branch = section.nodes.find((n) => n.id === 'apr21_0540')!
  assert.ok(!schemas.section.safeParse({ ...section, unknown: true }).success)
  const annotated = section.nodes.find((node) => node.comment)!
  assert.ok(!schemas.node.safeParse({ ...annotated, comment: { ...annotated.comment, number: '1' } }).success)
  for (const patch of [
    { text: 'raw' },
    { clicks: undefined },
    { conditionRef: { ...condition.conditionRef, unknown: true } },
    { conditionFormula: { kind: 'not', expr: { kind: 'picked', ref: {} } } },
    { conditionFormula: { kind: 'any', contextChoice: 'absent', items: [{ kind: 'picked', ref: branch.choiceRef }] } },
    { routeBadges: [{ side: 'middle', key: 'key', effect: 'enter' }] },
    { jumps: [{ kind: 'retry', internal: true, target: {} }] },
  ])
    assert.ok(!schemas.node.safeParse({ ...condition, ...patch }).success)
  for (const patch of [
    { choiceRef: branch.choiceRef },
    { includesSkipped: false },
    { dateRole: 'entry' },
    { conditionRef: undefined },
    { conditionBasis: 'counter' },
    { live: true },
  ])
    assert.ok(!schemas.semantic.safeParse({ ...condition, semanticKind: 'condition', live: false, ...patch }).success)
  for (const patch of [
    { conditionRef: condition.conditionRef },
    { conditionFormula: { kind: 'picked', ref: branch.choiceRef } },
    { returnsToReducedMenu: true },
    { terminal: true },
    { live: true },
    { choiceRef: undefined, includesSkipped: true },
    { skippedOnly: true },
  ])
    assert.ok(
      !schemas.semantic.safeParse({ ...branch, semanticKind: 'condition-branch', live: false, ...patch }).success,
    )
  const failures: string[] = []
  checkNodeSchema(section, new Set([...liveChoices, branch.id]), (ok, msg) => {
    if (!ok) failures.push(msg)
  })
  assert.equal(failures.length, 1)
  assert.match(failures[0], /apr21_0540/)
})

test('flowchart cards never accept or measure prose notes', () => {
  for (const path of [
    'packages/web/src/flowchart-node-card.tsx',
    'packages/web/src/chart.tsx',
    'packages/web/src/layout.ts',
    'scripts/web/check-geometry.ts',
    'packages/web/src/card-slots.ts',
    'packages/web/src/stories/flowchart-node-card.stories.tsx',
  ]) {
    assert.doesNotMatch(
      fs.readFileSync(path, 'utf8'),
      /asideNotes|asideNoteIds|\basides\b|comment\??\.(summary|caution|eventNote)/,
    )
  }
})

test('compact badges reserve their icon exactly once and wrap into two rows', () => {
  const height = measureCardHeight(
    {
      title: 'Choice',
      hasIcon: true,
      actions: [],
      badges: [
        { kind: 'exit', label: 'A' },
        { kind: 'exit', label: 'B' },
        { kind: 'event', label: 'Event' },
        { kind: 'event', label: 'Other' },
      ],
    },
    { measureText: (label) => (label.length === 1 ? 11 : 66) },
  )
  assert.equal(height, 86)
})

test('Markdown retains punctuation and neutralizes image syntax inside labels', () => {
  assert.equal(markdownLink('Hello! ![alt](url)', '/'), String.raw`[Hello! \!\[alt\](url)](/)`)
})
