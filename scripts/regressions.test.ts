import { steamCatalogSchema } from './validate-fields.ts'
import { STEAM_ACHIEVEMENTS, achievementKey, achievementTargetKey, isAchievementUnlocked, orbKeys, presentAchievement, unlockedAchievementCount } from '../web/src/steam-achievements.ts'
import { generatePlanner } from './generate-planner.ts'
import { skipPaths, skipSource } from '../web/src/skip-causes.ts'
import { checkSkipCauses } from './validate-skip-causes.ts'
import { detailStoryExamples, cardStoryExamples } from '../web/src/stories/node-examples.ts'
import { showAdditionalSkipBadge } from '../web/src/types.ts'
import { cardKinds, classifyDetailNode, showChoiceDestination, visualKind } from '../web/src/node-schema.ts'
import { formulaBranches, formatConditionFormula } from '../web/src/condition-formula.ts'
import { crossing } from './geometry.ts'
import { buildOptionAttribution, hasRemainingCommentBody } from '../web/src/option-events.ts'
import { displayKinds, presentChapter } from '../web/src/presentation.ts'
import { renderChapterMarkdown } from '../web/src/chapter-markdown.ts'
import { getEndingMeta, maskedBadgeLabel, isSpoilerMaskedTitle, maskNodeTitle } from '../web/src/ending-meta.ts'
import { languageFromPrefix } from '../web/src/language.ts'
import type { ChapterContent } from '../web/src/chapter-types.ts'
import { computeLayout, defaultCardContent, measureCardHeight, isDrawnEdge, MIN_CARD_W } from '../web/src/layout.ts'
import { routeTextResolver, localizeComment, deduplicateVisibleMenus, liveChoiceNodes, localizeMenus, localizeSection, menuHasVisibleDetails, type SteamMenu } from '../web/src/localize-guide.ts'
import { countSchoolClears, visitedCount } from '../web/src/progress.ts'
import { boundMenus, choiceParents, type MenuTable } from '../web/src/menu-table.ts'
import type { ConditionFormula, GraphNode, NeutralComment, NeutralSection, Section } from '../web/src/types.ts'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import test from 'node:test'
import {
  resolveChoiceLabel,
  resolveChoiceRefText,
  resolveCommentTitle,
  resolveNodeLabel,
} from '../web/src/choice-ref.ts'
import { parseSelectTemplate, qualifyCommentLinks, selectSegmentText } from '../web/src/comment-template.ts'
import { createSearcher, resultContext, visibleResults } from '../web/src/search-match.ts'
import { searchLocales, type SearchDoc, type SearchIndex } from '../web/src/search-types.ts'
import { generateSearchIndexes, serializeSearchIndex, validateSearchAliases } from './generate-search.ts'
import {
  checkCommentTemplates, validCommentTarget, checkConditionFormula,
  schemas, checkNodeSchema, checkManualRequiredFields,
  checkMenuBranch,
  matchesMenuTitle,
  checkRouteRequiredFields,
  checkSectionRouteBadges,
  type Check,
  type ManualFields,
  type RouteFields,
} from './validate-fields.ts'

test('shared physical menu outcomes do not replace occurrence-specific navigation', () => {
  const shared: MenuTable = {
    menus: {
      '1004:275': {
        scene: '1004',
        menuLine: 275,
        choices: [
          { serial: '00000010', index: 0, outcome: { kind: 'retry', textId: 'retry' } },
          { serial: '00000020', index: 1 },
        ],
      },
    },
    bindings: [
      { scriptMenuId: '1004:275', parentId: 'first', role: 'live-choice', choiceNodes: ['a', 'b'] },
      { scriptMenuId: '1004:275', parentId: 'second', role: 'live-choice', choiceNodes: ['c', 'd'] },
    ],
    nodes: {},
  }
  const [first, second] = boundMenus(shared)
  assert.deepEqual(first.choices.map((choice) => choice.nodeId), ['a', 'b'])
  assert.deepEqual(second.choices.map((choice) => choice.nodeId), ['c', 'd'])
  assert.deepEqual(first.choices[0].outcome, { kind: 'retry', textId: 'retry' })
  assert.deepEqual(second.choices[0].outcome, first.choices[0].outcome)
  shared.bindings[1].choiceNodes[0] = null
  const [unchanged, changed] = boundMenus(shared)
  assert.equal(unchanged.choices[0].nodeId, 'a')
  assert.equal(changed.choices[0].nodeId, null)
  assert.deepEqual(changed.choices[0].outcome, unchanged.choices[0].outcome)
})

test('school clears count each qualifying flag once and exclude unrelated progress', () => {
  assert.equal(countSchoolClears(['clear:1', 'clear:1', 'clear:31', 'clear:32', 'Master']), 2)
})

test('visited count deduplicates guide cards and ignores stale and non-card progress', () => {
  const progress = ['p1_box_0_0', '光玉 1', 'Master', 'unknown_0010', 'apr14_10',
    'apr14_0010', 'apr14_0010', 'after_story_0010', 'apr14_0015']
  const index = new Map([['apr14_0010', true], ['after_story_0010', true]])
  assert.equal(visitedCount(progress, index), 2)
  assert.equal(visitedCount(progress, new Map()), 3)
})

function collect(run: (check: Check) => void): string[] {
  const failures: string[] = []
  run((condition, message) => {
    if (!condition) failures.push(message)
  })
  return failures
}

function validManual(): ManualFields {
  return {
    header: { dateId: 'manual.header.date' },
    contents: [{ id: 'manual_0010', labelId: 'manual.contents.label', jumps: [] }],
    legendText: [{ id: 'legend', textId: 'manual.legend.text' }],
    legendComments: [
      { id: 'comment', textId: 'manual.comment.text', comment: {} },
    ],
    credits: { textId: 'manual.credits.text' },
  }
}

function validRoutes(): RouteFields[] {
  return [
    {
      id: 'public',
      labelId: 'route.public.label',
      sections: [{ sectionId: 'public/apr-14' }],
    },
  ]
}

function manualEntries(manual: ManualFields, field: 'contents' | 'legendText' | 'legendComments') {
  return manual[field] as Array<Record<string, unknown>>
}

test('required manual and route fields accept complete synthetic data', () => {
  const failures = collect((check) => {
    checkManualRequiredFields(validManual(), check)
    checkRouteRequiredFields(validRoutes(), check)
  })
  assert.deepEqual(failures, [])
})

const manualCases: Array<[string, (manual: ManualFields) => void]> = [
  ['manual.contents missing', (manual) => delete manual.contents],
  ['manual content labelId missing', (manual) => delete manualEntries(manual, 'contents')[0]!.labelId],
  ['manual content jumps missing', (manual) => delete manualEntries(manual, 'contents')[0]!.jumps],
  ['manual legend textId missing', (manual) => delete manualEntries(manual, 'legendText')[0]!.textId],
  [
    'manual legend comment missing',
    (manual) => delete manualEntries(manual, 'legendComments')[0]!.comment,
  ],
  [
    'manual legend comment textId missing',
    (manual) => delete manualEntries(manual, 'legendComments')[0]!.textId,
  ],
  ['manual credits textId missing', (manual) => void (manual.credits = {})],
]

for (const [name, mutate] of manualCases)
  test(`required manual fields reject ${name}`, () => {
    const manual = validManual()
    mutate(manual)
    assert.notDeepEqual(collect((check) => checkManualRequiredFields(manual, check)), [])
  })

const routeCases: Array<[string, (routes: RouteFields[]) => void]> = [
  [
    'section titleId still present',
    (routes) => {
      ;(routes[0]!.sections as Array<Record<string, unknown>>)[0]!.titleId =
        'section.public/apr-14.title'
    },
  ],
]

for (const [name, mutate] of routeCases)
  test(`required route fields reject ${name}`, () => {
    const routes = validRoutes()
    mutate(routes)
    assert.notDeepEqual(collect((check) => checkRouteRequiredFields(routes, check)), [])
  })

const index = new Map([
  ['apr24_0800', { text: '抱住她' }],
  // The branch's own node-index entry deliberately lags behind.
  ['apr26_0030', { text: '紧紧抱住她' }],
])

test('linked card resolves the canonical target, not its own stale entry', () => {
  assert.equal(
    resolveChoiceRefText(index, {
      choiceRef: { sectionId: 'public/apr-24', nodeId: 'apr24_0800' },
    }),
    '抱住她',
  )
})

test('missing choiceRef target never falls back to a stale branch copy', () => {
  assert.equal(
    resolveChoiceRefText(index, {
      choiceRef: { sectionId: 'public/apr-24', nodeId: 'missing' },
    }),
    undefined,
  )
})

test('ordinary nodes keep their section-local text', () => {
  assert.equal(resolveChoiceRefText(index, {}), undefined)
})

test('linked choice-path chips and select refs resolve the canonical node label', () => {
  assert.equal(
    resolveNodeLabel(index, { sectionId: 'public/apr-24', nodeId: 'apr24_0800' }),
    '抱住她',
  )
  assert.equal(resolveNodeLabel(index, { sectionId: 'public/apr-24', nodeId: 'missing' }), undefined)
  assert.equal(resolveNodeLabel(index, undefined), undefined)
})

test('comment templates resolve node and route references', () => {
  const refs = [
    { kind: 'node' as const, sectionId: 'public/apr-24', nodeId: 'apr24_0800', color: 'red' as const },
    { kind: 'route' as const, routeId: 'nagisa', effect: 'enter' as const, color: 'blue' as const },
  ]
  const segments = parseSelectTemplate(
    'Choose {0}; or {1}.',
    refs,
    (ref) => (ref.kind === 'node' ? resolveNodeLabel(index, ref)! : '渚线进入'),
  )
  assert.deepEqual(segments, [
    { kind: 'text', text: 'Choose ' },
    {
      kind: 'ref',
      color: 'red',
      text: '抱住她',
      ref: { kind: 'node', sectionId: 'public/apr-24', nodeId: 'apr24_0800' },
    },
    { kind: 'text', text: '; or ' },
    {
      kind: 'ref',
      color: 'blue',
      text: '渚线进入',
      ref: { kind: 'route', routeId: 'nagisa' },
    },
    { kind: 'text', text: '.' },
  ])
  assert.equal(selectSegmentText(segments), 'Choose 抱住她; or 渚线进入.')
})

type NodeIndexEntry = { sectionId: string; text: string }

const numberedEndingPattern = /(?:bad ending|game over|バッドエンド)\s+\d+$/i

function readLocale<T>(lang: string, file: string): T {
  return JSON.parse(
    fs.readFileSync(new URL(`../data/locales/${lang}/${file}`, import.meta.url), 'utf8'),
  ) as T
}

const menuTable: MenuTable = JSON.parse(fs.readFileSync(new URL('../data/menus.json', import.meta.url), 'utf8'))
const liveChoices = new Set(boundMenus(menuTable).filter(menu => menu.role === 'live-choice').map(menu => menu.parentId))

const sectionRoot = new URL('../data/sections/', import.meta.url)
const sections = fs.readdirSync(sectionRoot, { recursive: true, encoding: 'utf8' })
  .filter(file => file.endsWith('.json'))
  .map(file => schemas.section.parse(JSON.parse(fs.readFileSync(new URL(file, sectionRoot), 'utf8'))))

const searchIndexes = generateSearchIndexes()
const searchers = {
  zh: createSearcher(searchIndexes.zh),
  en: createSearcher(searchIndexes.en),
  ja: createSearcher(searchIndexes.ja),
}

function searchableCopy(doc: SearchDoc): string {
  return [doc.text, ...(doc.fields ?? []).map(field => field.text)].join('\n')
}

test('route entries qualify dates and chapter transitions distinguish destinations', () => {
  const bareDate = /^(?:\d{1,2}月\d{1,2}日|[A-Za-z]+ \d{1,2})$/
  for (const lang of searchLocales) {
    const index = readLocale<Record<string, NodeIndexEntry>>(lang, 'node-index.json')
    for (const { sectionId, nodes } of sections) {
      const destinations = new Map<string, string>()
      for (const node of nodes) {
        if (node.dateRole !== 'entry') continue
        const title = index[node.id].text
        if (!sectionId.startsWith('public/')) assert.doesNotMatch(title, bareDate, lang + ' ' + node.id)
        destinations.set(title, sectionId)
      }
      for (const { kind, target } of nodes.flatMap(node => node.jumps)) {
        if (kind !== 'transition') continue
        const label = index[target.nodeId].text
        const previous = destinations.get(label)
        if (previous) assert.equal(previous, target.sectionId, lang + ' ' + sectionId + ' · ' + label)
        destinations.set(label, target.sectionId)
      }
    }
  }
})

test('Japanese menus, guide copy and UI contain no untranslated omission labels', () => {
  const root = new URL('../data/locales/ja/', import.meta.url)
  const files = fs.readdirSync(root, { recursive: true, encoding: 'utf8' })
    .filter(file => file.endsWith('.json')).map(file => new URL(file, root))
  files.push(new URL('../web/messages/ja.json', import.meta.url))
  for (const file of files) assert.doesNotMatch(fs.readFileSync(file, 'utf8'), /略去/, file.pathname)
})

function commentContext(lang: typeof searchLocales[number]) {
  const parents = choiceParents(menuTable)
  const index = readLocale<Record<string, NodeIndexEntry>>(lang, 'node-index.json')
  const nodeIndex = new Map(Object.entries(index).map(([id, entry]) => [id, { ...entry, parentId: parents.get(id) }]))
  const core = readLocale<{ values: Record<string, string> }>(lang, 'core.json').values
  return { lang, nodeIndex, core, routeText: routeTextResolver(core) }
}

// Check the assembled text, including repeated stems on either side of a Japanese inflection.
const repeatedCopy = {
  en: /\b([a-z]+)\s+\1\b/i,
  ja: /([\p{Script=Han}ぁ-んァ-ヶー]{3,})[ぁ-ん]{0,7}\1|([をでに])\2/u,
  zh: /([\p{Script=Han}]{3,})\1/u,
}

test('duplicate detection catches words, particles and repeated clauses', () => {
  assert.match('she leaves leaves the route', repeatedCopy.en)
  for (const text of ['選択肢をを選ぶ', 'ここでで選ぶ', '学校にに行く']) assert.match(text, repeatedCopy.ja)
  assert.match('おまじないでおまじないで渚に会う', repeatedCopy.ja)
  assert.match('条件を満たしているかを満たすと', repeatedCopy.ja)
  assert.match('进入资料室进入资料室', repeatedCopy.zh)
})

test('ordinary Japanese expressions and Chinese verb reduplication are valid', () => {
  const index = readLocale<Record<string, NodeIndexEntry>>('ja', 'node-index.json')
  for (const text of ['渚とともに', '選んだものの', index.fuuko_1500.text, index.after_story_0120.text]) {
    assert.doesNotMatch(text, repeatedCopy.ja)
  }
  assert.doesNotMatch('研究研究', repeatedCopy.zh)
})

const repeatedDate = /(\d+月\d+日)[^。.\n]{0,6}\1|\b((?:April|May) \d+)\b(?: · [^.\n]+? on |[^.\n]{0,30})\2\b/i

function checkNodeProse(
  lang: keyof typeof repeatedCopy,
  { id, comment: c, formulaRules, asideNotes }: Pick<GraphNode, 'id' | 'comment' | 'formulaRules' | 'asideNotes'>,
  sectionTitle?: (id: string) => string,
) {
  const bodies = [
    ...(asideNotes ?? []), c?.summary, c?.selectSegments,
    c?.cautionSegments ?? c?.caution,
    c?.eventNoteSegments ?? c?.eventNote,
    ...(c?.optionGroups ?? []).map(group => group.eventNoteSegments ?? group.eventNote),
    ...(c?.rules ?? []).map(rule => rule.segments),
    ...(formulaRules ?? []).map(rule => rule.segments),
  ]
  for (const body of bodies) {
    if (!body) continue
    const text = typeof body === 'string' ? body
      : selectSegmentText(sectionTitle ? qualifyCommentLinks(body, sectionTitle) : body)
    const source = lang + '/' + id + ' ' + text
    assert.doesNotMatch(text, repeatedCopy[lang], source)
    assert.doesNotMatch(text, repeatedDate, source)
  }
}

test('drawer and reading prose avoid repeated words, phrases and reference dates', () => {
  assert.equal(sections.length, 24)
  for (const lang of searchLocales) {
    const context = commentContext(lang)
    for (const section of sections) {
      const { values } = readLocale<{ values: Record<string, string> }>(lang, 'sections/' + section.sectionId + '.json')
      const localized = localizeSection(section, values, context)
      const { reading } = presentChapter(localized)
      for (const node of localized.nodes) checkNodeProse(lang, node)
      for (const node of reading) checkNodeProse(lang, node, key => context.core['section.' + key + '.title'])
    }
  }
})

test('Fuko prompts follow the April 22 starfish choice and prank outcomes quote the option', () => {
  const prompts = {
    zh: ['就算想还，也已经没了啊…。', '表示已经送人'],
    en: ["Even if I want to give it back, I don't know where it is...", "already gave it away"],
    ja: ['返そうにも、なくしてしまったんだが…。', '人にあげてしまったという内容'],
  }
  for (const lang of searchLocales) {
    const index = readLocale<Record<string, NodeIndexEntry>>(lang, 'node-index.json')
    const { values } = readLocale<{ values: Record<string, string> }>(lang, 'menus.json')
    const { menus } = localizeMenus(menuTable, values, new Map(Object.entries(index)))
    const menu = menus.find(m => m.parentId === 'fuuko_0230')!
    assert.equal(menu.prompt, prompts[lang][0])
    assert.ok(menu.note?.includes(prompts[lang][1]) && menu.note.includes(index.apr22_0810.text))
    const prank = menus.find(m => m.parentId === 'fuuko_0190')!.choices.find(c => c.nodeId === 'fuuko_0210')!
    assert.ok(prank.outcome?.text.includes(prank.text))
    const fuko = readLocale<{ values: Record<string, string> }>(lang, 'sections/fuuko.json').values
    assert.ok(fuko['node.fuuko_0210.aside.0'].includes(prank.text))
    if (lang === 'en') {
      assert.match(fuko['node.fuuko_1600.comment.rule.1'], /must already have chosen/)
      const nagisa = readLocale<{ values: Record<string, string> }>(lang, 'sections/nagisa.json').values
      assert.match(nagisa['node.nagisa_0050.comment.optionNote.0'], /morning of April 28.*Yoshino replaces/)
    }
  }
})

test('Steam exits and final-shot lineups keep distinct destinations and indexed hints', () => {
  const section = sections.find(s => s.sectionId === 'nagisa')!
  const hint = section.nodes.find(node => node.id === 'nagisa_1600')!.comment!
  for (const lang of searchLocales) {
    const index = readLocale<Record<string, NodeIndexEntry>>(lang, 'node-index.json')
    const values = readLocale<{ values: Record<string, string> }>(lang, 'menus.json').values
    const { menus } = localizeMenus(menuTable, values, new Map(Object.entries(index)))
    const exits = menus.flatMap(menu => menu.choices.filter(c => c.outcome?.kind === 'exit').map(c => c.nodeId))
    assert.deepEqual(exits, ['fuuko_0220', 'fuuko_0540'])
    const variants = menus.find(menu => menu.parentId === 'nagisa_1630')!.variants!
    assert.equal(variants.length, 5)
    assert.deepEqual(variants.filter(v => v.prompt).map(v => v.id), ['akio'])
    for (const variant of variants) {
      assert.deepEqual(variant.choices.map(choice => choice.nodeId), variant.active
        ? ['nagisa_1640', 'nagisa_1650'] : ['nagisa_1660', 'nagisa_1720'])
    }
    const copy = readLocale<{ values: Record<string, string> }>(lang, 'sections/nagisa.json').values
    const text = copy[hint.selectId!].replace(/\{(\d+)\}/g, (_, i) => {
      const ref = hint.selectRefs![Number(i)]
      assert.equal(ref.kind, 'node')
      return index[ref.nodeId].text
    })
    const first = text.indexOf(index.nagisa_1640.text)
    assert.ok(first >= 0 && text.indexOf(index.nagisa_1650.text) > first)
    assert.doesNotMatch(text, /\?\./)
  }
})

test('menu alternatives reflect the actual prompts in each locale', () => {
  for (const lang of searchLocales) {
    const index = readLocale<Record<string, NodeIndexEntry>>(lang, 'node-index.json')
    const values = readLocale<{ values: Record<string, string> }>(lang, 'menus.json').values
    const { menus } = localizeMenus(menuTable, values, new Map(Object.entries(index)))
    for (const [id, count] of Object.entries({
      apr15_0050: 1,
      apr22_0850: 2,
      apr21_0590: lang === 'zh' ? 1 : 2,
      apr23_0900: lang === 'en' ? 2 : 1,
      apr23_0930: lang === 'en' ? 2 : 1,
      apr18_0290: 3,
    })) {
      const live = menus.filter(menu => menu.parentId === id && menu.role === 'live-choice')
      assert.ok(live.length > 1)
      assert.equal(deduplicateVisibleMenus(live).length, count, lang + ' ' + id)
    }
  }
})

test('menu deduplication ignores source metadata and preserves every visible difference', () => {
  const choice = { index: 0, text: 'Go', nodeId: 'a' }
  const other = { index: 1, text: 'Stay', nodeId: 'b' }
  const variant = { id: 'v', active: false, partner: 'A', choices: [choice, other] }
  const menu: SteamMenu = {
    scriptMenuId: 'first', parentId: 'parent', role: 'live-choice',
    choices: [choice, other], variants: [variant],
  }
  const duplicate = {
    ...menu, scriptMenuId: 'second', note: '', choices: [other, choice],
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

test('all bound menus show choices and formula conditions are searchable in each locale', () => {
  for (const lang of searchLocales) {
    const index = readLocale<Record<string, NodeIndexEntry>>(lang, 'node-index.json')
    const values = readLocale<{ values: Record<string, string> }>(lang, 'menus.json').values
    const { menus } = localizeMenus(menuTable, values, new Map(Object.entries(index)))
    const visible = menus.filter(menuHasVisibleDetails)
    const live = visible.filter(menu => menu.role === 'live-choice')
    assert.equal(new Set(live.map(menu => menu.parentId)).size, 296)
    assert.equal(visible.length - live.length, 95)
    const docs = new Map(searchIndexes[lang].docs.map(doc => [doc.nodeId, doc]))
    for (const menu of live) {
      const key = menuTable.menus[menu.scriptMenuId].promptId
      if (!key) continue
      assert.ok(menu.prompt && menu.prompt === values[key])
      assert.doesNotMatch(menu.prompt, /[\r\n�]/)
    }
    for (const id of ['apr23_0570', 'apr24_0490']) {
      const copy = searchableCopy(docs.get(id)!)
      for (const choice of ['apr18_0600', 'apr19_0320', 'apr20_0220', 'apr21_0070', 'apr22_0140'])
        assert.ok(copy.includes(index[choice].text))
      assert.doesNotMatch(copy, /\{\d+\}|<\/?(?:blue|red)>/)
      if (lang === 'ja') assert.match(copy, /上記をすべて満たせば/)
    }
  }
})

test('Nagisa inheritance search and branch-specific Steam prompts match each locale', () => {
  for (const [lang, inherit, hat, first, retry, direct, exhausted] of [
    ['zh', '继承', '「那么…」', '首次', '自问', '走回走廊', '两处都找过'],
    ['en', 'inherit', 'Then...', 'first search', 'giving up', 'hallway', 'both rooms'],
    ['ja', '引き継', '「じゃあ…」', '初回', '諦める', '廊下', '両方の部屋'],
  ] as const) {
    assert.ok(searchers[lang](inherit).some(hit => hit.nodeId === 'nagisa_2010'))
    const index = readLocale<Record<string, NodeIndexEntry>>(lang, 'node-index.json')
    const values = readLocale<{ values: Record<string, string> }>(lang, 'menus.json').values
    const { menus } = localizeMenus(menuTable, values, new Map(Object.entries(index)))
    const live = new Map(menus.filter(menu => menu.role === 'live-choice').map(menu => [menu.parentId, menu]))
    // Message 04102600 precedes both branches. 04103300 is inside the kiss branch.
    for (const id of ['fuuko_1450', 'fuuko_1460']) assert.equal(live.get(id)?.prompt, hat)
    for (const id of ['nagisa_0300', 'nagisa_0330', 'nagisa_0340']) {
      const note = live.get(id)?.note
      assert.ok(note && note.includes(first) && note.includes(retry) && note.includes(direct), lang + '/' + id)
      assert.equal(note.includes(exhausted), id === 'nagisa_0300')
      assert.ok(!note.includes(values['menu.6428:3798.prompt']))
    }
  }
})

test('search distinguishes the hallway menus and preserves outcome notes in all locales', () => {
  for (const [lang, titleScreen, baseball, noFuko, voice, teacher] of [
    ['zh', '标题画面', '业余棒球', /不会进入风子线/, '没有角色配音', '早苗'],
    ['en', 'title screen', 'Amateur Baseball', /neither.*starts Fuko’s route/i, 'no voice acting', 'Sanae'],
    ['ja', 'タイトル画面', '草野球', /風子ルートには入らない/, '音声はない', '早苗'],
  ] as const) {
    const docs = new Map(searchIndexes[lang].docs.map(doc => [doc.nodeId, doc]))
    const hallway = ['apr26_0110', 'apr26_0130', 'gunfight_0300']
    assert.equal(new Set(hallway.map(id => docs.get(id)!.text)).size, hallway.length)
    for (const id of ['apr26_0100', 'apr26_0130', 'apr26_0170', 'gunfight_0300']) {
      const copy = searchableCopy(docs.get(id)!)
      assert.match(copy, noFuko, lang + '/' + id)
      assert.ok(copy.includes(baseball) && copy.includes(titleScreen), lang + '/' + id)
    }
    assert.ok(searchableCopy(docs.get('apr14_0080')!).includes(voice))
    for (const id of ['fuuko_1180', 'fuuko_1340', 'fuuko_1350'])
      assert.ok(searchableCopy(docs.get(id)!).includes(teacher), lang + '/' + id)
  }
})

test('search indexes comment templates and their reference targets in every chapter', () => {
  for (const lang of searchLocales) {
    const nodeIndex = readLocale<Record<string, NodeIndexEntry>>(lang, 'node-index.json')
    const core = readLocale<{ values: Record<string, string> }>(lang, 'core.json').values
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
          const expected =
            ref.kind === 'node' ? nodeIndex[ref.nodeId]?.text : routeText(ref.routeId)
          assert.ok(
            expected,
            `${lang} ${section.sectionId}/${node.id} cannot resolve ${ref.kind} ref`,
          )
          const source = ref.kind === 'node' ? ref.sectionId + '/' + ref.nodeId : 'route.' + ref.routeId
          assert.ok(
            doc.text === expected || doc.fields?.some(f => f.kind === 'reference' && f.source === source && f.text === expected),
            `${lang} search doc ${section.sectionId}/${node.id} misses resolved text ${expected}`,
          )
        }
      }
    }
  }
})

test('search keeps the caution copy and resolved reference text', () => {
  const expectations = [
    { lang: 'zh', query: '纪录仍然保存' },
    { lang: 'en', query: 'record carries over' },
    { lang: 'ja', query: '記録は初めから' },
  ] as const
  for (const { lang, query } of expectations) {
    const hit = searchers[lang](query).find(
      (doc) => doc.sectionId === 'public/apr-18' && doc.nodeId === 'apr18_0080',
    )
    assert.ok(hit, `${lang} "${query}" should find public/apr-18/apr18_0080`)
  }
})

test('search preserves chapter ownership and localized and Chinese option labels with provenance', () => {
  const zh = readLocale<Record<string, NodeIndexEntry>>('zh', 'node-index.json')
  for (const lang of searchLocales) {
    const index = searchIndexes[lang]
    assert.equal(index.schemaVersion, 3)
    assert.equal(index.lang, lang)
    const docs = new Map(index.docs.map(doc => [doc.nodeId, doc]))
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
          assert.ok(parent.fields?.some(f => f.kind === 'successor' && f.source === source && f.text === text),
            `${lang} ${from} missing successor ${source} (${text})`)
        }
      }
    }
  }
})

test('corrected option wording stays out of search results', () => {
  for (const [lang, id, stale] of [
    ['en', 'after_story_0040', '自己冷静下来'], ['en', 'after_story_0040', '不暴露就没关系'],
    ['zh', 'after_story_0670', '老实回答'],
  ] as const) {
    assert.ok(!searchableCopy(searchIndexes[lang].docs.find(d => d.nodeId === id)!).includes(stale))
    assert.ok(!searchers[lang](stale).some(doc => doc.nodeId === id))
  }
})

test('menu labels resolve canonical nodes except for a retained occurrence override', () => {
  const index = new Map([
    ['apr22_0860', { text: '帮忙' }],
    ['apr24_0030', { text: '看窗外' }],
  ])
  assert.equal(
    resolveChoiceLabel({}, index, { nodeId: 'apr22_0860', textId: 'menu.override' }),
    '帮忙',
  )
  assert.equal(
    resolveChoiceLabel(
      { 'menu.override': '帮他' },
      index,
      { nodeId: 'apr22_0860', textId: 'menu.override' },
    ),
    '帮他',
  )
  assert.equal(resolveChoiceLabel({ 'menu.shared': '去' }, index, { textId: 'menu.shared' }), '去')
  assert.equal(resolveChoiceLabel({}, index, { nodeId: 'missing' }), undefined)
})

test('comment titles fall back to the node label only when omitted', () => {
  assert.equal(resolveCommentTitle({}, {}, '帮忙'), '帮忙')
  assert.equal(resolveCommentTitle({ 'node.x.comment.title': '帮他' }, { titleId: 'node.x.comment.title' }, '帮忙'), '帮他')
})

test('numbered ending full names resolve through the search index', () => {
  for (const lang of searchLocales) {
    const nodeIndex = readLocale<Record<string, NodeIndexEntry>>(lang, 'node-index.json')
    const numbered = Object.entries(nodeIndex).filter(([, entry]) =>
      numberedEndingPattern.test(entry.text),
    )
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

test('route-qualified ending names find the intended card', () => {
  const cases = [
    { query: 'Kyou common bad ending', sectionId: 'fujibayashi', nodeId: 'fujibayashi_0670' },
    { query: 'Kyou common bad ending 2', sectionId: 'fujibayashi', nodeId: 'fujibayashi_0140' },
    { query: 'Kyou common bad ending 3', sectionId: 'fujibayashi', nodeId: 'fujibayashi_0060' },
    { query: 'Yukine common bad ending 2', sectionId: 'yukine', nodeId: 'yukine_0610' },
    { query: 'Kappei common bad ending 2', sectionId: 'kappei', nodeId: 'kappei_0260' },
  ]
  for (const entry of cases) {
    const results = searchers.en(entry.query)
    assert.ok(
      results.some((doc) => doc.sectionId === entry.sectionId && doc.nodeId === entry.nodeId),
      `${entry.query} should find ${entry.sectionId}/${entry.nodeId}`,
    )
  }
})

test('neutral search finds both Fuko truth choices and favors the affirmative choice', () => {
  const hits = searchers.en('truth')
  const affirmative = hits.findIndex(doc => doc.sectionId === 'fuuko' && doc.nodeId === 'fuuko_0240')
  const negative = hits.findIndex(doc => doc.sectionId === 'fuuko' && doc.nodeId === 'fuuko_0250')
  assert.ok(affirmative >= 0, 'truth should find Tell her the truth')
  assert.ok(negative > affirmative, "truth should find Don't tell her the truth below the affirmative choice")

  const explicitNegation = searchers.en("Don't tell her the truth")
  assert.equal(explicitNegation[0]?.nodeId, 'fuuko_0250')
  assert.ok(!explicitNegation.some(doc => doc.nodeId === 'fuuko_0240'))
})

test('search uses chart kinds, attributed events and chapter reading order', () => {
  for (const lang of searchLocales) {
    const { docs } = searchIndexes[lang]
    const event = docs.findIndex(doc => doc.nodeId === 'tomoyo_0720')
    const orb = docs.findIndex(doc => doc.nodeId === 'tomoyo_0940')
    assert.equal(docs[event].kind, 'event')
    assert.equal(docs[orb].kind, 'orb')
    assert.ok(event < orb)
    assert.ok(docs.find(doc => doc.nodeId === 'nagisa_0300')?.eventMarks?.includes('Graduation'))
  }
})

test('Spotlight ranks the playable choice before downstream checks', () => {
  const hits = searchers.zh('抱住她')
  assert.equal(hits[0].kind, 'option')
  assert.equal(hits[0].nodeId, 'apr24_0800')
  assert.equal(hits[1].nodeId, 'apr24_0780')
  assert.ok(hits.some(hit => hit.kind === 'condition_branch'))
})

test('Spotlight pins route queries above cards and demotes condition branches', () => {
  for (const [lang, query] of [['zh', '智代线'], ['en', 'Tomoyo route'], ['ja', '智代ルート']] as const) {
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
  const events = matches.filter(hit => hit.kind === 'event')
  assert.ok(events.some(hit => !ranked.includes(hit)))
  assert.deepEqual(visibleResults(matches, 'event', false, false), { total: events.length, hits: events.slice(0, 60) })
  const routes = [...new Set(ranked.map(hit => hit.routeId))]
  assert.ok(routes.length > 1)
  assert.deepEqual(visibleResults(matches, '', false, true).hits,
    routes.flatMap(route => ranked.filter(hit => hit.routeId === route)))
})

test('Spotlight distinguishes repeated cards within every section in all locales', () => {
  for (const lang of searchLocales) {
    const locale = languageFromPrefix(lang)!
    const { docs, sections } = searchIndexes[lang]
    const seen = new Set<string>()
    for (const [order, doc] of docs.entries()) {
      const { routeId, route, title } = sections[doc.sectionId]
      const hit = { ...doc, order, routeId, routeLabel: route, sectionTitle: title }
      for (const shield of [false, true]) {
        const key = JSON.stringify([shield, doc.sectionId, doc.kind, doc.text, resultContext(hit, locale, shield)])
        assert.ok(!seen.has(key), lang + '/' + doc.nodeId + ' repeats ' + key)
        seen.add(key)
      }
    }
    for (const ids of [['apr26_0140', 'apr26_0220'], ['apr26_0120', 'apr26_0200']]) {
      const query = docs.find(doc => doc.nodeId === ids[0])!.text
      const hits = searchers[lang](query).filter(hit => ids.includes(hit.nodeId))
      assert.equal(hits.length, 2)
      for (const hit of hits) {
        assert.ok(hit.parent && hit.parentNodeId)
        assert.ok(resultContext(hit, locale, true).includes(hit.parent))
      }
      assert.equal(new Set(hits.map(hit => resultContext(hit, locale, true))).size, 2)
    }
  }
})

test('shielded search matches only visible titles, badges, context and comment references', () => {
  for (const lang of searchLocales) {
    const index = searchIndexes[lang]
    const locale = languageFromPrefix(lang)!
    const masked = createSearcher(index, true)
    const raw = searchers[lang]
    const label = (id: string) => index.docs.find(doc => doc.nodeId === id)!.text
    for (const id of ['after_story_1610', 'after_story_1750', 'after_story_1760', 'after_story_1830', 'after_story_1840', 'after_story_1860']) {
      const title = label(id)
      const safe = maskNodeTitle(id, title, locale, true)
      assert.equal(masked(safe)[0]?.nodeId, id, safe)
      assert.ok(!masked(title).some(hit => hit.nodeId === id), title)
      assert.equal(raw(title)[0]?.nodeId, id, title)
    }
    for (const term of [label('after_story_1750'), lang === 'en' ? 'Naoyuki' : '直幸']) {
      assert.deepEqual(masked(term), [], term)
      assert.ok(raw(term).length)
    }
    const ending = maskNodeTitle('after_story_1860', '', locale, true)
    for (const id of ['after_story_0640', 'apr20_0120']) {
      const hit = masked(ending).find(hit => hit.nodeId === id)!
      assert.ok(hit.snippet?.includes(ending))
      assert.ok(!searchableCopy(hit).includes(label('after_story_1860')))
    }
    for (const id of ['nagisa_1330', 'nagisa_1360']) {
      const caution = (doc: SearchDoc) => doc.fields!.find(field => field.kind === 'caution')!.text
      for (const orb of ['after_story_1830', 'after_story_1840']) {
        const safe = maskNodeTitle(orb, '', locale, true)
        const hit = masked(safe).find(hit => hit.nodeId === id)!
        assert.ok(caution(hit).includes(safe))
        assert.doesNotMatch(searchableCopy(hit), /wedding|婚礼|結婚式/)
        assert.ok(!searchableCopy(hit).includes(label(orb)))
        assert.ok(!masked(label(orb)).some(hit => hit.nodeId === id))
        assert.ok(caution(raw(label(orb)).find(hit => hit.nodeId === id)!).includes(label(orb)))
      }
    }
  }
  assert.equal(createSearcher(searchIndexes.ja, true)('終盤の光玉A')[0]?.nodeId, 'after_story_1760')
})

test('route notes link the correct endings, spell marks and historical conditions', () => {
  for (const lang of searchLocales) {
    const docs = searchIndexes[lang].docs
    const card = (id: string) => docs.find(d => d.nodeId === id)!
    const links = (id: string, target: string) => card(id).fields?.some(f => f.source?.endsWith('/' + target))
    assert.ok(links('apr26_0110', 'fuuko_1870'))
    assert.ok(!searchableCopy(card('apr26_0130')).includes(card('fuuko_1870').text))
    assert.deepEqual(card('apr23_0640').eventMarks, ['Spell', 'FakeGF'])
    for (const target of ['apr21_0060', 'apr23_0640', 'apr23_0660', 'apr23_0820', 'apr23_0770'])
      assert.ok(links('apr23_0630', target))
    for (const target of ['apr21_0200', 'apr22_0620', 'apr22_0870']) assert.ok(links('apr23_0011', target))
    for (const target of ['apr24_0710', 'apr24_0720']) assert.ok(links('fuuko_0820', target))
    assert.ok(links('apr18_0140', 'apr20_0280'))
    assert.ok(links('after_story_1540', 'nagisa_1660'))
  }
  for (const id of ['apr20_0810', 'tomoyo_0870']) assert.ok(searchers.zh('找猫').some(d => d.nodeId === id))
  for (const query of ['喷气齐藤', 'Jet Saito', 'ジェット斉藤']) assert.equal(searchers.en(query)[0]?.nodeId, 'apr22_0870')
})

test('Steam gamebook titles find the April 20 entry in every locale', () => {
  for (const lang of searchLocales) {
    for (const query of ['Heartbeat☆Academy', 'Welcome to the Heartbeat☆Academy', '心跳☆学园', '心跳★学园',
      '这里是心跳★学园', 'ときめき☆学園', 'こちらときめき☆学園']) {
      const hit = searchers[lang](query)[0]
      assert.equal(hit?.nodeId, 'apr20_0360', lang + ' ' + query)
      assert.equal(hit.sectionId, 'public/apr-20')
      assert.equal(maskNodeTitle(hit.nodeId, hit.text, languageFromPrefix(lang)!, true), hit.text)
    }
  }
})

test('Spotlight masks protected parent titles in repeated branch contexts', () => {
  for (const lang of searchLocales) {
    const locale = languageFromPrefix(lang)!
    const query = searchIndexes[lang].docs.find(doc => doc.nodeId === 'after_story_1812')!.text
    const hit = searchers[lang](query).find(hit => hit.nodeId === 'after_story_1812')!
    assert.ok(hit.parent && hit.parentNodeId && isSpoilerMaskedTitle(hit.parentNodeId, true))
    assert.ok(resultContext(hit, locale, false).includes(hit.parent))
    assert.ok(!resultContext(hit, locale, true).includes(hit.parent))
    assert.ok(resultContext(hit, locale, true).includes(maskNodeTitle(hit.parentNodeId, hit.parent, locale, true)))
  }
})

test('generated search preserves public card labels and is byte-for-byte deterministic', () => {
  const generatedAgain = generateSearchIndexes()
  for (const lang of searchLocales) {
    const prior = readLocale<Record<string, NodeIndexEntry>>(lang, 'node-index.json')
    const actual = Object.fromEntries(searchIndexes[lang].docs.map(({ sectionId, nodeId, text }) =>
      [nodeId, { sectionId, text }],
    ))
    assert.deepEqual(actual, prior, lang)
    assert.equal(serializeSearchIndex(generatedAgain[lang]), serializeSearchIndex(searchIndexes[lang]), lang)
  }
})

test('search alias validation rejects stale or malformed targets', () => {
  const routes = new Set(['fuuko'])
  const cards = new Map([['fuuko_0800', 'fuuko']])
  const validate = (value: unknown) => validateSearchAliases(value, routes, cards)
  assert.throws(() => validate({ routes: { misspelled: ['ふうこ'] }, readings: {}, cards: [] }), /alias route/)
  assert.throws(() => validate({ routes: {}, readings: { '鼻': 'nose' }, cards: [] }), /invalid reading/)
  assert.throws(() => validate({ routes: {}, readings: {}, cards: [
    { sectionId: 'kappei', nodeId: 'fuuko_0800', aliases: ['はなをもむ'] },
  ] }), /alias target/)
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
    const docs = new Map(searchIndexes[lang].docs.map(doc => [doc.nodeId, doc]))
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
    assert.ok(searchers.zh(query).some(hit => hit.nodeId === 'misae_0010'), query)
  }
})

test('labeled multilingual search benchmark', (t) => {
  const cases = JSON.parse(fs.readFileSync(new URL('./fixtures/search-benchmark.json', import.meta.url), 'utf8')) as SearchBenchmarkCase[]
  const releasedSearchers = Object.fromEntries(searchLocales.map(lang => [
    lang, createSearcher(JSON.parse(serializeSearchIndex(searchIndexes[lang])) as SearchIndex),
  ]))
  const totals = new Map<string, { count: number; top1: number; top3: number }>()
  for (const { category, lang, query, expected, top, reject } of cases) {
    const hits = releasedSearchers[lang](query)
    const rank = expected.length
      ? hits.findIndex(hit => expected.some(([section, node]) => hit.sectionId === section && hit.nodeId === node))
      : hits.length ? -1 : 0
    const row = totals.get(category) ?? { count: 0, top1: 0, top3: 0 }
    row.count++
    if (rank === 0) row.top1++
    if (rank >= 0 && rank < 3) row.top3++
    totals.set(category, row)
    const summary = `${category} ${lang} "${query}" returned ${hits.slice(0, 3).map(hit => hit.nodeId).join(', ')}`
    assert.ok(rank >= 0 && rank < (top ?? 1), summary)
    assert.ok(!hits.some(hit => reject?.includes(hit.nodeId)), summary + ' with a rejected near-neighbor')
  }
  for (const [category, { count, top1, top3 }] of totals) {
    t.diagnostic(`${category}: top-1 ${top1}/${count}, top-3 ${top3}/${count}`)
  }
})

function assertExplicitDecisions(section: NeutralSection) {
  const decisions = new Set(section.nodes.filter(node => node.kind === 'condition').map(node => node.id))
  const seen = new Set<string>()
  for (const edge of section.edges) {
    if (!isDrawnEdge(edge) || decisions.has(edge.from) || liveChoices.has(edge.from)) continue
    assert.ok(!seen.has(edge.from), `${edge.from} needs a condition or live choice before splitting`)
    seen.add(edge.from)
  }
}

test('only conditions and live choices can split the drawn flow', () => {
  for (const section of sections) assertExplicitDecisions(section)
})

test('a restored second wire from a date card is rejected', () => {
  const section: NeutralSection = JSON.parse(fs.readFileSync(new URL('../data/sections/public/apr-23.json', import.meta.url), 'utf8'))
  section.edges.push({ id: 'apr23_0010--apr23_0080', from: 'apr23_0010', to: 'apr23_0080', source: 'restored' })
  assert.throws(() => assertExplicitDecisions(section), /apr23_0010 needs a condition/)
})

test('crossed ports are rejected even for wires sharing a source or target', () => {
  const h = { edge: 'a', from: 'start', to: 'end', orient: 'h' as const, fixed: 5, lo: 0, hi: 10 }
  const v = { ...h, edge: 'b', from: 'other', to: 'next', orient: 'v' as const }
  assert.equal(crossing(h, v), 'crossing')
  assert.equal(crossing(h, { ...v, from: h.from }), 'port-crossing')
  assert.equal(crossing(h, { ...v, to: h.to }), 'port-crossing')
  assert.equal(crossing(h, { ...v, fixed: h.lo }), 'crossing')
  assert.equal(crossing(h, { ...v, fixed: h.lo, lo: h.fixed }), undefined)
})

test('condition results retain branch styling unless they award a Light Orb', () => {
  const file = 'sections/public/apr-14.json'
  const neutral = JSON.parse(fs.readFileSync(new URL('../data/' + file, import.meta.url), 'utf8'))
  const { values } = readLocale<{ values: Record<string, string> }>('zh', file)
  const section = localizeSection(neutral, values, { choices: liveChoiceNodes(menuTable) })
  const kinds = displayKinds(section)
  for (const id of ['apr14_0060', 'apr14_0070']) assert.equal(kinds.get(id), 'condition_branch')
  section.nodes.find(node => node.id === 'apr14_0060')!.optionStyle = 'orb'
  assert.equal(displayKinds(section).get('apr14_0060'), 'orb')
})

test('Tomoyo combo events fit one line at 14px with space for the actual title icon', () => {
  const section: NeutralSection = JSON.parse(fs.readFileSync(new URL('../data/sections/tomoyo.json', import.meta.url), 'utf8'))
  const choices = liveChoiceNodes(menuTable)
  const { values } = readLocale<{ values: Record<string, string> }>('zh', 'sections/tomoyo.json')
  const localized = localizeSection(section, values, { choices, liveMenuIds: [...liveChoices] })
  const { nodes } = localized
  const kinds = displayKinds(localized)
  for (const id of ['tomoyo_0760', 'tomoyo_0720']) {
    const node = nodes.find(node => node.id === id)!
    assert.equal(kinds.get(id), 'event')
    const content = defaultCardContent(node)
    assert.equal(content.hasIcon, true)
    assert.equal(measureCardHeight(content), 39)
  }
  const card = { title: '字'.repeat(13), badges: [], actions: [] }
  assert.equal(measureCardHeight(card), 39)
  assert.ok(measureCardHeight({ ...card, hasIcon: true }) > 39)
  assert.equal(kinds.get('tomoyo_0940'), 'orb')
  assert.equal(kinds.get('tomoyo_0880'), 'option')
})

test('orb spending is an automatic event and never an award or a player choice', () => {
  const section: NeutralSection = JSON.parse(fs.readFileSync(new URL('../data/sections/nagisa.json', import.meta.url), 'utf8'))
  const { values } = readLocale<{ values: Record<string, string> }>('zh', 'sections/nagisa.json')
  const { nodes } = localizeSection(section, values, { choices: liveChoiceNodes(menuTable) })
  for (const id of ['nagisa_1330', 'nagisa_1360']) {
    assert.equal(nodes.find(node => node.id === id)?.optionStyle, 'event')
  }
})

test('chapter reading keeps menus together, respects joins and includes every note once', () => {
  for (const neutral of sections) {
    const file = neutral.sectionId + '.json'
    const { values } = readLocale<{ values: Record<string, string> }>('zh', 'sections/' + file)
    const { section, reading, attribution } = presentChapter(localizeSection(neutral, values))
    const { nodes } = computeLayout(section)
    const notes = section.nodes.filter(n =>
      nodes[n.id] && hasRemainingCommentBody(n, attribution.pathGroupsByParent.get(n.id) ?? []),
    )
    const ordered = reading.filter(n => hasRemainingCommentBody(n, attribution.pathGroupsByParent.get(n.id) ?? []))
    assert.deepEqual(ordered.map(n => n.id).sort(), notes.map(n => n.id).sort(), file)
    const ids = reading.map(node => node.id)
    assert.deepEqual([...ids].sort(), Object.keys(nodes).sort(), file)
    for (const { from, to } of section.edges.filter(isDrawnEdge)) {
      if (nodes[from] && nodes[to]) assert.ok(ids.indexOf(from) < ids.indexOf(to), from + ' before ' + to)
    }
    for (const id of ids.filter(id => liveChoices.has(id))) {
      const options = section.edges.filter(e => e.from === id && isDrawnEdge(e))
        .map(e => e.to).filter(to => nodes[to] && section.nodes.find(n => n.id === to)?.kind === 'option')
        .sort((a, b) => nodes[a].x - nodes[b].x)
      const start = ids.indexOf(id) + 1
      assert.deepEqual(ids.slice(start, start + options.length), options, id)
    }
  }
})

test('single-choice events move to children without leaving paths or empty notes', () => {
  for (const [day, parent, child] of [['19', 'apr19_0120', 'apr19_0150'], ['24', 'apr24_0780', 'apr24_0790']]) {
    const file = 'sections/public/apr-' + day + '.json'
    const neutral = JSON.parse(fs.readFileSync(new URL('../data/' + file, import.meta.url), 'utf8'))
    const { values } = readLocale<{ values: Record<string, string> }>('zh', file)
    const { reading, attribution } = presentChapter(localizeSection(neutral, values))
    assert.equal(attribution.pathGroupsByParent.has(parent), false)
    assert.ok(attribution.eventMarksByNode.get(child)?.length)
    assert.equal(attribution.attributedGroupsByNode.get(child)?.[0].eventNote, values['node.' + parent + '.comment.optionNote.0'])
    assert.equal(hasRemainingCommentBody(reading.find(n => n.id === parent)!, []), day === '24')
  }
})

function chapterLayout(name: string) {
  const file = 'sections/' + name + '.json'
  const neutral: NeutralSection = JSON.parse(fs.readFileSync(new URL('../data/' + file, import.meta.url), 'utf8'))
  const { values } = readLocale<{ values: Record<string, string> }>('zh', file)
  return computeLayout(presentChapter(localizeSection(neutral, values)).section)
}

test('compact card ports stay inside both endpoints even at wide joins', () => {
  for (const section of sections) {
    const { values } = readLocale<{ values: Record<string, string> }>('zh', 'sections/' + section.sectionId + '.json')
    const { nodes, edges } = computeLayout(localizeSection(section, values), { cardWidth: MIN_CARD_W })
    for (const { id, from, to, points } of edges) {
      const start = points[0].x - nodes[from].x
      const end = points.at(-1)!.x - nodes[to].x
      assert.ok(start >= 2 && start <= MIN_CARD_W - 2, id)
      assert.ok(end >= 2 && end <= MIN_CARD_W - 2, id)
    }
  }
})

test('After Story merges stay between their parents when they fork again', () => {
  const { nodes, edges } = chapterLayout('after-story')
  for (const id of ['after_story_1330', 'after_story_1770', 'after_story_1831']) {
    const parents = edges.filter(e => e.to === id).map(e => nodes[e.from].x)
    assert.ok(nodes[id].x >= Math.min(...parents) && nodes[id].x <= Math.max(...parents), id)
  }
})

test('Fuko singleton rows without bypasses share a vertical spine', () => {
  const { nodes, edges, layers } = chapterLayout('fuuko')
  const cuts = layers.filter(({ layer, ids }) => ids.length === 1 &&
    !edges.some(e => nodes[e.from].layer < layer && nodes[e.to].layer > layer))
  assert.ok(cuts.length > 1)
  assert.equal(new Set(cuts.map(({ ids }) => nodes[ids[0]].x)).size, 1)
})

test('layout contracts a hidden chain and preserves visible branches', () => {
  const ids = ['start', 'hidden1', 'hidden2', 'left', 'right']
  const section: Section = {
    sectionId: 'test', route: 'test', title: '', subtitle: '', subgraphs: [],
    nodes: ids.map((id) => ({
      id, kind: 'option', text: id, jumps: [], routeBadges: [],
      visibility: id.startsWith('hidden') ? 'hidden' : undefined,
    })),
    edges: [['start', 'hidden1'], ['hidden1', 'hidden2'], ['hidden2', 'left'],
      ['hidden1', 'right'], ['start', 'right']].map(([from, to]) => ({
      id: from + '--' + to, from, to, source: 'direct',
    })),
  }
  const layout = computeLayout(section)
  assert.deepEqual(Object.keys(layout.nodes).sort(), ['left', 'right', 'start'])
  assert.deepEqual(layout.edges.map((edge) => edge.id).sort(), ['start--left', 'start--right'])
})

test('Markdown pairs local answers with their fork in each language', () => {
  for (const [prefix, warning] of [['zh', '剧透警告'], ['en', 'Spoiler warning'], ['ja', 'ネタバレ注意']] as const) {
    for (const [id, question, answer] of [
      ['fuuko_0850', 'fuuko_0820', 'fuuko_0830'],
      ['misae_0060', 'misae_0020', 'misae_0030'],
      ['yukine_0160', 'yukine_0130', 'yukine_0140'],
    ]) {
      const sectionId = id.split('_')[0]
      const { values } = readLocale<{ values: Record<string, string> }>(prefix, 'sections/' + sectionId + '.json')
      const section = localizeSection(sections.find(s => s.sectionId === sectionId)!, values)
      const markdown = '/' + prefix + '/guide-markdown/' + sectionId
      const output = renderChapterMarkdown({
        lang: languageFromPrefix(prefix)!, sectionId, title: sectionId, route: sectionId, markdown,
        source: 'https://clannad.moe/' + prefix + '/guide/' + sectionId,
        nodes: section.nodes.map(node => ({ id: node.id, title: node.text, kind: node.kind, notes: [], groups: [] })),
      }, section.edges.filter(isDrawnEdge))
      assert.ok(output.startsWith('# ' + sectionId + '\n\n> ' + warning))
      const card = output.split('`' + id + '` · ')[1].split('\n## ')[0]
      for (const key of [question, answer]) assert.ok(card.includes(markdown + '#' + key + ')'))
      assert.doesNotMatch(output, /\]\([^)]*\/guide\//)
    }
  }
})

test('chapter Markdown keeps variants nested and retries attached to their choice', () => {
  const source = 'https://clannad.moe/en/guide/example'
  const chapter: ChapterContent = {
    lang: 'en',
    title: 'Example [April 20]',
    route: 'Common Route',
    sectionId: 'example',
    source,
    markdown: '/en/guide-markdown/example',
    nodes: [{
      id: 'example_0010',
      title: 'Decide',
      kind: 'Choice',
      notes: [[{ text: 'Returns only when the condition is met.' }]],
      groups: [
        {
          label: 'Game choices',
          ordered: true,
          items: [
            { parts: [{ text: 'Take a chance' }, { text: ' — Conditional retry', href: source + '#example_0010' }] },
            { parts: [{ text: 'Leave' }] },
          ],
        },
        {
          label: 'Other teammate variants',
          items: [{
            parts: [{ text: 'Teammate A' }],
            groups: [{ label: '', ordered: true, items: [{ parts: [{ text: 'Pass to A & B' }] }] }],
          }],
        },
      ],
    }],
  }
  const markdown = renderChapterMarkdown(chapter, [])
  assert.equal(markdown, renderChapterMarkdown(structuredClone(chapter), []))
  assert.ok(markdown.startsWith('# Example \\[April 20\\]\n'))
  assert.ok(markdown.includes('1. Take a chance[ — Conditional retry](https://clannad.moe/en/guide-markdown/example#example_0010)\n2. Leave\n'))
  assert.ok(markdown.includes('- Teammate A\n  1. Pass to A &amp; B\n'))
})

test('all 48 endings use uniform casing and script across zh, en, and ja', () => {
  const quitIds = sections.flatMap(section => section.nodes.filter(node => node.kind === 'quit').map(node => node.id))
  assert.equal(quitIds.length, 48)
  const indexes = {
    zh: readLocale<Record<string, NodeIndexEntry>>('zh', 'node-index.json'),
    en: readLocale<Record<string, NodeIndexEntry>>('en', 'node-index.json'),
    ja: readLocale<Record<string, NodeIndexEntry>>('ja', 'node-index.json'),
  }
  for (const id of quitIds) {
    if (id === 'apr23_0560') continue
    const zhText = indexes.zh[id].text
    const enText = indexes.en[id].text
    const jaText = indexes.ja[id].text
    assert.doesNotMatch(zhText, /\b(?:GOOD|BAD|TRUE)?\s*ENDING\b/, `zh ${id}: ${zhText}`)
    assert.match(zhText, /(?:Good|Bad|True) Ending|汐 Ending/, `zh ${id}: ${zhText}`)
    assert.doesNotMatch(enText, /\b(?:GOOD|BAD|TRUE)?\s*ENDING\b|\b(?:Nagisa|Fuko|Akio|Kappei|Tomoyo|Yukine|Kotomi|Misae|Kyou|Ryou|Koumura) (?:Good|Bad|True) Ending|Common Route Bad Ending|Sandlot Baseball|amateur baseball/, `en ${id}: ${enText}`)
    assert.match(enText, /(?:Good|Bad|True) Ending|Ushio Ending/, `en ${id}: ${enText}`)
    assert.doesNotMatch(jaText, /ending|共通ルート/i, `ja ${id}: ${jaText}`)
    assert.match(jaText, /(?:グッド|バッド|トゥルー)エンド|汐エンド/, `ja ${id}: ${jaText}`)
  }
})

const forbiddenCopy = {
  zh: /正在走|(?:普通|公共|渚|风子|胜平|智代|美佐枝|有纪宁|琴美|春原|幸村|杏|椋)分支|线路|光玉获得|光之玉|光的玉|“光”|「光」|春园|学院篇|草野球|后日谈|(?:BAD|GOOD|TRUE) ENDING/,
  en: /\b(?:Kyo|(?:Nagisa|Fuko|Kappei|Tomoyo|Yukine|Kotomi|Misae|Kyou|Ryou|Sunohara|Koumura|[Cc]ommon)(?:’s|'s)? branch|(?:Good|Bad|True) End|orbs? of light|Light orbs?|light orbs?|Kotomi's Affection)\b/,
  ja: /琴美|「光」|光玉|(?:渚|共通|通常)の分岐|\bEnding\b|アフターストーリー|ガンゲーム/,
}

function checkGlossary(lang: keyof typeof forbiddenCopy, text: string, source: string, condition = false) {
  assert.doesNotMatch(text, forbiddenCopy[lang], source)
  if (lang === 'en') assert.doesNotMatch(text, /\b(?:sandlot baseball|Fuuko|Yukimura)\b|'s route\b/i, source)
  const editorial = text.replaceAll('TBS official site (After Story)', '').replaceAll('CLANNAD ~After Story~', '')
  assert.doesNotMatch(editorial, /\bAfter Story\b/, source)
  // Compact status badges use single uppercase words. Prose spells out the ending class.
  if (!source.endsWith(' ui_companion_badge_true') && !source.endsWith(' ui_companion_badge_good')) assert.doesNotMatch(text, /\b(?:TRUE|GOOD)\b/, source)
  if (!condition) return
  if (lang === 'zh') assert.doesNotMatch(text, /是否|线(?:完全)?进入$/, source)
  if (lang === 'en') assert.doesNotMatch(text, /'/, source)
  assert.doesNotMatch(text, /[?？]\s*$/, source)
}

test('guide copy follows the trilingual glossary, including condition and masked titles', () => {
  const content = new URL('../web/src/content/', import.meta.url)
  const data = new URL('../data/', import.meta.url)
  for (const lang of searchLocales) {
    const locale = languageFromPrefix(lang)!
    const checkValues = (file: string, values: Record<string, string>, conditions = new Set<string>()) => {
      for (const [key, text] of Object.entries(values)) {
        checkGlossary(lang, typeof text === 'string' ? text : JSON.stringify(text), file + ' ' + key, conditions.has(key))
      }
    }
    const messages = new URL(`../web/messages/${locale}.json`, import.meta.url)
    checkValues(messages.pathname, JSON.parse(fs.readFileSync(messages, 'utf8')))
    for (const file of fs.readdirSync(content)) {
      if (file.endsWith(`.${locale}.mdx`)) checkGlossary(lang, fs.readFileSync(new URL(file, content), 'utf8'), file)
    }
    const root = new URL(`../data/locales/${lang}/`, import.meta.url)
    for (const file of fs.readdirSync(root, { recursive: true, encoding: 'utf8' })) {
      if (!file.endsWith('.json') || file === 'menus.json' || file === 'node-index.json') continue
      const { values } = readLocale<{ values: Record<string, string> }>(lang, file)
      const conditions = new Set<string>()
      if (file.startsWith('sections/')) {
        const section: NeutralSection = JSON.parse(fs.readFileSync(new URL(file, data), 'utf8'))
        for (const node of section.nodes) {
          const condition = node.kind === 'condition'
          if (condition) conditions.add(node.textId)
          const meta = getEndingMeta(node.id, locale)
          if (meta) checkValues(node.id, { ...meta })
          checkGlossary(lang, maskNodeTitle(node.id, '', locale, true), node.id, condition)
        }
      }
      checkValues(lang + '/' + file, values, conditions)
    }
  }
})

test('glossary rejects editorial variants and questions on conditions', () => {
  const invalid = {
    zh: ['正在走渚分支', '普通分支', '公共分支', '胜平分支', '线路', '光玉获得', '光之玉', '光的玉', 'BAD ENDING', 'GOOD ENDING', 'TRUE ENDING', '是否进入', '已进入？', '渚线完全进入'],
    en: ['After Story', 'Kyo', 'Fuuko', 'Yukimura', 'On Nagisa’s branch?', 'Kappei branch', "Fuko's branch", 'Common branch', 'Good End', 'Bad End', 'True End', "On Fuko's route", 'On Fuko’s route?', 'April 28: What sort of girl do you like?'],
    ja: ['ガンゲーム', '琴美', '「光」', '光玉', '渚の分岐', '共通の分岐', '通常の分岐', 'Ending', '秋生の光の玉は未取得？', '条件?'],
  }
  for (const lang of searchLocales) {
    for (const text of invalid[lang]) assert.throws(() => checkGlossary(lang, text, 'fixture', true), assert.AssertionError, text)
  }
})

test('legacy ending and Light Orb queries remain searchable after terminology normalization', () => {
  assert.ok(searchers.en("Nagisa's True Ending").some(d => d.nodeId === 'after_story_1740'))
  assert.ok(searchers.en('orb of light').some(d => d.nodeId === 'tomoyo_0940'))
  assert.ok(searchers.ja('BAD ENDING').some(d => d.nodeId === 'tomoyo_0470'))
  assert.ok(searchers.ja('共通 BAD ENDING').some(d => d.nodeId === 'misae_0150'))
  assert.ok(searchers.zh('光').some(d => d.nodeId === 'tomoyo_0940'))
  assert.ok(searchers.ja('「光」').some(d => d.nodeId === 'tomoyo_0940'))
})

test('walkthrough labels distinguish help and progress without obsolete arc labels', () => {
  for (const locale of ['zh-CN', 'en', 'ja']) {
    const raw = fs.readFileSync(new URL(`../web/messages/${locale}.json`, import.meta.url), 'utf8')
    assert.doesNotMatch(raw, /角標|春园|卡片卡片|G\[0\]|Epilogue|后日谈|後日談|page payload|マイ攻略|マイ進捗/)
    const messages = JSON.parse(raw)
    assert.equal(messages.ui_brand_subtitle, undefined)
    assert.match(messages.ui_site_home, /^CLANNAD\.MOE /)
    assert.equal(messages.ui_route_era_after, undefined)
    assert.equal(messages.ui_part_two, undefined)
    assert.ok(messages.ui_plan_event_need.includes(messages.ui_companion_tab_progress))
    assert.notEqual(messages.ui_site_guide, messages.ui_guide_overlay_btn)
  }
})

test('the Living Together bad ending quotes the exact live and historical menu choice', () => {
  const section: NeutralSection = JSON.parse(fs.readFileSync('data/sections/after-story.json', 'utf8'))
  const branch = section.nodes.find(node => node.id === 'after_story_1150')!
  assert.deepEqual(branch.choiceRef, { sectionId: 'after-story', nodeId: 'after_story_0830' })
  for (const lang of searchLocales) {
    const { values } = readLocale<{ values: Record<string, string> }>(lang, 'sections/after-story.json')
    assert.equal(values[branch.textId], undefined)
    const choice = values['node.after_story_0830.text']
    const locale = languageFromPrefix(lang)
    assert.ok(locale)
    const note = getEndingMeta('after_story_1180', locale)?.spoilerNote
    const quoted = lang === 'en' ? `“${choice}”` : `「${choice}」`
    assert.ok(note?.includes(quoted), `${lang} ending note must quote ${quoted}`)
  }
})

test('released indexes rank route spellings and the Master achievement in every locale', () => {
  for (const lang of searchLocales) {
    const find = createSearcher(JSON.parse(serializeSearchIndex(searchIndexes[lang])))
    for (const [query, section] of [['AFTERSTORY', 'after-story'], ['Fūko', 'fuuko'], ['Ryo', 'fujibayashi']]) {
      assert.equal(find(query)[0]?.sectionId, section, lang + ': ' + query)
    }
    assert.equal(find('Master')[0]?.nodeId, 'fuuko_0850')
    const orb = find({ zh: '光玉', ja: '光の玉', en: 'light orb' }[lang])
    assert.equal(orb.slice(0, 60).find(hit => hit.nodeId === 'after_story_1812')?.sourceNodeId, 'after_story_1830')
    assert.equal(find('光玉').find(hit => hit.nodeId === 'after_story_1812')?.sourceNodeId, 'after_story_1830')
    const badge = find(lang === 'en' ? 'Ushio' : '汐').find(hit => hit.nodeId === 'after_story_0800')
    assert.equal(badge?.sourceBadgeKey, 'ushio')
    assert.equal(maskedBadgeLabel(badge?.sourceBadgeKey, true, 'Character'), 'Character B')
    assert.equal(maskedBadgeLabel(badge?.sourceBadgeKey, false, 'Character'), undefined)
    assert.equal(maskedBadgeLabel('nagisa', true, 'Character'), undefined)
    assert.ok(find('AFTERSTORY').some(hit => hit.parent && hit.parentNodeId))
    assert.ok(find('4/20').some(hit => hit.date && hit.dateNodeId))
  }
})

test('the global spoiler shield masks and restores late titles in every locale', () => {
  for (const [lang, original, masked] of [
    ['zh-CN', '诞生篇', '终盘篇章'],
    ['en', 'Birth arc', 'Late Arc'],
    ['ja', '誕生編', '終盤エピソード'],
  ] as const) {
    for (const shield of [true, false, true]) {
      assert.equal(isSpoilerMaskedTitle('after_story_1610', shield), shield)
      assert.equal(maskNodeTitle('after_story_1610', original, lang, shield), shield ? masked : original)
      assert.equal(maskNodeTitle('apr15_0010', 'April 15', lang, shield), 'April 15')
    }
  }
})

test('Fuko branch tags identify the April 24 choice without revealing the ending or relationship', () => {
  for (const [locale, first, second] of [
    ['zh-CN', '4/24 · 保持这样', '4/24 · 抱住她'],
    ['en', 'Apr 24 · Stay like this', 'Apr 24 · Embrace her'],
    ['ja', '4/24・そのままでいる', '4/24・抱きしめる'],
  ] as const) {
    assert.equal(getEndingMeta('fuuko_1860', locale)?.safeTag, first)
    assert.equal(getEndingMeta('fuuko_1870', locale)?.safeTag, second)
  }
})

test('route badges distinguish direct options and assign each key only once per node', () => {
  const enter = { side: 'left', effect: 'enter', key: 'misae' } as const
  const exit = { side: 'right', effect: 'exit', key: 'misae' } as const
  type Badge = typeof enter | typeof exit
  function failures(left: Badge[], right: Badge[]) {
    return collect(check => checkSectionRouteBadges({
      nodes: [
        { id: 'menu', kind: 'selection', routeBadges: [] },
        { id: 'a', kind: 'option', routeBadges: left },
        { id: 'b', kind: 'option', routeBadges: right },
      ],
      edges: [{ from: 'menu', to: 'a' }, { from: 'menu', to: 'b' }],
    }, check))
  }
  assert.deepEqual(failures([enter], [exit]), [])
  assert.deepEqual(failures([enter], []), [])
  for (const badge of [enter, exit]) {
    assert.deepEqual(failures([badge], [badge]), [`all options of menu carry ${badge.effect}:misae`])
    assert.deepEqual(failures([enter, badge], []), ['duplicate route badge misae on a'])
  }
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

test('a menu condition answer still requires choiceRef when skipping is also allowed', () => {
  const section: NeutralSection = JSON.parse(fs.readFileSync('data/sections/public/apr-16.json', 'utf8'))
  const child = section.nodes.find(node => node.id === 'apr16_0130')!
  assert.equal(child.includesSkipped, true)
  assert.deepEqual(collect(check => checkMenuBranch(child, undefined, check)), [])
  delete child.choiceRef
  assert.deepEqual(collect(check => checkMenuBranch(child, 'Not interested', check)), [
    'missing choiceRef on menu condition branch apr16_0130',
  ])
})

test('condition formulas reject invalid operands, routes and dead options', () => {
  const nodes = new Map(['picked', 'other', 'scene'].map(id => [id, {
    sectionId: 's', node: { kind: id === 'scene' ? 'selection' : 'option' },
  }]))
  const validate = (formula: ConditionFormula) => collect(check =>
    checkConditionFormula(formula, nodes, new Map([['picked', 'scene']]), new Set(['r']), check))
  const picked = { kind: 'picked', ref: { sectionId: 's', nodeId: 'picked' } } as const
  assert.deepEqual(validate({ kind: 'all', routes: ['r'], items: [picked] }), [])
  const invalid: ConditionFormula[] = [
    { kind: 'any', items: [] }, { kind: 'all', items: [] },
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
  summaryId: 'summary', cautionId: 'caution', selectId: 'select', eventNoteId: 'note',
  rules: [{ kind: 'case', textId: 'rule' }], events: [],
  optionGroups: [{ choices: [], events: [], eventNoteId: 'option' }],
  selectRefs: [
    { kind: 'node', sectionId: 's', nodeId: 'choice', color: 'red' },
    { kind: 'route', routeId: 'r', effect: 'enter', color: 'blue' },
  ],
}
const noteTexts = { select: '', caution: '', rule: 'A', note: 'See {0}', option: 'See {1}' }
function templateErrors(changes: Record<string, string>) {
  return collect(check => checkCommentTemplates(noteFixture, { ...noteTexts, ...changes }, check))
}

test('ending references are blue and cannot turn dates into comment targets', () => {
  assert.equal(validCommentTarget('blue', 'quit'), true)
  assert.equal(validCommentTarget('red', 'quit'), false)
  assert.equal(validCommentTarget('blue', 'date'), false)
  assert.equal(validCommentTarget('red', 'condition'), false)
})

test('route references use an explicit name, a formatted title or the route label', () => {
  const resolve = routeTextResolver({
    ui_route_name: '{route} route', 'route.a.label': 'Common', 'route.b.title': 'B',
    'route.c.label': 'C', 'route.c.name': 'Sisters',
  })
  assert.deepEqual(['a', 'b', 'c'].map(resolve), ['Common', 'B route', 'Sisters'])
})

test('comment templates reject raw tags and unlinked guide references', () => {
  for (const field of Object.keys(noteTexts)) {
    for (const tag of ['red', 'blue', 'b']) {
      assert.ok(templateErrors({ [field]: '<' + tag + '>{0}{1}</' + tag + '>' }).some(error => error.includes('markup')))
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

test('plain comment bodies reject repeated words and dates without placeholders', () => {
  for (const field of ['summary', 'select', 'caution', 'note', 'option']) {
    for (const text of ['Choose the the first option', 'April 20 on April 20']) {
      const comment = localizeComment(noteFixture, { ...noteTexts, note: '', option: '', [field]: text })
      assert.throws(() => checkNodeProse('en', { id: field, comment }), assert.AssertionError, field + ' ' + text)
    }
  }
})

test('event notes and option notes own validated and localized references', () => {
  assert.deepEqual(templateErrors({}), [])
  for (const field of ['note', 'option']) {
    assert.ok(templateErrors({ [field]: '{2}' }).some(error => error.includes('out of range')))
    assert.ok(templateErrors({ [field]: '' }).some(error => error.includes('drops')))
  }
  const comment = localizeComment(noteFixture, noteTexts, {
    nodeIndex: new Map([['choice', { text: 'Choice' }]]), routeText: () => 'Route',
  })!
  assert.equal(selectSegmentText(comment.eventNoteSegments!), 'See Choice')
  assert.equal(selectSegmentText(comment.optionGroups[0].eventNoteSegments!), 'See Route')
})

test('formula rows preserve alternatives, route links, observations and De Morgan negation in every locale', () => {
  const leaf = (nodeId: string): ConditionFormula => ({ kind: 'picked', ref: { sectionId: 'public/apr-21', nodeId } })
  const index = new Map([['menu', { text: 'M' }], ['a', { text: 'A', parentId: 'menu' }],
    ['b', { text: 'B', parentId: 'menu' }], ['scene', { text: 'S' }]])
  for (const lang of searchLocales) {
    const format = (formula: ConditionFormula) => formatConditionFormula(formula, lang, index, { 'route.r.label': 'R' }, { trueBranch: 'Y', falseBranch: 'N' })
    const rows = format({ kind: 'any', items: [
      { kind: 'all', routes: ['r'], items: [leaf('a'), leaf('b')] },
      { kind: 'observed', ref: { sectionId: 'public/apr-23', nodeId: 'scene' } },
    ] })
    assert.deepEqual(rows.map(row => row.kind), ['case', 'case', 'outcome'])
    assert.deepEqual(rows[0].segments.filter(s => s.kind === 'ref').map(s => s.text), ['R', 'M', 'A', 'M', 'B'])
    assert.match(selectSegmentText(rows[1].segments), /4\/23.*S/)
    assert.match(selectSegmentText(rows[2].segments), { zh: /任一/, en: /any/, ja: /いずれか/ }[lang])
    const all = format({ kind: 'all', items: [
      { kind: 'not', expr: { kind: 'all', items: [leaf('a'), { kind: 'not', expr: leaf('b') }] } },
      { kind: 'not', expr: leaf('b') },
    ] })
    assert.deepEqual(all.map(row => row.kind), ['require', 'exclude', 'outcome'])
    const [first, second, outcome] = all.map(row => selectSegmentText(row.segments))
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
      const { values } = readLocale<{ values: Record<string, string> }>(lang, 'sections/' + section.sectionId + '.json')
      const data = localizeSection(section, values, { lang, nodeIndex, core })
      for (const node of data.nodes.filter(n => n.conditionFormula)) {
        count++
        const rows = node.formulaRules!
        const links = rows.flatMap(row => row.segments.flatMap(segment =>
          segment.kind === 'ref' && segment.ref.kind === 'node' ? [segment.ref.nodeId] : []))
        if (node.id === 'apr18_0770') assert.deepEqual(links, ['apr18_0520', 'apr18_0530'])
        if (node.id === 'apr23_0500') assert.ok(links.includes('apr19_0310') && !links.includes('apr18_0590'))
        assert.equal(rows.at(-1)?.kind, 'outcome')
        const result = selectSegmentText(rows.at(-1)!.segments)
        const { yes, no } = formulaBranches(section, node.id)
        const [left, right] = [nodeIndex.get(yes.id)!.text, nodeIndex.get(no.id)!.text]
        assert.ok(result.includes({
          zh: '进入「' + left + '」', en: 'follow “' + left + '”', ja: '「' + left + '」、',
        }[lang]) && result.endsWith({
          zh: '进入「' + right + '」。', en: 'otherwise follow “' + right + '”.', ja: '「' + right + '」へ進みます。',
        }[lang]), result)
        assert.throws(() => formulaBranches({ ...section, edges: section.edges.filter(e => e.to !== yes.id) }, node.id))
        assert.throws(() => formulaBranches({ ...section, nodes: section.nodes.map(n => n === no
          ? { ...n, scriptPoints: yes.scriptPoints } : n) }, node.id))
      }
    }
    assert.equal(count, 20)
  }
})

test('the complete drawer catalog follows the six semantic contracts', () => {
  assert.equal(sections.length, 24)
  const owners = new Map(sections.flatMap(section => section.nodes.map(node => [node.id, section.sectionId] as const)))
  assert.equal(owners.size, 1917)
  const counts = { 'choice-menu': 0, 'choice-option': 0, condition: 0, 'condition-branch': 0, ending: 0, event: 0 }
  const menus = boundMenus(menuTable)
  const kinds = new Map<string, string>()
  const saveMenus = new Map(generatePlanner().savePoints.map(point => [point.menu, point.scope]))
  const drawerFeatures = new Map<string, Set<string>>()
  const cardFeatures = new Map<string, Set<string>>()
  const search = new Map(searchIndexes.zh.docs.map(doc => [doc.nodeId, doc]))
  for (const section of sections) {
    checkNodeSchema(section, liveChoices, (ok, message) => assert.ok(ok, message))
    const { values } = readLocale<{ values: Record<string, string> }>('zh', 'sections/' + section.sectionId + '.json')
    const localized = localizeSection(section, values, { choices: liveChoiceNodes(menuTable), liveMenuIds: [...liveChoices] })
    const attribution = buildOptionAttribution(localized)
    const chart = displayKinds(localized)
    for (const node of localized.nodes) {
      const model = classifyDetailNode(node, localized, liveChoices)
      assert.equal(chart.get(node.id), visualKind(model, node))
      assert.equal(search.get(node.id)?.kind, chart.get(node.id), node.id)
      for (const note of node.asideNotes ?? []) {
        assert.ok(search.get(node.id)?.fields?.some(field => field.text === note), node.id)
        assert.ok(!JSON.stringify(defaultCardContent(node)).includes(note))
      }
      const id = node.id
      const kind = model.semanticKind
      const marks = attribution.eventMarksByNode.get(id) ?? []
      const paths = attribution.pathGroupsByParent.get(id) ?? []
      const comment = node.comment
      for (const group of comment?.optionGroups ?? []) {
        if (group.choices.length > 1) assert.ok(paths.includes(group), id + ' missing multi-step path')
      }
      const bindings = menus.filter(menu => menu.parentId === id)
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
      feature('path', paths.some(group => group.choices.length > 1))
      feature('return-menu', metadata?.returnMenuId)
      for (const jump of node.jumps) feature(jump.kind, true)
      switch (model.semanticKind) {
        case 'choice-menu':
          feature('plain', !comment && !node.asideNotes?.length && bindings.length === 1)
          feature('alternatives', bindings.length > 1)
          feature('variants', bindings.some(menu => menu.variants?.length))
          for (const choice of bindings.flatMap(menu => menu.choices)) {
            if (choice.outcome) feature(choice.outcome.kind, true)
            feature('extra', choice.extra)
          }
          break
        case 'choice-option':
          feature('parent-note', hasRemainingCommentBody(model.parent, attribution.pathGroupsByParent.get(model.parent.id) ?? []))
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
          } else if (node.conditionBasis && !node.conditionFormula && !comment?.rules && !comment?.selectSegments.length)
            feature(node.conditionBasis, true)
          break
        case 'condition-branch':
          feature('choice', node.choiceRef)
          feature('deduplicated', node.choiceRef && model.parent.conditionRef)
          feature('fallback', !node.choiceRef && model.parent.conditionRef)
          feature('no-source', !model.source)
          feature('includes-skipped', node.includesSkipped)
          feature('formula-skip', model.parent.conditionFormula && node.routeBadges.some(b => b.effect === 'untrigger'))
          feature('skipped-only', section.nodes.find(n => n.id === id)?.skippedOnly)
          break
        case 'ending':
          feature('masked', isSpoilerMaskedTitle(id, true))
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
      if (showAdditionalSkipBadge(node)) slots.add('skipped')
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
        if (node.id === 'apr21_0540') assert.equal(model.source?.nodeId, 'apr20_0290')
      }
      if (model.semanticKind === 'choice-menu') {
        const live = bindings.filter(menu => menu.role === 'live-choice')
        assert.ok(live.length)
        for (const { choices } of live) for (const { nodeId } of choices) {
          if (!nodeId) continue
          const dest = owners.get(nodeId)
          assert.ok(dest)
          assert.equal(showChoiceDestination('current', section.sectionId, dest), dest !== section.sectionId)
        }
      }
    }
  }
  assert.deepEqual(counts, { 'choice-menu': 296, 'choice-option': 650, condition: 242, 'condition-branch': 465, ending: 48, event: 216 })
  const story = (name: string) => fs.readFileSync('web/src/stories/' + name + '.stories.tsx', 'utf8')
  const catalog = story('node-detail-panel')
  const cards = story('flowchart-node-card')
  for (const source of [catalog, cards, story('side-sheet')]) {
    assert.doesNotMatch(source, /Card state|Sample node|Tell Kyou you were worried|Mark as walked|Approach the school|label:\s*['"]['"]/)
    assert.ok(source.includes('loadExamples(') && source.includes('storyLocale(globals)'))
  }
  for (const kind of Object.keys(cardKinds) as (keyof typeof cardKinds)[]) {
    const name = kind.split('-').map(part => part[0].toUpperCase() + part.slice(1)).join('')
    assert.ok(catalog.includes(`export const ${name} = gallery('${kind}')`))
    for (const id of detailStoryExamples[kind]) assert.equal(kinds.get(id), kind, id)
  }
  for (const name of Object.keys(cardStoryExamples)) assert.ok(cards.includes(`export const ${name} = cards('${name}')`))
  function checkCoverage(examples: string[], features: Map<string, Set<string>>) {
    const all = new Set([...features.values()].flatMap(set => [...set]))
    const shown = new Set(examples.flatMap(id => [...features.get(id)!]))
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
    const source = fs.readFileSync(new URL('../web/src/' + file, import.meta.url), 'utf8')
    assert.doesNotMatch(source, /\b[a-z][a-z0-9_]*_\d{4}\b/i)
  }
  assert.ok(showChoiceDestination('current', 'a', 'b'))
  assert.ok(showChoiceDestination('referenced', 'a', 'a'))
  assert.ok(showChoiceDestination('historical', 'a', 'a'))
})

test('strict Zod contracts reject unknown, missing, malformed and misplaced fields', () => {
  const section = schemas.section.parse(JSON.parse(fs.readFileSync('data/sections/public/apr-21.json', 'utf8')))
  const condition = section.nodes.find(n => n.id === 'apr21_0530')!
  const branch = section.nodes.find(n => n.id === 'apr21_0540')!
  assert.ok(!schemas.section.safeParse({ ...section, unknown: true }).success)
  const annotated = section.nodes.find(node => node.comment)!
  assert.ok(!schemas.node.safeParse({ ...annotated, comment: { ...annotated.comment, number: '1' } }).success)
  for (const patch of [
    { text: 'raw' }, { clicks: undefined }, { conditionRef: { ...condition.conditionRef, unknown: true } },
    { conditionFormula: { kind: 'not', expr: { kind: 'picked', ref: {} } } },
    { conditionFormula: { kind: 'any', contextChoice: 'absent', items: [{ kind: 'picked', ref: branch.choiceRef }] } },
    { routeBadges: [{ side: 'middle', key: 'key', effect: 'enter' }] },
    { jumps: [{ kind: 'retry', internal: true, target: {} }] },
  ]) assert.ok(!schemas.node.safeParse({ ...condition, ...patch }).success)
  for (const patch of [
    { choiceRef: branch.choiceRef }, { includesSkipped: false }, { dateRole: 'entry' },
    { conditionRef: undefined }, { conditionBasis: 'counter' }, { live: true },
  ]) assert.ok(!schemas.semantic.safeParse({ ...condition, semanticKind: 'condition', live: false, ...patch }).success)
  for (const patch of [
    { conditionRef: condition.conditionRef }, { conditionFormula: { kind: 'picked', ref: branch.choiceRef } },
    { returnsToReducedMenu: true }, { terminal: true }, { live: true },
    { choiceRef: undefined, includesSkipped: true }, { skippedOnly: true },
  ]) assert.ok(!schemas.semantic.safeParse({ ...branch, semanticKind: 'condition-branch', live: false, ...patch }).success)
  const failures: string[] = []
  checkNodeSchema(section, new Set([...liveChoices, branch.id]), (ok, msg) => { if (!ok) failures.push(msg) })
  assert.equal(failures.length, 1)
  assert.match(failures[0], /apr21_0540/)
})

test('flowchart cards never accept or measure prose notes', () => {
  for (const path of ['web/src/flowchart-node-card.tsx', 'web/src/chart.tsx', 'web/src/layout.ts',
    'scripts/check-geometry.ts', 'web/src/stories/flowchart-node-card.stories.tsx']) {
    assert.doesNotMatch(fs.readFileSync(path, 'utf8'), /asideNotes|asideNoteIds|\basides\b|comment\??\.(summary|caution|eventNote)/)
  }
})

test('compact badges reserve their icon exactly once and wrap into two rows', () => {
  const height = measureCardHeight({
    title: 'Choice', hasIcon: true, actions: [],
    badges: [
      { kind: 'exit', label: 'A' }, { kind: 'exit', label: 'B' },
      { kind: 'event', label: 'Event' }, { kind: 'event', label: 'Other' },
    ],
  }, { measureText: label => label.length === 1 ? 11 : 66 })
  assert.equal(height, 86)
})

test('Nagisa’s April 26 tag covers leaving and missing the carving scene', () => {
  for (const [lang, tag, skip] of [
    ['zh-CN', '4/18 · 离开或跳过雕刻', /跳过.*转身离开/],
    ['en', 'Apr 18 · Left or skipped carving', /skip.*Leave/],
    ['ja', '4/18・彫刻を見ずに進む', /通らない.*立ち去る/],
  ] as const) {
    const meta = getEndingMeta('apr26_0140', lang)!
    assert.equal(meta.safeTag, tag)
    assert.match(meta.spoilerNote!, skip)
  }
})

test('every skipped condition branch has verified incoming paths', () => {
  const planner = generatePlanner()
  assert.deepEqual(new Set(planner.sections), new Set(sections.map(section => section.sectionId)))
  assert.equal(planner.sections.length, 24)
  const data = schemas.skipCauses.parse(JSON.parse(fs.readFileSync('data/skip-causes.json', 'utf8')))
  const verify = () => checkSkipCauses(data, sections, planner, (ok, message) => assert.ok(ok, message))
  assert.deepEqual(verify(), { branches: 119, sources: 48, formulas: 1 })
  const node = (id: string) => sections.flatMap(s => s.nodes).find(n => n.id === id)!
  for (const id of ['gunfight_0370', 'apr24_0440', 'after_story_1390']) {
    assert.ok(node(id).choiceRef && !node(id).includesSkipped && !node(id).routeBadges.length)
  }
  assert.ok(node('nagisa_0730').includesSkipped && !node('nagisa_0730').routeBadges.length)
  const trigger = node('gunfight_0370')
  trigger.routeBadges.push(...node('gunfight_0380').routeBadges)
  assert.throws(verify, /skip belongs to the absent-only sibling/)
  trigger.routeBadges.pop()
  for (const lang of searchLocales) {
    const index = readLocale<Record<string, NodeIndexEntry>>(lang, 'node-index.json')
    for (const { expr } of Object.values(data.causes)) for (const { ref, parentId } of expr.items) {
      for (const id of [parentId, ref.nodeId]) {
        assert.equal(index[id].sectionId, ref.sectionId)
        assert.ok(index[id].text.trim(), lang + ' skip link ' + id)
      }
    }
  }
  function bypasses(id: string) {
    const section = sections.find(s => s.nodes.some(n => n.id === id))!
    const parent = section.edges.find(e => e.to === id)!.from
    const source = skipSource(section.nodes.find(n => n.id === parent)!, section.nodes.find(n => n.id === id)!, data)!
    const paths = skipPaths(source, data)
    assert.equal(paths.excluded, false)
    return paths.items.map(item => item.nodeId)
  }
  assert.deepEqual(bypasses('apr22_0480'), ['apr20_0170', 'apr20_0190', 'apr20_0100'])
  const invitation = bypasses('apr24_0530')
  assert.ok(invitation.includes('apr22_0490') && !invitation.includes('apr22_0480'))
  for (const id of ['apr17_0310', 'apr18_0720', 'apr18_0510']) {
    assert.deepEqual(bypasses(id), ['apr16_0340', 'apr16_0400', 'apr15_0250', 'apr15_0130'])
  }
  assert.deepEqual(bypasses('apr23_0990'), ['apr22_0710', 'apr22_0640'])
  const prank = bypasses('apr24_0650')
  for (const id of ['apr23_0950', 'apr23_0990', 'apr22_0710', 'apr22_0640']) assert.ok(prank.includes(id))
  for (const [source, cause] of Object.entries(data.causes)) {
    if (!cause.bypasses) continue
    for (const [i, row] of cause.bypasses.entries()) {
      cause.bypasses.splice(i, 1)
      assert.throws(verify, new RegExp(source + ': missing bypass ' + row.parentId + '→' + row.nodeId))
      cause.bypasses.splice(i, 0, row)
    }
  }
  const third = data.causes.apr23_1000.bypasses!
  third.push({ parentId: 'apr23_0530', nodeId: 'apr23_0540' })
  assert.throws(verify, /invalid bypass/)
  third.pop()
  const help = data.causes.apr22_0500.bypasses![0]
  help.nodeId = 'apr22_0480'
  assert.throws(verify, /invalid bypass/)
  help.nodeId = 'apr22_0490'
  const cause = data.causes.after_story_0820
  delete data.causes.after_story_0820
  assert.throws(verify, /after_story_1170: missing skip cause/)
  data.causes.after_story_0820 = cause
  cause.expr.items[0] = data.causes.after_story_0110.expr.items[0]
  assert.throws(verify, /after_story_0820: uncovered skip path/)
  cause.expr.items = []
  assert.equal(schemas.skipCauses.safeParse(data).success, false)
})

test('brand dango mark and favicon stay lineless, flat, and geometrically synced', () => {
  const favicon = fs.readFileSync('web/public/favicon.svg', 'utf8')
  const brand = fs.readFileSync('web/src/brand.tsx', 'utf8')
  const dangoBlock = brand.slice(brand.indexOf('export function DangoSvg'))
  for (const [name, src] of [['favicon.svg', favicon], ['DangoSvg', dangoBlock]]) {
    assert.doesNotMatch(src, /\bstroke\b|stroke-/i, `${name} must stay lineless`)
    assert.doesNotMatch(src, /Gradient|clipPath/i, `${name} must stay flat without gradients or clip paths`)
  }
  const paths = (src: string) => [...src.matchAll(/\bd="([^"]+)"/g)].map(match => match[1])
  const ellipses = (src: string) =>
    [...src.matchAll(/<ellipse\s+cx="([^"]+)"\s+cy="([^"]+)"\s+rx="([^"]+)"\s+ry="([^"]+)"/g)].map(m => m.slice(1, 5))
  assert.deepEqual(paths(favicon), paths(dangoBlock))
  assert.equal(paths(favicon).length, 4)
  assert.deepEqual(ellipses(favicon), ellipses(dangoBlock))
  assert.equal(ellipses(favicon).length, 2)
  const sakura = brand.match(/sakura:\s*\{([^}]+)\}/)?.[1] ?? ''
  const sakuraHexes = [...sakura.matchAll(/#[0-9a-f]{6}/gi)].map(m => m[0].toLowerCase())
  const faviconDangoHexes = [...favicon.slice(favicon.indexOf('<g ')).matchAll(/fill="(#[0-9a-f]{6})"/gi)]
    .map(m => m[1].toLowerCase())
  assert.equal(sakuraHexes.length, 4)
  assert.deepEqual([...new Set(faviconDangoHexes)], sakuraHexes)
})

test('Steam catalog rejects broken order, duplicate names, invalid fields and missing translations', () => {
  assert.ok(steamCatalogSchema.safeParse(STEAM_ACHIEVEMENTS).success)
  for (const patch of [{ flag: 102 }, { id: 'ACH_FUKO' }, { targetId: 'wrong' }, { ja: { title: '', description: 'x' } }]) {
    assert.equal(steamCatalogSchema.safeParse([{ ...STEAM_ACHIEVEMENTS[0], ...patch }, ...STEAM_ACHIEVEMENTS.slice(1)]).success, false)
  }
})

test('Steam progress and hidden slots agree with the graph without loading it on the home page', () => {
  const data = generatePlanner()
  assert.deepEqual(orbKeys, new Set(data.targets.filter(t => t.kind === 'orb').map(t => 'clear:' + t.flag)))
  const all: string[] = []
  for (const a of STEAM_ACHIEVEMENTS) {
    if (a.kind === 'all-achievements') continue
    if (a.kind === 'target') {
      const t = data.targets.find(item => item.id === a.targetId)!
      const key = achievementTargetKey(a)
      if (key.startsWith('clear:')) {
        const source = data.clears[Number(key.slice(6))]
        assert.equal(source.split('_')[0], t.id.split('_')[0])
        assert.ok(isAchievementUnlocked(a, [key]))
      } else assert.equal(key, t.kind === 'achievement' ? achievementKey(a.id) : t.eventKey ?? t.id)
      all.push(key)
    } else all.push(achievementKey(a.id))
  }
  assert.equal(unlockedAchievementCount(all), 22)
  const marks = STEAM_ACHIEVEMENTS.filter(a => a.kind !== 'all-achievements').map(a => achievementKey(a.id))
  for (const key of marks) assert.equal(unlockedAchievementCount(marks.filter(k => k !== key)), 20)
  for (const lang of ['zh-CN', 'en', 'ja'] as const) {
    for (const [i, a] of STEAM_ACHIEVEMENTS.entries()) {
      const locked = presentAchievement(a, lang, true, [])
      assert.equal(locked.masked, i >= 2)
      if (locked.masked) {
        assert.ok(locked.title.endsWith('#' + (i - 1)))
        assert.notEqual(locked.description, a[lang].description)
        if (i > 2) assert.deepEqual(presentAchievement(a, lang, true, ['clear:1']), locked)
      }
      for (const view of [presentAchievement(a, lang, false, []), presentAchievement(a, lang, true, [achievementKey(a.id)])]) {
        assert.equal(view.title, a[lang].title)
        assert.equal(view.description, a[lang].description)
      }
    }
  }
})

test('visiting cards alone does not unlock gamebook or Jet Saito achievements', () => {
  const book = STEAM_ACHIEVEMENTS.find(a => a.id === 'ACH_GAMEBOOK')!
  assert.equal(isAchievementUnlocked(book, ['apr20_0360', 'apr20_0690', 'apr20_0780']), false)
  assert.equal(isAchievementUnlocked(book, ['ach:ACH_GAMEBOOK']), true)
  const jet = STEAM_ACHIEVEMENTS.find(a => a.id === 'ACH_JET_SAITOU')!
  assert.equal(isAchievementUnlocked(jet, ['apr22_0870']), false)
  assert.equal(isAchievementUnlocked(jet, ['ach:ACH_JET_SAITOU']), true)
})

test('Steam unlocks distinguish spent Light Orbs, held totals and shared Fuko clears', () => {
  const unlocked = (id: string, ...keys: string[]) =>
    isAchievementUnlocked(STEAM_ACHIEVEMENTS.find(a => a.id === id)!, keys)
  for (const key of ['clear:2', 'fuuko_1700', 'fuuko_1860', 'fuuko_1870']) assert.ok(unlocked('ACH_FUKO', key))
  assert.ok(unlocked('ACH_FIRST_LIGHT', 'clear:3', 'clear:32'))
  assert.ok(!unlocked('ACH_FIRST_LIGHT', 'clear:1'))
  assert.ok(!unlocked('ACH_ALL_LIGHTS', ...orbKeys))
  const slots = Array.from({ length: 13 }, (_, i) => 'orb:' + (i + 1))
  assert.ok(!unlocked('ACH_ALL_LIGHTS', ...slots.slice(1)))
  assert.ok(unlocked('ACH_ALL_LIGHTS', ...slots))
})
