import { boundMenus } from '@clannad/core/menu-table'
import { localizeMenus, variantChoiceLabels } from '../../packages/web/src/localize-guide.ts'
import { activeSavePoints } from '../../packages/web/src/save-points.ts'
import { schoolClearLabel } from '../../packages/web/src/school-label.ts'
import assert from 'node:assert/strict'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { test } from 'vitest'
import { generateGraph, generatePlanner } from '../planner/generate-planner.ts'
import { createPathPlanner } from '@clannad/core/path-planner'
import type { NeutralSection } from '@clannad/core/types'
import { guide } from './guide-fixture.ts'
import { data } from './planner-snapshot.ts'
import { planner } from './planner-fixture.ts'

test('full regeneration ignores translated labels and unordered bindings', () => {
  const partition = (graph: typeof data, label: (id: string) => string) =>
    [
      ...activeSavePoints(graph, () => false, label, JSON.stringify, String, createPathPlanner(graph).requirements([])),
    ].map(([menu, point]) => [
      menu,
      point.arms.map((arm) => [
        arm.choice,
        arm.destinations.map((d) => [d.id, d.prior.map((r) => [r.outcome, r.alternatives])]),
      ]),
    ])
  const expected = partition(data, (id) => id)
  const changed = loadGuide((file) => {
    const raw = readGuideJson(file)
    if (file === 'menus.json') (raw as typeof guide.menuTable).bindings.reverse()
    if (file.startsWith('sections/')) (raw as NeutralSection).clearAwards?.reverse()
    if (file.startsWith('locales/en/sections/')) {
      const { values } = raw as { values: Record<string, string> }
      // Collide the translated text while keeping required numeric slots intact.
      for (const key of Object.keys(values))
        if (key.endsWith('.text')) values[key] = 'same' + (values[key].match(/\{[^{}]+\}/g) ?? []).join('')
    }
    return raw
  })
  const regenerated = generatePlanner(changed)
  assert.equal(JSON.stringify(regenerated), JSON.stringify(data))
  const collidedIndex = changed.buildNodeIndex('en')
  assert.deepEqual(
    partition(regenerated, () => 'same'),
    expected,
  )
  assert.deepEqual(
    partition(regenerated, (id) => collidedIndex[id]?.text ?? id),
    expected,
  )
  const enIndex = guide.buildNodeIndex('en')
  assert.deepEqual(
    partition(regenerated, (id) => {
      const text = enIndex[id]?.text ?? id
      return text === 'Yes' ? 'No' : text === 'No' ? 'Yes' : text
    }),
    expected,
  )
})

test('save examples supply the earlier room and lunch choices in play order', () => {
  function check(graph: typeof data) {
    const hints = activeSavePoints(
      graph,
      () => false,
      (id) => id,
      JSON.stringify,
      String,
      planner.requirements([]),
    )
    const rooms = new Set<string>()
    for (const point of hints.values())
      for (const arm of point.arms)
        for (const dest of arm.destinations) {
          const run = dest.prior
            .filter((r) => r.alternatives.length === 1)
            .flatMap((r) => r.alternatives[0].map(([, c]) => c))
          function before(choice: string, ...keys: string[]) {
            const at = run.indexOf(choice)
            if (at < 0) return
            assert.ok(
              keys.some((key) => run.slice(0, at).includes(key)),
              point.menu + ' missing access to ' + choice,
            )
          }
          if (run.includes('apr18_0310')) rooms.add(point.menu)
          before('apr18_0310', 'apr17_0440', 'apr17_0530')
          before('apr17_0530', 'apr17_0490')
          before('apr17_0490', 'apr17_0460')
          before('apr17_0440', 'apr17_0400')
          before('apr17_0400', 'apr17_0370')
          before('apr18_0590', 'apr18_0560')
          before('apr18_0600', 'apr18_0560')
        }
    for (const menu of ['apr18_0580', 'apr20_0210', 'apr23_1100', 'apr24_0380', 'apr24_0820'])
      assert.ok(rooms.has(menu), menu)
  }
  check(data)
  const changed = loadGuide()
  const room = changed.sections.get('public/apr-18')!.nodes.find((n) => n.id === 'apr18_0310')!
  assert.ok(room.kind === 'option')
  room.requiresClause = 'library'
  const regenerated = generatePlanner(changed)
  assert.throws(() => check(regenerated), /missing access to apr18_0310/)
})

test('colliding greetings keep distinct menu context and orb destinations use the card title', () => {
  for (const locale of ['zh', 'en', 'ja'] as const) {
    const index = guide.buildNodeIndex(locale)
    const label = (id: string, route?: string) =>
      route ?? (['apr17_0440', 'apr17_0530'].includes(id) ? 'Greeting' : index[id].text)
    const hints = activeSavePoints(data, () => false, label, JSON.stringify, String, planner.requirements([]))
    const destinations = (menu: string) => hints.get(menu)!.arms.flatMap((a) => a.destinations)
    const reasons = destinations('apr18_0290').find((d) => d.id === 'gunfight_0760')!.prior
    const both = reasons.find((r) => r.alternatives.length === 2)!.label
    for (const id of ['apr17_0420', 'apr17_0510']) assert.ok(both.includes(index[id].text), both)
    for (const [menu, id] of [
      ['apr20_0210', 'tomoyo_0930'],
      ['apr21_0080', 'tomoyo_0940'],
    ]) {
      assert.equal(destinations(menu).find((d) => d.id === id)?.label, index[id].text)
      if (locale === 'en') {
        const prior = destinations(menu).flatMap((dest) => dest.prior)
        assert.ok(
          prior.some((reason) => reason.label.includes('April 17 Follow him (Sunohara challenges Tomoyo (round 4))')),
          menu,
        )
      }
    }
  }
})

const partners = [
  ['tomoyo', 'nagisa_0520', 'Give Tomoyo the last shot', '最后就交给智代', '最後は智代に'],
  ['kyou', 'nagisa_0600', 'Let Kyou take the last shot', '最后就交给杏', '最後は杏に'],
  ['misae', 'nagisa_0930', 'Give Misae-san the last shot', '最后就交给美佐枝小姐', '最後は美佐枝さんに'],
  ['yoshino', 'nagisa_1510', 'Give Yoshino Yusuke the last shot', '最后就交给芳野祐介', '最後は芳野祐介に'],
  ['akio', 'nagisa_1580', 'Give him the last shot', '最后交给大叔来', '最後はオッサンに'],
] as const

test('partner variant bindings point to real teammate nodes and localize each partner choice', () => {
  const raw = guide.menuTable.menus['6430:4376']
  assert.ok(raw)
  const binding = boundMenus(guide.menuTable).find((menu) => menu.scriptMenuId === '6430:4376')
  assert.ok(binding)
  const nodeIds = new Set([...guide.sections.values()].flatMap((section) => section.nodes.map(({ id }) => id)))
  const boundById = new Map(raw.variants?.map((variant) => [variant.id, variant.partnerNodeId]))
  for (const [id, nodeId] of partners) {
    assert.deepEqual(boundById.get(id), nodeId)
    assert.ok(nodeIds.has(nodeId), 'Unknown partner history node ' + nodeId)
  }
  assert.deepEqual(binding.choiceNodes, ['nagisa_1640', 'nagisa_1650'])

  for (const locale of ['en', 'zh', 'ja'] as const) {
    const localized = localizeMenus(
      guide.menuTable,
      guide.chunkValues(locale, 'menus'),
      new Map(Object.entries(guide.buildNodeIndex(locale))),
      {},
      guide.chunkValues(locale, 'core'),
      locale,
    )
    const menu = localized.menus.find((item) => item.parentId === 'nagisa_1630' && item.role === 'live-choice')
    assert.ok(menu)
    for (const [, nodeId, en, zh, ja] of partners) {
      const expected = locale === 'en' ? en : locale === 'zh' ? zh : ja
      assert.equal(variantChoiceLabels([menu], [nodeId]).get('nagisa_1640'), expected)
    }
    const tomoyo = locale === 'en' ? partners[0][2] : locale === 'zh' ? partners[0][3] : partners[0][4]
    assert.equal(variantChoiceLabels([menu], [], { nagisa_0520: 'nagisa_0520' }).get('nagisa_1640'), tomoyo)
  }
})

test('generateGraph derives clearTargets automatically for multi-ending clear bindings', () => {
  const changed = loadGuide()
  const single = changed.saves.clears.find((c) => c.kind === 'clear' && c.flag === 1)
  assert.ok(single && single.kind === 'clear')
  const syntheticEndings = [...single.endings, 'nagisa_1690']
  single.endings = syntheticEndings

  const { graph } = generateGraph(changed)
  assert.equal(graph.clears[1], 'nagisa_2010')
  assert.deepEqual(graph.clearTargets?.[1], ['nagisa_2010', 'nagisa_1690'])
  assert.notEqual(graph.clearTargets?.[1], syntheticEndings)
  assert.equal(graph.clears[2], 'fuuko_1700')
  assert.deepEqual(graph.clearTargets?.[2], ['fuuko_1700', 'fuuko_1860', 'fuuko_1870'])
  assert.equal(graph.clearTargets?.[6], undefined)
})

test('schoolClearLabel selects display titles for title flags, route labels for route flags, and falls back when unloaded', () => {
  assert.equal(data.clears[4], 'fujibayashi_0660')
  assert.ok(data.campaignPolicy.schoolOrder.includes(4))

  const titleFlags = new Set([1, 4, 15, 30, 31])
  const routeFlags = new Set([2, 3, 5, 6, 9, 12, 13])
  assert.deepEqual(
    [...titleFlags, ...routeFlags].sort((a, b) => a - b),
    [...data.campaignPolicy.schoolOrder].sort((a, b) => a - b),
    'schoolOrder coverage',
  )

  const routeLabel = (section: string) => `route:${section}`
  const displayTitle = (id: string) => `title:${id}`

  for (const flag of data.campaignPolicy.schoolOrder) {
    const id = data.clears[flag]
    const expected = titleFlags.has(flag) ? `title:${id}` : `route:${planner.sectionOf(id)}`
    assert.equal(
      schoolClearLabel(id, data.clears, planner.sectionOf, routeLabel, displayTitle),
      expected,
      `flag ${flag}`,
    )
    assert.equal(
      schoolClearLabel(id, undefined, undefined, routeLabel, displayTitle),
      `title:${id}`,
      `flag ${flag} unloaded fallback`,
    )
    assert.equal(
      schoolClearLabel(id, data.clears, undefined, routeLabel, displayTitle),
      `title:${id}`,
      `flag ${flag} missing sectionOf fallback`,
    )
    assert.equal(
      schoolClearLabel(id, undefined, planner.sectionOf, routeLabel, displayTitle),
      `title:${id}`,
      `flag ${flag} missing clears fallback`,
    )
  }
})
