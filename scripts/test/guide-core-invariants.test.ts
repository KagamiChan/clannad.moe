import assert from 'node:assert/strict'
import { test } from 'vitest'
import { resolveNodeLabel } from '@clannad/core/choice-ref'
import { deriveConditionBasis, resolveConditionBasis } from '@clannad/core/condition-formula'
import { boundMenus, type MenuTable } from '@clannad/core/menu-table'
import { createPathPlanner } from '@clannad/core/path-planner'
import { countSchoolClears, visitedCount } from '@clannad/core/progress'
import { parseSelectTemplate, selectSegmentText } from '../../packages/web/src/comment-template.ts'
import { activeSavePoints } from '../../packages/web/src/save-points.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { checkRouteRequiredFields, type RouteFields } from '../planner/validate-fields.ts'
import { buildNodeIndex, collect, guide, sections } from './guide-fixture.ts'
import { data } from './planner-snapshot.ts'

test('shared physical menu outcomes do not replace occurrence-specific navigation', () => {
  const shared: MenuTable = {
    menus: {
      '1004:275': {
        scene: '1004',
        menuLine: 275,
        choices: [
          { serial: '00000010', index: 0, outcome: { kind: 'advance', textId: 'advance' } },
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
  assert.deepEqual(
    first.choices.map((choice) => choice.nodeId),
    ['a', 'b'],
  )
  assert.deepEqual(
    second.choices.map((choice) => choice.nodeId),
    ['c', 'd'],
  )
  assert.deepEqual(first.choices[0].outcome, { kind: 'advance', textId: 'advance' })
  assert.deepEqual(second.choices[0].outcome, first.choices[0].outcome)
  shared.menus['1004:275'].promptId = 'physical'
  shared.bindings[1].promptId = 'other'
  assert.deepEqual(
    boundMenus(shared).map((menu) => menu.promptId),
    ['physical', 'other'],
  )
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
  const progress = [
    'p1_box_0_0',
    '光玉 1',
    'Master',
    'unknown_0010',
    'apr14_10',
    'apr14_0010',
    'apr14_0010',
    'after_story_0010',
    'apr14_0015',
  ]
  const index = new Map([
    ['apr14_0010', true],
    ['after_story_0010', true],
  ])
  assert.equal(visitedCount(progress, index), 2)
  assert.equal(visitedCount(progress, new Map()), 3)
})

function validRoutes(): RouteFields[] {
  return [
    {
      id: 'public',
      labelId: 'route.public.label',
      sections: [{ sectionId: 'public/apr-14' }],
    },
  ]
}

test('required route fields accept complete synthetic data and reject section titleId', () => {
  assert.deepEqual(
    collect((check) => checkRouteRequiredFields(validRoutes(), check)),
    [],
  )
  const routes = validRoutes()
  ;(routes[0]!.sections as Array<Record<string, unknown>>)[0]!.titleId = 'section.public/apr-14.title'
  assert.notDeepEqual(
    collect((check) => checkRouteRequiredFields(routes, check)),
    [],
  )
})

test('comment templates resolve node and route references', () => {
  const index = new Map([
    ['apr24_0800', { text: '抱住她' }],
    ['apr26_0030', { text: '紧紧抱住她' }],
  ])
  const refs = [
    { kind: 'node' as const, sectionId: 'public/apr-24', nodeId: 'apr24_0800' },
    { kind: 'route' as const, routeId: 'nagisa', effect: 'enter' as const },
  ]
  const segments = parseSelectTemplate('Choose {0}; or {1}.', refs, (ref) =>
    ref.kind === 'node' ? resolveNodeLabel(index, ref)! : '渚线进入',
  )
  assert.deepEqual(segments, [
    { kind: 'text', text: 'Choose ' },
    { kind: 'ref', text: '抱住她', ref: { kind: 'node', sectionId: 'public/apr-24', nodeId: 'apr24_0800' } },
    { kind: 'text', text: '; or ' },
    { kind: 'ref', text: '渚线进入', ref: { kind: 'route', routeId: 'nagisa' } },
    { kind: 'text', text: '.' },
  ])
  assert.equal(selectSegmentText(segments), 'Choose 抱住她; or 渚线进入.')
})

test('node indexes follow the manifest and retain displayed owners across localized references', () => {
  const ids = guide.manifest.routes.flatMap((route) =>
    route.sections.flatMap(({ sectionId }) => guide.sections.get(sectionId)!.nodes.map((n) => n.id)),
  )

  const markedGuide = loadGuide((file) => {
    const raw = readGuideJson(file)
    const match = /^locales\/(en|zh|ja)\/(.+)\.json$/.exec(file)
    if (!match) return raw
    const [, lang, chunk] = match
    const values = (raw as { values: Record<string, string> }).values
    if (chunk === 'core') {
      values['route.sunohara.name'] = `${lang}:sunohara-route`
    } else if (chunk === 'sections/public/apr-14') {
      values['node.apr14_0010.text'] = `${lang}:direct-text`
    } else if (chunk === 'sections/public/apr-15') {
      values['node.apr15_0030.text'] = `${lang}:choice-target-text`
    } else if (chunk === 'sections/misae') {
      values['node.misae_0150.text'] = `${lang}:plain-ending-text`
      values['node.misae_0150.safeTag'] = `${lang}:plain-ending-tag`
      values['node.misae_0150.guideNote'] = `${lang}:plain-ending-note`
    } else if (chunk === 'sections/public/apr-23') {
      values['node.apr23_0530.text'] = `${lang}:ref-parent`
      values['node.apr23_0540.text'] = `${lang}:ref-choice`
      values['node.apr23_0560.text'] = `${lang}:node-ref-ending-text`
      values['node.apr23_0560.safeTag'] = `${lang}:node-ref-ending-tag`
      values['node.apr23_0560.guideNote'] = `At {0} pick {1} (${lang}).`
    } else if (chunk === 'sections/sunohara') {
      values['node.sunohara_0570.text'] = `${lang}:route-ref-ending-text`
      values['node.sunohara_0570.safeTag'] = `${lang}:route-ref-ending-tag`
      values['node.sunohara_0570.guideNote'] = `Clear {0} again (${lang}).`
    }
    return raw
  })

  for (const lang of searchLocales) {
    const marked = markedGuide.buildNodeIndex(lang)
    assert.deepEqual(Object.keys(marked), ids)
    assert.deepEqual(marked.apr14_0010, {
      sectionId: 'public/apr-14',
      text: `${lang}:direct-text`,
    })
    assert.deepEqual(marked.apr16_0030, {
      sectionId: 'public/apr-16',
      text: `${lang}:choice-target-text`,
    })
    assert.deepEqual(marked.misae_0150, {
      sectionId: 'misae',
      text: `${lang}:plain-ending-text`,
      endingMeta: {
        safeTag: `${lang}:plain-ending-tag`,
        guideNote: `${lang}:plain-ending-note`,
      },
    })
    assert.deepEqual(marked.apr23_0560, {
      sectionId: 'public/apr-23',
      text: `${lang}:node-ref-ending-text`,
      endingMeta: {
        safeTag: `${lang}:node-ref-ending-tag`,
        guideNote: `At ${lang}:ref-parent pick ${lang}:ref-choice (${lang}).`,
        guideNoteSegments: [
          { kind: 'text', text: 'At ' },
          {
            kind: 'ref',
            text: `${lang}:ref-parent`,
            ref: { kind: 'node', sectionId: 'public/apr-23', nodeId: 'apr23_0530' },
          },
          { kind: 'text', text: ' pick ' },
          {
            kind: 'ref',
            text: `${lang}:ref-choice`,
            ref: { kind: 'node', sectionId: 'public/apr-23', nodeId: 'apr23_0540' },
          },
          { kind: 'text', text: ` (${lang}).` },
        ],
      },
    })
    assert.deepEqual(marked.sunohara_0570, {
      sectionId: 'sunohara',
      text: `${lang}:route-ref-ending-text`,
      endingMeta: {
        safeTag: `${lang}:route-ref-ending-tag`,
        guideNote: `Clear ${lang}:sunohara-route again (${lang}).`,
        guideNoteSegments: [
          { kind: 'text', text: 'Clear ' },
          { kind: 'ref', text: `${lang}:sunohara-route`, ref: { kind: 'route', routeId: 'sunohara' } },
          { kind: 'text', text: ` again (${lang}).` },
        ],
      },
    })

    const index = buildNodeIndex(lang)
    const core = guide.chunkValues(lang, 'core')
    const apr14 = guide.chunkValues(lang, 'sections/public/apr-14')
    const apr15 = guide.chunkValues(lang, 'sections/public/apr-15')
    const misae = guide.chunkValues(lang, 'sections/misae')
    const apr23 = guide.chunkValues(lang, 'sections/public/apr-23')
    const sunohara = guide.chunkValues(lang, 'sections/sunohara')

    assert.deepEqual(Object.keys(index), ids)
    assert.deepEqual(index.apr14_0010, {
      sectionId: 'public/apr-14',
      text: apr14['node.apr14_0010.text'],
    })
    assert.deepEqual(index.apr16_0030, {
      sectionId: 'public/apr-16',
      text: apr15['node.apr15_0030.text'],
    })
    assert.deepEqual(index.misae_0150, {
      sectionId: 'misae',
      text: misae['node.misae_0150.text'],
      endingMeta: {
        safeTag: misae['node.misae_0150.safeTag'],
        guideNote: misae['node.misae_0150.guideNote'],
      },
    })

    const nodeRefEnding = index.apr23_0560
    assert.equal(nodeRefEnding.sectionId, 'public/apr-23')
    assert.equal(nodeRefEnding.text, apr23['node.apr23_0560.text'])
    assert.equal(nodeRefEnding.endingMeta?.safeTag, apr23['node.apr23_0560.safeTag'])
    const nodeRefSegments = nodeRefEnding.endingMeta?.guideNoteSegments
    assert.ok(nodeRefSegments?.length)
    assert.equal(nodeRefEnding.endingMeta?.guideNote, selectSegmentText(nodeRefSegments))
    assert.doesNotMatch(nodeRefEnding.endingMeta?.guideNote ?? '', /\{\d+\}/)
    assert.deepEqual(
      nodeRefSegments
        .filter((segment) => segment.kind === 'ref')
        .sort((a, b) =>
          a.ref.kind === 'node' && b.ref.kind === 'node' ? a.ref.nodeId.localeCompare(b.ref.nodeId) : 0,
        ),
      [
        {
          kind: 'ref',
          text: apr23['node.apr23_0530.text'],
          ref: { kind: 'node', sectionId: 'public/apr-23', nodeId: 'apr23_0530' },
        },
        {
          kind: 'ref',
          text: apr23['node.apr23_0540.text'],
          ref: { kind: 'node', sectionId: 'public/apr-23', nodeId: 'apr23_0540' },
        },
      ],
    )

    const routeRefEnding = index.sunohara_0570
    assert.equal(routeRefEnding.sectionId, 'sunohara')
    assert.equal(routeRefEnding.text, sunohara['node.sunohara_0570.text'])
    assert.equal(routeRefEnding.endingMeta?.safeTag, sunohara['node.sunohara_0570.safeTag'])
    const routeRefSegments = routeRefEnding.endingMeta?.guideNoteSegments
    assert.ok(routeRefSegments?.length)
    assert.equal(routeRefEnding.endingMeta?.guideNote, selectSegmentText(routeRefSegments))
    assert.doesNotMatch(routeRefEnding.endingMeta?.guideNote ?? '', /\{\d+\}/)
    assert.deepEqual(
      routeRefSegments.filter((segment) => segment.kind === 'ref'),
      [{ kind: 'ref', text: core['route.sunohara.name'], ref: { kind: 'route', routeId: 'sunohara' } }],
    )
  }
})

test('deriveConditionBasis classifies all formula kinds and corpus has zero duplicate conditionBasis declarations', () => {
  const counterFlags = new Set(guide.saves.clears.filter((c) => c.kind === 'counter').map((c) => c.flag))
  const ref = { sectionId: 'public/apr-15', nodeId: 'apr15_0030' }
  assert.equal(deriveConditionBasis({ kind: 'orbs', minimum: 11 }, counterFlags), 'counter')
  assert.equal(
    deriveConditionBasis({ kind: 'atLeast', minimum: 2, items: [{ kind: 'picked', ref }] }, counterFlags),
    'counter',
  )
  assert.equal(deriveConditionBasis({ kind: 'flag', flag: 20 }, counterFlags), 'counter')
  assert.equal(deriveConditionBasis({ kind: 'flag', flag: 8 }, counterFlags), 'sourceGuard')
  assert.equal(
    deriveConditionBasis({ kind: 'all', routes: ['nagisa'], items: [{ kind: 'picked', ref }] }, counterFlags),
    'routeState',
  )
  assert.equal(
    deriveConditionBasis({ kind: 'any', routes: ['nagisa'], items: [{ kind: 'picked', ref }] }, counterFlags),
    'routeState',
  )
  assert.equal(deriveConditionBasis({ kind: 'all', items: [{ kind: 'picked', ref }] }, counterFlags), 'aggregate')
  assert.equal(deriveConditionBasis({ kind: 'any', items: [{ kind: 'picked', ref }] }, counterFlags), 'aggregate')
  assert.equal(
    deriveConditionBasis({ kind: 'not', expr: { kind: 'any', items: [{ kind: 'picked', ref }] } }, counterFlags),
    'aggregate',
  )
  assert.equal(deriveConditionBasis({ kind: 'not', expr: { kind: 'picked', ref } }, counterFlags), 'sourceGuard')
  assert.equal(deriveConditionBasis({ kind: 'picked', ref }, counterFlags), 'sourceGuard')
  assert.equal(deriveConditionBasis({ kind: 'observed', ref }, counterFlags), 'sourceGuard')

  const nodesById = new Map(sections.flatMap((s) => s.nodes.map((n) => [n.id, n])))
  let formulaWithBasis = 0
  let formulaLessRouteState = 0
  for (const node of nodesById.values()) {
    if (node.kind !== 'condition') continue
    if (node.conditionFormula && node.conditionBasis) formulaWithBasis++
    if (!node.conditionFormula && !node.conditionRef && node.conditionBasis === 'routeState') formulaLessRouteState++
  }
  assert.equal(formulaWithBasis, 0)
  assert.equal(formulaLessRouteState, 13)

  const basisOf = (id: string) => resolveConditionBasis(nodesById.get(id)!, counterFlags)
  for (const id of ['apr23_1061', 'apr24_0731', 'apr25_0011', 'apr26_0011']) assert.equal(basisOf(id), 'sourceGuard')
  for (const id of ['apr23_0011', 'apr24_0850']) assert.equal(basisOf(id), 'aggregate')
  for (const id of ['kotomi_0650', 'after_story_0460', 'after_story_1620', 'apr14_0050'])
    assert.equal(basisOf(id), 'counter')
  for (const id of ['nagisa_0980', 'nagisa_1100', 'nagisa_1420']) assert.equal(basisOf(id), 'aggregate')
})

test('save markers require planner visit evidence and the physical options of one Steam menu', () => {
  const engine = createPathPlanner(data)
  const plan = engine.plan('fujibayashi_0680', [])
  const { savePoints } = data
  const render = (label: (id: string) => string) =>
    activeSavePoints(data, () => false, label, JSON.stringify, String, plan)
  const points = render((id) => id)
  const identity = (entries: typeof points) =>
    [...entries].map(([menu, point]) => [menu, point.arms.map((a) => [a.choice, a.destinations.map((d) => d.id)])])
  for (const locale of ['zh', 'en', 'ja'] as const) {
    const index = guide.buildNodeIndex(locale)
    assert.deepEqual(identity(render((id) => index[id].text)), identity(points))
  }
  assert.deepEqual(identity(render(() => 'same')), identity(points))
  assert.ok(points.has('fujibayashi_0200'))
  assert.ok(!points.has('apr18_0290'))
  for (const point of savePoints)
    for (const arm of point.arms)
      for (const id of arm.targets) {
        for (const alternative of data.forks?.[arm.choice]?.[id] ?? []) {
          assert.ok(
            guide.menuTable.bindings.some(
              (b) =>
                b.parentId === point.menu &&
                b.role === 'live-choice' &&
                b.choiceNodes.includes(arm.choice) &&
                b.choiceNodes.includes(alternative.choice),
            ),
            point.menu,
          )
        }
      }
  for (const step of plan.choices) delete step.fork
  assert.equal(render((id) => id).size, 0)
})
