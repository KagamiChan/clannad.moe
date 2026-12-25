import { deriveConditionBasis, resolveConditionBasis } from '@clannad/core/condition-formula'
import { createPathPlanner } from '@clannad/core/path-planner'
import { activeSavePoints } from '../../packages/web/src/save-points.ts'
import { join } from 'node:path'
import { tmpdir } from 'node:os'
import { validateUi } from '../web/validate-ui.ts'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { steamCatalogSchema } from '../planner/validate-fields.ts'
import {
  STEAM_ACHIEVEMENTS,
  achievementKey,
  achievementTargetKey,
  isAchievementUnlocked,
  orbKeys,
  presentAchievement,
  unlockedAchievementCount,
} from '../../packages/web/src/steam-achievements.ts'
import { generateGraph } from '../planner/generate-planner.ts'
import { checkSkipCauses } from '../web/validate-skip-causes.ts'
import { countSchoolClears, visitedCount } from '@clannad/core/progress'
import { boundMenus, type MenuTable } from '@clannad/core/menu-table'
import type { NeutralNode, NeutralSection } from '@clannad/core/types'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { test, onTestFinished } from 'vitest'
import { resolveNodeLabel } from '@clannad/core/choice-ref'
import { parseSelectTemplate, selectSegmentText } from '../../packages/web/src/comment-template.ts'
import { localizeSection } from '../../packages/web/src/localize-guide.ts'
import { routeTextResolver } from '@clannad/core/node-labels'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { schemas, checkRouteRequiredFields, type RouteFields } from '../planner/validate-fields.ts'
import { guide, collect, menuTable, buildNodeIndex, sections, rejectGuide } from './guide-fixture.ts'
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

test('required route fields accept complete synthetic data', () => {
  assert.deepEqual(
    collect((check) => checkRouteRequiredFields(validRoutes(), check)),
    [],
  )
})

for (const [field, key] of [
  ['contents', 'labelId'],
  ['contents', 'jumps'],
  ['legendText', 'textId'],
  ['legendComments', 'comment'],
  ['legendComments', 'textId'],
] as const) {
  test(`checked manual rejects missing ${field}.${key}`, () => {
    const manual = structuredClone(guide.manual)
    Reflect.deleteProperty(manual[field][0], key)
    rejectGuide('manual.json', manual, new RegExp(key))
  })
}

test('checked loader rejects incomplete manual, skip causes and alias records', () => {
  rejectGuide('manual.json', { ...guide.manual, contents: undefined }, /contents/)
  rejectGuide('manual.json', { ...guide.manual, credits: {} }, /textId/)
  rejectGuide('skip-causes.json', { ...guide.skipCauses, causes: [] }, /causes/)
  rejectGuide('search-aliases.json', { routes: {}, cards: [], extra: true }, /extra/)
})

const routeCases: Array<[string, (routes: RouteFields[]) => void]> = [
  [
    'section titleId still present',
    (routes) => {
      ;(routes[0]!.sections as Array<Record<string, unknown>>)[0]!.titleId = 'section.public/apr-14.title'
    },
  ],
]

for (const [name, mutate] of routeCases)
  test(`required route fields reject ${name}`, () => {
    const routes = validRoutes()
    mutate(routes)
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
    {
      kind: 'ref',
      text: '抱住她',
      ref: { kind: 'node', sectionId: 'public/apr-24', nodeId: 'apr24_0800' },
    },
    { kind: 'text', text: '; or ' },
    {
      kind: 'ref',
      text: '渚线进入',
      ref: { kind: 'route', routeId: 'nagisa' },
    },
    { kind: 'text', text: '.' },
  ])
  assert.equal(selectSegmentText(segments), 'Choose 抱住她; or 渚线进入.')
})

test('planner preferences require distinct live choices, targets and all School Life clears', () => {
  const { preferred, explore, schoolOrder } = guide.preferences
  function reject(change: Partial<typeof guide.preferences>, reason: RegExp) {
    rejectGuide('planner-preferences.json', { ...guide.preferences, ...change }, reason)
  }
  rejectGuide('planner-preferences.json', { ...guide.preferences, extra: true }, /extra/)
  for (const id of ['missing', 'apr14_0020', 'after_story_1860'])
    reject({ preferred: [id] }, /Invalid preferred choice/)
  reject({ preferred: [...preferred, preferred[0]] }, /Duplicate preferred/)
  reject({ preferred: ['apr14_0030', 'apr14_0040'] }, /Conflicting preferences/)
  reject({ preferred: ['apr26_0240', 'gunfight_0320'] }, /Conflicting preferences/)
  reject({ preferred: ['apr25_0220', 'kappei_0130'] }, /Conflicting preferences/)
  reject({ preferred: ['apr26_0240', 'gunfight_0310'] }, /Conflicting preferences/)
  for (const id of ['missing', 'apr14_0040', 'apr20_0780']) reject({ explore: [id] }, /Invalid explore target/)
  reject({ explore: [...explore, explore[0]] }, /Duplicate explore/)
  for (const flag of [999, 7, 20, 32, 43]) reject({ schoolOrder: [...schoolOrder, flag] }, /Invalid school flag/)
  reject({ schoolOrder: [...schoolOrder, schoolOrder[0]] }, /Duplicate schoolOrder/)
  reject({ schoolOrder: schoolOrder.slice(1) }, /Missing school flags/)
})

test('spending an orb requires a bound clear flag', () => {
  const saves = structuredClone(guide.saves)
  const spend = saves.clears.find((c) => c.kind === 'spend')!
  spend.requires = spend.flag
  rejectGuide('save-bindings.json', saves, /Invalid spend prerequisite/)
})

test('event requirements and the writable RealLive ending require save bindings', () => {
  const { events, targets } = guide.saves
  const section = structuredClone(guide.sections.get('fuuko')!)
  Object.assign(section.edges[0], { progressRequirement: { kind: 'event', key: 'unbound' } })
  rejectGuide('sections/fuuko.json', section, /progressRequirement/)
  rejectGuide('save-bindings.json', { ...guide.saves, events: events.slice(1) }, /Unbound event requirement/)
  rejectGuide(
    'save-bindings.json',
    { ...guide.saves, targets: targets.filter((t) => t.id !== guide.saveEnding) },
    /Expected one writable RealLive ending with metadata/,
  )
})

test('a binding prompt cannot replace the required visible physical menu prompt', () => {
  const table = structuredClone(menuTable)
  const binding = table.bindings.find((b) => b.promptId)!
  delete table.menus[binding.scriptMenuId].promptId
  rejectGuide('menus.json', table, /missing promptId on visible menu/)
})

test('physical and scoped prompts require their own script coordinates', () => {
  for (const override of [false, true]) {
    const table = structuredClone(menuTable)
    const binding = table.bindings.find((b) => b.promptId)!
    const target = override ? binding : table.menus[binding.scriptMenuId]
    delete target.promptSource
    rejectGuide('menus.json', table, /expected paired promptId and promptSource/)
  }
})

test('node indexes follow the manifest and retain displayed owners across localized references', () => {
  const ids = guide.manifest.routes.flatMap((route) =>
    route.sections.flatMap(({ sectionId }) => guide.sections.get(sectionId)!.nodes.map((n) => n.id)),
  )
  for (const lang of searchLocales) {
    const index = buildNodeIndex(lang)
    assert.deepEqual(Object.keys(index), ids)
    for (const section of sections) {
      for (const node of section.nodes) {
        const source = node.choiceRef ?? { sectionId: section.sectionId, nodeId: node.id }
        const text = guide.chunkValues(lang, 'sections/' + source.sectionId)['node.' + source.nodeId + '.text']
        const values = guide.chunkValues(lang, 'sections/' + section.sectionId)
        const prefix = 'node.' + node.id + '.'
        const safeTag = values[prefix + 'safeTag']
        const guideNote = values[prefix + 'guideNote']
        const refs = node.endingMeta?.guideNoteRefs
        const routeText = routeTextResolver(guide.chunkValues(lang, 'core'))
        const segments = refs?.length
          ? parseSelectTemplate(guideNote, refs, (ref) =>
              ref.kind === 'route' ? routeText(ref.routeId) : index[ref.nodeId].text,
            )
          : undefined
        assert.deepEqual(index[node.id], {
          sectionId: section.sectionId,
          text,
          ...(safeTag && {
            endingMeta: {
              safeTag,
              guideNote: segments ? selectSegmentText(segments) : guideNote,
              ...(segments && { guideNoteSegments: segments }),
            },
          }),
        })
      }
    }
  }
})

test('checked loader rejects a dangling choiceRef', () => {
  const section = structuredClone(sections.find((s) => s.nodes.some((n) => n.choiceRef))!)
  section.nodes.find((n) => n.choiceRef)!.choiceRef!.nodeId = 'missing'
  rejectGuide('sections/' + section.sectionId + '.json', section, /dangling choiceRef/)
})

test('checked loader rejects missing and blank localized textId values', () => {
  const file = 'locales/en/sections/' + sections[0].sectionId + '.json'
  const chunk = readGuideJson(file) as { values: Record<string, string> }
  const key = sections[0].nodes[0].textId
  delete chunk.values[key]
  rejectGuide(file, chunk, /missing or blank en textId/)
  chunk.values[key] = '   '
  rejectGuide(file, chunk, /missing or blank en textId/)
})

test('checked loader rejects a cross-locale node ID mismatch', () => {
  const file = 'locales/ja/sections/' + sections[0].sectionId + '.json'
  const chunk = readGuideJson(file) as { values: Record<string, string> }
  chunk.values['node.unknown.text'] = 'extra'
  rejectGuide(file, chunk, /locale key mismatch/)
})

test('checked loader rejects a duplicate node ID across sections', () => {
  const section = structuredClone(sections[1])
  section.nodes[0].id = sections[0].nodes[0].id
  rejectGuide('sections/' + section.sectionId + '.json', section, /duplicate node ID/)
})

test('checked loader rejects an invalid menu role', () => {
  const table = structuredClone(menuTable)
  Object.assign(table.bindings[0], { role: 'unknown' })
  rejectGuide('menus.json', table, /"role"/)
})

test('a menu variant cannot borrow the Steam wording of a different option', () => {
  const table = structuredClone(menuTable)
  const owner = table.bindings.find((binding) => binding.variantNoteId)
  assert.ok(owner)
  const choiceBinding = table.bindings.find(({ scriptMenuId, choiceNodes }) =>
    table.menus[scriptMenuId].choices.some((c) => c.textId && choiceNodes[c.index]),
  )
  assert.ok(choiceBinding)
  const choice = table.menus[choiceBinding.scriptMenuId].choices.find(
    (c) => c.textId && choiceBinding.choiceNodes[c.index],
  )!
  const boundNodeId = choiceBinding.choiceNodes[choice.index]!
  const section = [...guide.sections.values()].find((s) => s.nodes.some((n) => n.id === boundNodeId))!
  const otherOption = section.nodes.find((node) => node.kind === 'option' && node.id !== boundNodeId)!
  owner.variantNoteRefs = [
    { kind: 'node', sectionId: section.sectionId, nodeId: otherOption.id, textId: choice.textId },
  ]
  rejectGuide('menus.json', table, /unbound variant wording/)
})

test('checked loader rejects a gapped choice.index', () => {
  const table = structuredClone(menuTable)
  Object.values(table.menus)[0].choices[1].index++
  rejectGuide('menus.json', table, /non-contiguous choice.index/)
})

test('checked loader rejects a choice binding arity mismatch', () => {
  const table = structuredClone(menuTable)
  table.bindings[0].choiceNodes.pop()
  rejectGuide('menus.json', table, /choice binding arity mismatch/)
})

test('deterministic outcomes partition reachable parent histories after regeneration', () => {
  function errors(mutate: (section: NeutralSection, child: NeutralNode) => void, day: string, id: string) {
    const input = loadGuide()
    const section = input.sections.get('public/apr-' + day)!
    mutate(
      section,
      section.nodes.find((n) => n.id === id)!,
    )
    const { graph, source } = generateGraph(input)
    const failures: string[] = []
    checkSkipCauses(input.skipCauses, source, graph, (ok, message) => {
      if (!ok) failures.push(message)
    })
    return failures.join('\n')
  }
  const narrow = errors(
    (_, child) => {
      delete child.choiceRef
      delete child.includesSkipped
      child.skippedOnly = true
    },
    '18',
    'apr18_0780',
  )
  assert.match(narrow, /uncovered parent history .*apr18_0770.*apr18_0780.*witness.*"apr18_0520":"apr18_0540"/)
  const deleted = errors(
    (section, child) => {
      section.edges = section.edges.filter((e) => e.to !== child.id)
    },
    '15',
    'apr15_0240',
  )
  assert.match(
    deleted,
    /uncovered parent history .*apr15_0230.*detachedOutcomes.*apr15_0240.*witness.*"apr15_0140":"apr15_0160"/,
  )
  const overlap = errors(
    (_, child) => {
      child.choiceRef = { sectionId: 'public/apr-15', nodeId: 'apr15_0150' }
    },
    '15',
    'apr15_0240',
  )
  assert.match(overlap, /conflicting outcomes .*apr15_0230.*apr15_0240.*apr15_0250.*witness.*"apr15_0140":"apr15_0150"/)
  const plain = errors(
    (_, child) => {
      delete child.choiceRef
      delete child.includesSkipped
    },
    '18',
    'apr18_0780',
  )
  assert.match(plain, /absent-only badge accepts an answer .*apr18_0770.*apr18_0780.*witness.*apr18_0540/)
})

test('every skipped condition branch has verified incoming paths', () => {
  const { graph: planner } = generateGraph(guide)
  assert.deepEqual(new Set(planner.sections), new Set(sections.map((section) => section.sectionId)))
  assert.equal(planner.sections.length, 24)
  const data = structuredClone(guide.skipCauses)
  const verify = (rendered?: ReturnType<typeof checkSkipCauses>['paths'], graph = planner) =>
    checkSkipCauses(data, sections, graph, (ok, message) => assert.ok(ok, message), rendered)
  const { paths, ...counts } = verify()
  assert.equal(counts.branches, Object.keys(paths).length)
  assert.equal(counts.sources, Object.keys(data.causes).length)
  const conditions = sections.flatMap((s) => s.nodes).filter((n) => n.kind === 'condition')
  assert.equal(counts.coverage.formulas, conditions.filter((n) => n.conditionFormula).length)
  assert.equal(
    counts.coverage.directMenus,
    conditions.filter((n) => n.conditionRef && planner.questions[n.conditionRef.nodeId]).length,
  )
  assert.deepEqual(paths.kappei_0110.items.map((row) => row.nodeId).sort(), [
    'apr23_0950',
    'apr23_0990',
    'apr24_0610',
    'apr24_0650',
  ])
  const nested = paths.apr24_0650
  const [first, ...rest] = nested.items
  const project = (items: typeof rest) => verify({ ...paths, apr24_0650: { ...nested, items } })
  assert.throws(
    () => project([{ ...first, parentId: rest[0].parentId }, ...rest]),
    /apr24_0650: incompatible skip path/,
  )
  assert.throws(() => project([first, first, ...rest]), /apr24_0650: duplicate skip path/)
  assert.throws(() => project(rest), /apr24_0650: missing skip path /)
  const node = (id: string) => sections.flatMap((s) => s.nodes).find((n) => n.id === id)!
  assert.equal(paths.gunfight_0460.source, 'apr24_0380')
  assert.equal(node('gunfight_0440').choiceRef?.nodeId, 'apr24_0400')
  const trigger = node('gunfight_0370')
  const absentOnly = node('gunfight_0380')
  assert.ok(trigger.choiceRef && !trigger.includesSkipped && !trigger.routeBadges.length)
  trigger.routeBadges.push(...absentOnly.routeBadges)
  assert.throws(verify, /skip belongs to the absent-only sibling/)
  trigger.routeBadges.pop()
  // Keep the null-only edge while claiming the badge also covers an answer.
  assert.ok(absentOnly.skippedOnly && !absentOnly.choiceRef && !absentOnly.includesSkipped)
  absentOnly.includesSkipped = true
  assert.throws(
    () => verify(undefined, generateGraph(guide).graph),
    /gunfight_0380: mixed badge lacks an answer for gunfight_0080/,
  )
  delete absentOnly.includesSkipped
  for (const lang of searchLocales) {
    const index = buildNodeIndex(lang)
    for (const { expr } of Object.values(data.causes))
      for (const { ref, parentId } of expr.items) {
        for (const id of [parentId, ref.nodeId]) {
          assert.equal(index[id].sectionId, ref.sectionId)
          assert.ok(index[id].text.trim(), lang + ' skip link ' + id)
        }
      }
  }
  const impossible = node('tomoyo_0750')
  impossible.routeBadges.push({ side: 'right', effect: 'untrigger', key: 'not-triggered' })
  assert.throws(verify, /tomoyo_0750: unreachable skipped menu/)
  // The regenerated choice gate accepts null, but no skipped history reaches this condition.
  impossible.includesSkipped = true
  assert.throws(() => verify(undefined, generateGraph(guide).graph), /tomoyo_0750: unreachable skipped menu/)
  delete impossible.includesSkipped
  impossible.routeBadges.pop()
  const incompatible = data.causes.apr22_0730.bypasses!.find((b) => b.nodeId === 'apr22_0710')!
  const branch = paths.apr23_0990
  assert.throws(
    () => verify({ ...paths, apr23_0990: { ...branch, items: [...branch.items, incompatible] } }),
    /apr23_0990: incompatible skip path apr22_0710/,
  )
  assert.throws(() => verify({ ...paths, apr23_0990: { ...branch, items: [] } }), /missing skip paths/)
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

test('Steam catalog rejects broken order, duplicate names, invalid fields and missing translations', () => {
  assert.ok(steamCatalogSchema.safeParse(STEAM_ACHIEVEMENTS).success)
  for (const patch of [
    { flag: 102 },
    { id: 'ACH_FUKO' },
    { targetId: 'wrong' },
    { ja: { title: '', description: 'x' } },
  ]) {
    assert.equal(
      steamCatalogSchema.safeParse([{ ...STEAM_ACHIEVEMENTS[0], ...patch }, ...STEAM_ACHIEVEMENTS.slice(1)]).success,
      false,
    )
  }
})

test('Steam progress and localized titles agree with the graph without loading it on the home page', () => {
  assert.deepEqual(orbKeys, new Set(data.targets.filter((t) => t.kind === 'orb').map((t) => 'clear:' + t.flag)))
  const all: string[] = []
  for (const a of STEAM_ACHIEVEMENTS) {
    if (a.kind === 'all-achievements') continue
    if (a.kind === 'target') {
      const t = data.targets.find((item) => item.id === a.targetId)!
      const key = achievementTargetKey(a)
      if (key.startsWith('clear:')) {
        const source = data.clears[Number(key.slice(6))]
        assert.equal(source.split('_')[0], t.id.split('_')[0])
        assert.ok(isAchievementUnlocked(a, [key]))
      } else assert.equal(key, t.kind === 'achievement' ? achievementKey(a.id) : (t.eventKey ?? t.id))
      all.push(key)
    } else all.push(achievementKey(a.id))
  }
  assert.equal(unlockedAchievementCount(all), 22)
  const marks = STEAM_ACHIEVEMENTS.filter((a) => a.kind !== 'all-achievements').map((a) => achievementKey(a.id))
  for (const key of marks) assert.equal(unlockedAchievementCount(marks.filter((k) => k !== key)), 20)
  for (const lang of ['zh-CN', 'en', 'ja'] as const) {
    for (const a of STEAM_ACHIEVEMENTS) {
      const view = presentAchievement(a, lang, [])
      assert.equal(view.title, guide.catalogs[lang === 'zh-CN' ? 'zh' : lang].achievements[a.id].title)
      assert.equal(view.description, guide.catalogs[lang === 'zh-CN' ? 'zh' : lang].achievements[a.id].description)
    }
  }
})

test('visiting cards alone does not unlock gamebook or Jet Saito achievements', () => {
  const book = STEAM_ACHIEVEMENTS.find((a) => a.id === 'ACH_GAMEBOOK')!
  assert.equal(isAchievementUnlocked(book, ['apr20_0360', 'apr20_0690', 'apr20_0780']), false)
  assert.equal(isAchievementUnlocked(book, ['ach:ACH_GAMEBOOK']), true)
  const jet = STEAM_ACHIEVEMENTS.find((a) => a.id === 'ACH_JET_SAITOU')!
  assert.equal(isAchievementUnlocked(jet, ['apr22_0870']), false)
  assert.equal(isAchievementUnlocked(jet, ['ach:ACH_JET_SAITOU']), true)
})

test('Steam unlocks distinguish spent Light Orbs, held totals and shared Fuko clears', () => {
  const unlocked = (id: string, ...keys: string[]) =>
    isAchievementUnlocked(
      STEAM_ACHIEVEMENTS.find((a) => a.id === id)!,
      keys,
    )
  for (const key of ['clear:2', 'fuuko_1700', 'fuuko_1860', 'fuuko_1870']) assert.ok(unlocked('ACH_FUKO', key))
  assert.ok(unlocked('ACH_FIRST_LIGHT', 'clear:3', 'clear:32'))
  assert.ok(!unlocked('ACH_FIRST_LIGHT', 'clear:1'))
  assert.ok(!unlocked('ACH_ALL_LIGHTS', ...orbKeys))
  const slots = Array.from({ length: 13 }, (_, i) => 'orb:' + (i + 1))
  assert.ok(!unlocked('ACH_ALL_LIGHTS', ...slots.slice(1)))
  assert.ok(unlocked('ACH_ALL_LIGHTS', ...slots))
})

test('recursive UI validation rejects nested locale literals, including in i18n.ts', () => {
  const root = fs.mkdtempSync(join(tmpdir(), 'guide-ui-'))
  onTestFinished(() => fs.rmSync(root, { recursive: true }))
  fs.mkdirSync(join(root, 'src', 'nested', 'deep'), { recursive: true })
  const literal = "{ 'zh-CN': 'a', en: 'b', ja: 'c' }"
  fs.writeFileSync(join(root, 'src/i18n.ts'), 'const LANGUAGE_LABELS = ' + literal + '\nconst other = ' + literal)
  fs.writeFileSync(join(root, 'src/nested/deep/new.tsx'), 'export const LANGUAGE_LABELS = ' + literal)
  fs.writeFileSync(join(root, 'src/nested/deep/new.test.ts'), 'const ignored = ' + literal)
  fs.writeFileSync(join(root, 'vite-new-plugin.ts'), 'export const copy = ' + literal)
  assert.deepEqual(validateUi(root, {}).sort(), [
    'inline locale copy at src/i18n.ts:2',
    'inline locale copy at src/nested/deep/new.tsx:1',
    'inline locale copy at vite-new-plugin.ts:1',
  ])
})

test('UI validation rejects unused message keys while allowing static, property, and dynamic references', () => {
  const web = fs.mkdtempSync(join(tmpdir(), 'guide-ui-web-'))
  const core = fs.mkdtempSync(join(tmpdir(), 'guide-ui-core-'))
  onTestFinished(() => {
    fs.rmSync(web, { recursive: true })
    fs.rmSync(core, { recursive: true })
  })
  fs.mkdirSync(join(web, 'src'), { recursive: true })
  fs.mkdirSync(join(core, 'src'), { recursive: true })
  fs.writeFileSync(
    join(web, 'src/view.tsx'),
    [
      'const kinds = { a: m.ui_prop_ref }',
      'const text = m.ui_called({}, { locale: "en" })',
      '// m.ui_commented_out()',
      'type DynamicKey = "ui_dynamic_web"',
    ].join('\n'),
  )
  fs.writeFileSync(join(core, 'src/skip.ts'), 'export const badge = () => "ui_dynamic_core"')
  const messages = {
    $schema: 'https://inlang.com/schema/inlang-message-format',
    ui_prop_ref: 'Prop',
    ui_called: 'Called',
    ui_dynamic_web: 'Dynamic web',
    ui_dynamic_core: 'Dynamic core',
    ui_commented_out: 'Commented',
    ui_unused_key: 'Unused',
  }
  assert.deepEqual(validateUi([web, core], messages).sort(), [
    'unused UI message ui_commented_out',
    'unused UI message ui_unused_key',
  ])
})

test('catalog owners and translations must match the checked guide', () => {
  const catalog = structuredClone(guide.catalogs.en)
  delete catalog.achievements.ACH_PROLOGUE
  rejectGuide('locales/en/catalog.json', catalog, /catalog owners for achievements/)
  rejectGuide('locales/en/catalog.json', { ...guide.catalogs.en, endings: {} }, /Unrecognized key/)
  rejectGuide('locales/en/catalog.json', { ...guide.catalogs.en, masks: {} }, /Unrecognized key/)
})

test('ending metadata require complete bindings and valid localized labels', () => {
  const file = 'sections/after-story.json'
  const section = guide.sections.get('after-story')!
  const ending = section.nodes.find((n) => n.id === guide.saveEnding)!
  const reject = (change: object, reason: RegExp) =>
    rejectGuide(file, { ...section, nodes: section.nodes.map((n) => (n === ending ? { ...n, ...change } : n)) }, reason)
  reject({ endingMeta: { safeTagId: 'missing', guideNoteId: 'missing' } }, /safeTagId/)
  reject({ endingMeta: { safeTagId: ending.endingMeta!.safeTagId } }, /guideNoteId/)
  reject({ endingMeta: { ...ending.endingMeta, extra: 'extra' } }, /Unrecognized key/)
  reject({ endingMeta: { ...ending.endingMeta, guideNoteRefs: [] } }, /Too small|>=1/)
  reject(
    {
      endingMeta: {
        ...ending.endingMeta,
        guideNoteRefs: [{ kind: 'node', sectionId: 'after-story', nodeId: 'missing' }],
      },
    },
    /dangling ending guideNote reference/,
  )
  reject(
    {
      endingMeta: {
        ...ending.endingMeta,
        guideNoteRefs: [{ kind: 'route', routeId: 'missing', effect: 'enter' }],
      },
    },
    /unknown route in guideNote/,
  )
  reject(
    {
      endingMeta: {
        ...ending.endingMeta,
        guideNoteRefs: [{ kind: 'route', routeId: 'nagisa', effect: 'enter', color: 'red' }],
      },
    },
    /Unrecognized key/,
  )
  reject(
    {
      endingMeta: {
        ...ending.endingMeta,
        guideNoteRefs: [{ kind: 'node', sectionId: 'yukine', nodeId: 'yukine_0010' }],
      },
    },
    /invalid guideNote reference/,
  )
  reject({ endingMeta: undefined }, /Expected one writable RealLive ending with metadata/)
  for (const lang of searchLocales) {
    const path = 'locales/' + lang + '/' + file
    for (const field of ['safeTag', 'guideNote']) {
      const chunk = readGuideJson(path) as { values: Record<string, string> }
      chunk.values['node.missing.' + field] = 'Orphan'
      rejectGuide(path, chunk, /unowned node label/)
    }
    for (const key of [ending.endingMeta!.safeTagId, ending.endingMeta!.guideNoteId]) {
      for (const value of [undefined, '  ', '<red>']) {
        const chunk = readGuideJson(path) as { values: Record<string, string> }
        if (value === undefined) delete chunk.values[key]
        else chunk.values[key] = value
        rejectGuide(path, chunk, /invalid .*Id|locale key mismatch/)
      }
    }
    const outOfRange = readGuideJson(path) as { values: Record<string, string> }
    outOfRange.values[ending.endingMeta!.guideNoteId] = `Use {0} and {${ending.endingMeta!.guideNoteRefs!.length}}.`
    rejectGuide(path, outOfRange, /out-of-range guideNote placeholder/)
    const unused = readGuideJson(path) as { values: Record<string, string> }
    unused.values[ending.endingMeta!.guideNoteId] = 'Plain text without placeholder.'
    rejectGuide(path, unused, /unused guideNoteRefs\[0\]/)
  }
})

test('checked section resolution rejects conflicting rule and ending declarations', () => {
  function reject(id: string, patch: object, pattern: RegExp) {
    const section = guide.owners.get(id)!
    const file = 'sections/' + section + '.json'
    const raw = readGuideJson(file) as NeutralSection
    Object.assign(
      raw.nodes.find((n) => n.id === id)!,
      patch,
    )
    rejectGuide(file, raw, pattern)
  }
  reject('nagisa_0390', { conditionMatch: { kind: 'inverted' } }, /Redundant/)
  const guard = guide.nodeIndex.get('tomoyo_0900')!.node.persistentGuard!
  reject(
    'tomoyo_0900',
    { persistentGuard: { ...guard, absent: undefined }, conditionMatch: { kind: 'inverted' } },
    /Redundant/,
  )
  reject('nagisa_1671', { conditionMatch: { kind: 'inverted' } }, /Redundant/)
  const progressRequirement = { kind: 'orbs', minimum: 11 }
  reject('after_story_0460', { progressRequirement }, /Unexpected progressRequirement on condition/)
  reject(
    'after_story_0460',
    { conditionFormula: undefined, progressRequirement },
    /Unexpected progressRequirement on condition/,
  )
  reject('after_story_0460', { conditionFormula: { kind: 'orbs', minimum: 1, maximum: 2 } }, /orb bound/)
  reject(
    'kotomi_0650',
    { conditionFormula: { kind: 'atLeast', minimum: 2, items: [{ kind: 'flag', flag: 1 }] } },
    /Minimum/,
  )
  reject(
    'kotomi_0650',
    {
      comment: {
        summaryId: 'node.kotomi_0650.comment.summary',
        optionGroups: [],
        rules: [{ kind: 'checklist', textId: 'node.kotomi_0650.comment.rule.0' }],
      },
    },
    /Formula and manual rules conflict/,
  )
  for (const id of [
    'apr15_0080',
    'apr16_0290',
    'apr19_0420',
    'apr19_0450',
    'kotomi_0020',
    'kotomi_0250',
    'kotomi_0370',
    'kotomi_0620',
  ]) {
    const section = structuredClone(guide.sections.get(guide.owners.get(id)!)!)
    const node = section.nodes.find((n) => n.id === id)!
    node.comment!.optionGroups[0].eventNoteId = `node.${id}.comment.optionNote.0`
    rejectGuide('sections/' + section.sectionId + '.json', section, /manual eventNoteId conflicts with derived atLeast/)
  }
  reject(
    'misae_0020',
    {
      comment: {
        titleId: 'node.misae_0020.comment.title',
        summaryId: 'node.misae_0020.comment.summary',
        optionGroups: [],
        rules: [{ kind: 'case', textId: 'node.misae_0020.comment.rule.0' }],
      },
    },
    /shrinkingQuiz/,
  )
  reject(
    'misae_0020',
    {
      comment: {
        titleId: 'node.misae_0020.comment.title',
        summaryId: 'node.misae_0020.comment.summary',
        cautionId: 'node.misae_0020.comment.caution',
        optionGroups: [],
      },
    },
    /shrinkingQuiz/,
  )
  for (const id of ['misae_0020', 'misae_0040', 'misae_0050', 'misae_0060', 'misae_0080', 'misae_0090', 'misae_0100']) {
    reject(id, { asideNoteIds: [`node.${id}.aside.0`] }, /shrinkingQuiz/)
  }
  const misaeQuiz = guide.sections.get('misae')!.nodes.find((n) => n.id === 'misae_0020')!.shrinkingQuiz!
  reject(
    'misae_0020',
    { shrinkingQuiz: { ...misaeQuiz, goodEnding: misaeQuiz.badEnding, badEnding: misaeQuiz.goodEnding } },
    /invalid shrinkingQuiz endings/,
  )
  reject('apr14_0050', { conditionFormula: { kind: 'flag', flag: 999 } }, /Unknown persistent flag/)
  for (const id of ['nagisa_0980', 'nagisa_1100', 'nagisa_1600'])
    reject(id, { conditionMatch: undefined }, /stage outcome/)
  reject('apr23_0560', { endingKind: undefined }, /endingKind/)
  reject('apr23_0560', { endingKind: 'unknown' }, /endingKind/)
  reject('apr23_0560', { presentation: 'bad' }, /endingKind/)
  reject('nagisa_0390', { endingKind: 'bad' }, /endingKind/)
  reject('apr18_0300', { requiresClause: 'missing' }, /Unknown clause/)
  const manualRule = [{ kind: 'require', textId: 'node.fuuko_1600.comment.summary' }]
  reject(
    'fuuko_1600',
    { comment: { ...guide.nodeIndex.get('fuuko_1600')!.node.comment!, rules: manualRule } },
    /legacy allowlist|Formula and manual rules conflict/,
  )
  reject(
    'nagisa_0290',
    { comment: { ...guide.nodeIndex.get('nagisa_0290')!.node.comment!, rules: manualRule } },
    /legacy allowlist|Formula reference and manual rules conflict/,
  )
  const apr18Rules = guide.nodeIndex.get('apr18_0290')!.node.comment!.rules!
  reject(
    'apr18_0290',
    {
      comment: {
        ...guide.nodeIndex.get('apr18_0290')!.node.comment!,
        rules: [...apr18Rules, { kind: 'case', textId: 'node.apr18_0290.comment.rule.0' }],
      },
    },
    /legacy allowlist/,
  )
  reject(
    'apr14_0050',
    {
      comment: {
        summaryId: 'node.apr14_0050.text',
        cautionId: 'node.apr14_0050.text',
        optionGroups: [],
        rules: [{ kind: 'case', textId: 'node.apr14_0050.text' }],
      },
    },
    /legacy allowlist|Formula and manual rules conflict/,
  )
  for (const id of ['kotomi_0650', 'after_story_0460']) {
    reject(id, { conditionBasis: 'sourceGuard' }, /conditionBasis cannot be declared alongside/)
  }
  reject(
    'kotomi_0650',
    { conditionFormula: undefined, conditionMatch: undefined },
    /Expected conditionRef, conditionFormula, or conditionBasis/,
  )
  reject('fuuko_1600', { formulaRef: { sectionId: 'fuuko', nodeId: 'missing_node' } }, /does not exist/)
  reject('fuuko_1600', { formulaRef: { sectionId: 'nagisa', nodeId: 'nagisa_1600' } }, /same section/)
  reject('nagisa_0290', { formulaRef: { sectionId: 'nagisa', nodeId: 'nagisa_0300' } }, /displayable conditionFormula/)
  reject('fuuko_1600', { formulaRef: { sectionId: 'fuuko', nodeId: 'fuuko_1630' } }, /displayable conditionFormula/)
  reject(
    'after_story_0470',
    { formulaRef: { sectionId: 'after-story', nodeId: 'after_story_0460' } },
    /displayable conditionFormula/,
  )
  reject(
    'fuuko_1690',
    { formulaRef: { sectionId: 'fuuko', nodeId: 'fuuko_1660' } },
    /cascade|downstream outcome|branches/i,
  )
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

test('selectionHint covers all 45 migrated nodes and rejects legacy handwritten overlap', () => {
  const hintNodes = sections.flatMap((section) =>
    section.nodes.filter((node) => node.selectionHint).map((node) => ({ section, node })),
  )
  assert.equal(hintNodes.length, 45)

  for (const lang of ['zh', 'en', 'ja'] as const) {
    const core = guide.chunkValues(lang, 'core')
    const rawIndex = buildNodeIndex(lang)
    const parentById = new Map<string, string>()
    for (const s of sections) for (const e of s.edges) if (!parentById.has(e.to)) parentById.set(e.to, e.from)
    const nodeIndex = new Map(
      sections.flatMap((s) =>
        s.nodes.map((n) => [
          n.id,
          {
            sectionId: s.sectionId,
            text: rawIndex[n.id].text,
            kind: n.kind,
            parentId: parentById.get(n.id),
          },
        ]),
      ),
    )
    for (const { section, node } of hintNodes) {
      const localized = localizeSection(section, guide.chunkValues(lang, 'sections/' + section.sectionId), {
        lang,
        nodeIndex,
        core,
      })
      const locNode = localized.nodes.find((n) => n.id === node.id)!
      const hint = node.selectionHint!
      const surface =
        hint.kind === 'formulaSummary' || hint.kind === 'endingExclusion' ? (hint.surface ?? 'select') : 'select'
      if (surface === 'select') {
        assert.ok(locNode.comment?.selectSegments.length, `${lang} ${node.id} selectSegments`)
        assert.ok(selectSegmentText(locNode.comment.selectSegments).trim(), `${lang} ${node.id} select text`)
      } else if (surface === 'caution') {
        assert.ok(locNode.comment?.caution.trim(), `${lang} ${node.id} caution`)
        assert.ok(locNode.comment?.cautionSegments?.length, `${lang} ${node.id} cautionSegments`)
      } else {
        assert.ok((locNode.asideNotes?.length ?? 0) > 0, `${lang} ${node.id} asideNotes`)
        assert.ok(locNode.asideNoteSegments?.length, `${lang} ${node.id} asideNoteSegments`)
      }
    }
  }

  // Hard gate: selectionHint on select surface cannot coexist with legacy comment.selectId.
  const commitSec = structuredClone(sections.find((s) => s.sectionId === 'public/apr-24')!)
  const commitNode = commitSec.nodes.find((n) => n.id === 'apr24_0130')!
  commitNode.comment = {
    ...(commitNode.comment ?? { summaryId: '', optionGroups: [] }),
    selectId: 'node.apr24_0130.select',
  }
  rejectGuide('sections/public/apr-24.json', commitSec, /conflicts with legacy comment\.selectId/)

  // Hard gate: selectionHint on caution surface cannot coexist with legacy comment.cautionId.
  const cautionSec = structuredClone(sections.find((s) => s.sectionId === 'public/apr-22')!)
  const cautionNode = cautionSec.nodes.find((n) => n.id === 'apr22_0820')!
  cautionNode.comment = {
    ...(cautionNode.comment ?? { summaryId: '', optionGroups: [] }),
    cautionId: 'node.apr22_0820.caution',
  }
  rejectGuide('sections/public/apr-22.json', cautionSec, /conflicts with legacy comment\.cautionId/)

  // Hard gate: selectionHint on aside surface cannot coexist with legacy asideNoteIds.
  const asideSec = structuredClone(sections.find((s) => s.sectionId === 'nagisa')!)
  const asideNode = asideSec.nodes.find((n) => n.id === 'nagisa_1630')!
  asideNode.asideNoteIds = ['aside.lastShot']
  rejectGuide('sections/nagisa.json', asideSec, /conflicts with legacy asideNoteIds/)

  // Hard gate: formulaSummary requires conditionFormula.
  const formulaSec = structuredClone(sections.find((s) => s.sectionId === 'nagisa')!)
  const formulaNode = formulaSec.nodes.find((n) => n.id === 'nagisa_1270')!
  delete formulaNode.conditionFormula
  rejectGuide('sections/nagisa.json', formulaSec, /formulaSummary requires conditionFormula/)

  // Hard gate: unknown route in routeCommit is rejected.
  const badRouteSec = structuredClone(sections.find((s) => s.sectionId === 'public/apr-24')!)
  const badRouteNode = badRouteSec.nodes.find((n) => n.id === 'apr24_0130')!
  if (badRouteNode.selectionHint?.kind === 'routeCommit') {
    badRouteNode.selectionHint.route = 'unknown_route'
  }
  rejectGuide('sections/public/apr-24.json', badRouteSec, /invalid selectionHint route route unknown_route/)
})
