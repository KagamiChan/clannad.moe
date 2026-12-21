import { readFileSync } from 'node:fs'
import { stripTypeScriptTypes } from 'node:module'
import type { StoredSection } from '@clannad/core/node-schema'
import { historyLabel } from '../../packages/web/src/presentation.ts'
import { createRecommendations } from '../../packages/web/src/planner-recommendations.ts'
import { historyDiagram } from '../planner/history-diagram.ts'
import { rankChoices } from '@clannad/core/planner-ranking'
import { allCounts, initialState, forward, flagBit, type State, type History } from '@clannad/core/planner-transition'
import { getSteamAchievement } from '../../packages/web/src/steam-achievements.ts'
import {
  activeSavePoints,
  activeSavePointsBySection,
  alternativeRecoveryForStep,
} from '../../packages/web/src/save-points.ts'
import { visibleText } from '../../packages/web/src/visibility.ts'
import assert from 'node:assert/strict'
import { registerCatalog } from '../../packages/web/src/catalog.ts'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { test } from 'node:test'
import { generateGraph, generatePlanner, historySets, verifyForks } from '../planner/generate-planner.ts'
import { syntheticGlobal, syntheticSlot } from './save-fixture.ts'
import { createPathPlanner, isKeyChoice, type RunHistory } from '@clannad/core/path-planner'
import type { Gate, PersistentGate, PlannerNode, PlannerGraph } from '@clannad/core/planner-types'
import type { NeutralSection } from '@clannad/core/types'
import {
  AFTER_STORY_CLEAR_FLAGS,
  MAX_ORBS,
  PLANNER_CLEAR_FLAGS,
  applySaveImport,
  describeSave,
  parseSaveBuffer,
  plannerClearKey,
  setOrbCount,
  setSchoolClears,
  countOrbs,
  toggleProgressMark,
} from '@clannad/core/save'

const guide = loadGuide()
for (const key of ['zh', 'en', 'ja'] as const) registerCatalog(key === 'zh' ? 'zh-CN' : key, guide.catalogs[key])
const data = generatePlanner(guide)
const planner = createPathPlanner(data)
const unlocked = AFTER_STORY_CLEAR_FLAGS.map(plannerClearKey)

test('completion follows checked replay guards and isolates shared endings', () => {
  const changed = loadGuide((file) => {
    const raw = readGuideJson(file)
    if (file === 'save-bindings.json') {
      const replay = (raw as typeof guide.saves).clears.find((c) => c.kind === 'clear' && c.replay)!
      assert.equal(replay.flag, 43)
      replay.flag = 44
    }
    if (file.startsWith('sections/'))
      for (const node of (raw as StoredSection).nodes) {
        const guard = node.persistentGuard
        if (guard?.kind === 'flag' && guard.flag === 43) guard.flag = 44
      }
    return raw
  })
  const snapshot = generatePlanner(changed)
  const { isCompleted } = createRecommendations(snapshot, createPathPlanner(snapshot))
  const target = (id: string) => snapshot.targets.find((t) => t.id === id)!
  const replay = target('after_story_1740')
  assert.deepEqual(snapshot.completionKeys[replay.id], [plannerClearKey(44)])
  assert.ok(isCompleted(replay, [plannerClearKey(44)]))
  assert.ok(!isCompleted(replay, [plannerClearKey(43)]))
  assert.ok(!isCompleted(target('fuuko_1860'), [plannerClearKey(2), 'fuuko_1870']))
  assert.ok(isCompleted(target('fuuko_1870'), ['fuuko_1870']))
})

test('editorial preferences rank feasible paths and recommendations without changing completion or forks', () => {
  const preferred = [
    'apr14_0040',
    'apr15_0160',
    'apr18_0320',
    'apr19_0470',
    'apr20_0340',
    'apr22_0620',
    'apr23_0920',
    'apr23_1120',
    'misae_0050',
    'misae_0130',
    'kotomi_0270',
    'kotomi_0640',
    'nagisa_0310',
    'nagisa_0360',
    'nagisa_1140',
    'fujibayashi_0420',
  ]
  const explore = ['after_story_1860', 'fuuko_0850', 'tomoyo_0520', 'sunohara_0570']
  const schoolOrder = [13, 31, 3, 5, 4, 6, 30, 12, 9, 2, 15, 1]
  assert.deepEqual(data.preferences, { preferred, explore, schoolOrder })
  const changed = generatePlanner(
    loadGuide((file) =>
      file === 'planner-preferences.json'
        ? {
            preferred: preferred
              .map((id) => {
                const menu = data.nodes.find((n) => n.id === id)!.pick![0]
                return data.questions[menu].find((answer) => answer !== id)!
              })
              .reverse(),
            explore: [...explore].reverse(),
            schoolOrder: [...schoolOrder].reverse(),
          }
        : readGuideJson(file),
    ),
  )
  const other = createPathPlanner(changed)
  const normal = createRecommendations(data, planner)
  const reversed = createRecommendations(changed, other)
  function recommend(model: typeof normal, progress: string[]) {
    const { mode, left, items } = model.recommendations(progress, {}, countOrbs(progress))
    return [mode, left, ...items.map((item) => item.id)]
  }
  assert.deepEqual(recommend(normal, []), ['school', 12, 'misae_0140', 'tomoyo_0930', 'tomoyo_0940'])
  assert.deepEqual(recommend(reversed, []), ['school', 12, 'nagisa_2010', 'nagisa_1690', 'fuuko_1700'])
  const full = setOrbCount(unlocked, MAX_ORBS)
  const done = [...full, 'clear:43']
  for (const model of [normal, reversed]) {
    assert.deepEqual(recommend(model, setOrbCount(unlocked, MAX_ORBS - 1)), [
      'orbs',
      1,
      'after_story_0560',
      'after_story_0630',
      'after_story_0970',
    ])
    assert.deepEqual(recommend(model, full), ['true', 0, 'after_story_1740'])
  }
  assert.deepEqual(recommend(normal, done), ['explore', 0, ...explore.slice(0, 3)])
  assert.deepEqual(recommend(normal, [...done, 'Master']), ['explore', 0, explore[0], explore[2], explore[3]])
  assert.deepEqual(recommend(reversed, done), ['explore', 0, ...explore.slice(1).reverse()])
  assert.deepEqual(changed.forks, data.forks)
  assert.deepEqual(changed.savePoints, data.savePoints)
  assert.deepEqual(changed.targets, data.targets)
  assert.deepEqual(changed.clears, data.clears)
  let reranked = false
  for (const target of data.targets) {
    const { progress, school } = prerequisites(target.id)
    const a = planner.plan(target.id, progress, { school })
    const b = other.plan(target.id, progress, { school })
    assert.equal(b.status, a.status, target.id)
    assert.deepEqual(reversed.completionKeys(target), normal.completionKeys(target))
    if (a.path.includes('apr14_0040') && b.path.includes('apr14_0030')) reranked = true
  }
  assert.ok(reranked)
})

test('preferred answers rank every occurrence of a shared question', () => {
  const nodes = new Map(data.nodes.map((node) => [node.id, node]))
  const order = planner.playOrder()
  for (const [original, alias] of [
    ['apr26_0240', 'gunfight_0310'],
    ['apr26_0250', 'gunfight_0320'],
  ]) {
    for (const choice of [original, alias]) {
      const ranked = rankChoices(nodes, order, false, 'normal', [choice])
      assert.equal(ranked.get('apr26_0230')?.[0].to, original)
      assert.equal(ranked.get('gunfight_0300')?.[0].to, alias)
    }
  }
})

test('rewind excludes impossible skips even when the suffix reads the answer', () => {
  const history = { start: 'apr18_0290', current: { apr15_0020: 'apr15_0040' } }
  assert.deepEqual(planner.rewind('fujibayashi_0490', [], history), {
    kind: 'history',
    key: 'apr15_0020',
    school: false,
    accepts: ['apr15_0030'],
  })
})

test('rewind and save points follow play order under node and edge permutations', () => {
  const fixture = loadGuide()
  for (const section of fixture.sections.values()) {
    section.nodes.reverse()
    section.edges.reverse()
  }
  const reversed = generatePlanner(fixture)
  const other = createPathPlanner(reversed)
  assert.deepEqual([...other.playOrder()], [...planner.playOrder()])
  const shuffled = createPathPlanner({
    ...reversed,
    nodes: reversed.nodes.map((node) => ({ ...node, edges: [...node.edges].reverse() })),
  })
  assert.deepEqual([...shuffled.playOrder()], [...planner.playOrder()])
  assert.equal(planner.canHaveHistory('apr17_0420', 'apr17_0540'), false)
  assert.equal(planner.canHaveHistory('apr17_0540', 'apr17_0420'), false)
  const siblings = { start: 'apr18_0290', current: { apr17_0420: 'apr17_0440', apr17_0540: null } }
  for (const [target, key, answer] of [
    ['misae_0140', 'apr17_0540', 'apr17_0550'],
    ['fuuko_1700', 'apr17_0420', 'apr17_0440'],
  ]) {
    const gate = planner.rewind(target, [], siblings)
    assert.deepEqual(gate, { kind: 'history', key, school: false, accepts: [answer] })
    assert.deepEqual(other.rewind(target, [], siblings), gate)
    assert.deepEqual(shuffled.rewind(target, [], siblings), gate)
  }
  const history = { start: 'apr22_0850', current: { apr22_0500: 'apr22_0510', apr22_0600: 'apr22_0620' } }
  const rewind = planner.rewind('apr22_0870', [], history)
  assert.equal(rewind?.key, 'apr22_0500')
  assert.deepEqual(rewind?.accepts, ['apr22_0520'])
  assert.deepEqual(other.rewind('apr22_0870', [], history), rewind)

  function points(graph: typeof data, source: Parameters<typeof activeSavePoints>[5]) {
    return activeSavePoints(graph, () => false, String, JSON.stringify, String, source, true)
  }
  assert.deepEqual(points(reversed, other.requirements([])), points(data, planner.requirements([])))
  const checked = new Set<string>()
  const targets = new Set(data.savePoints.flatMap((point) => point.arms.flatMap((arm) => arm.targets)))
  for (const id of targets) {
    const { progress, school } = prerequisites(id)
    const plan = planner.plan(id, progress, { school })
    const active = points(data, plan)
    const permuted = points(reversed, other.plan(id, progress, { school }))
    assert.deepEqual(permuted, active, id)
    assert.deepEqual(permuted.returns, active.returns, id)
    for (const point of active.returns)
      for (const dest of point.arms[0].destinations) {
        const choices = dest.prior.flatMap((reason) =>
          reason.alternatives.length === 1 ? reason.alternatives[0].map(([, choice]) => choice) : [],
        )
        const offsets = choices.map((c) => plan.path.indexOf(c)).filter((i) => i >= 0)
        assert.deepEqual(
          offsets,
          [...offsets].sort((a, b) => a - b),
          id + '/' + point.menu,
        )
        if (point.menu === 'apr24_0380' && id.startsWith('yukine_')) {
          assert.deepEqual(
            choices.filter((c) => c.startsWith('apr22_')),
            ['apr22_0510', 'apr22_0620'],
          )
          checked.add(id)
        }
        if (point.menu === 'apr23_1100' && id.startsWith('sunohara_')) {
          assert.deepEqual(
            choices.filter((c) => c.startsWith('apr21_')),
            ['apr21_0090', 'apr21_0250', 'apr21_0490'],
          )
          checked.add(id)
        }
      }
  }
  assert.deepEqual([...checked].sort(), [
    'sunohara_0550',
    'sunohara_0560',
    'sunohara_0570',
    'yukine_0590',
    'yukine_0620',
  ])
})

test('both observation answers require a single compatible prefix', () => {
  const start = 'apr21_0371'
  const key = 'apr21_0030'
  const cases: [History, string | null][] = [
    [{ apr16_0410: 'apr16_0430' }, null],
    [{ apr16_0410: 'apr16_0420', apr18_0520: null }, key],
  ]
  for (const [current, answer] of cases) {
    const history = { start, current }
    const gate = planner.plan('sunohara_0560', [], history).missing.find((g) => g.kind === 'history' && g.key === key)
    assert.ok(gate?.kind === 'history')
    assert.equal(planner.canRecordHistory(gate, key, start, [], history), answer === key)
    assert.equal(planner.canSkipHistory(gate, start, [], history), answer === null)
  }
})

test('a retry menu has its own history heading and confirmed answer', () => {
  const key = 'fuuko_0190'
  const parent = planner.observationParent(key)
  assert.equal(parent, undefined)
  const index = guide.buildNodeIndex('en')
  const labels = [index[data.saveDates[key]].text, parent && index[parent].text, index[key].text] as const
  assert.equal(historyLabel(...labels), 'Fuko’s route · April 26 · Pranking Fuko (5)')
  assert.equal(
    historyLabel(...labels, { colon: ': ', answer: 'Just leave it' }),
    'Fuko’s route · April 26 · Pranking Fuko (5): Just leave it ×',
  )
})

test('an uncarded exit records a visit and cannot satisfy a confirmed absence', () => {
  const start = 'fuuko_0490'
  const menu = { kind: 'history' as const, key: 'fuuko_0190', accepts: ['fuuko_0190'] }
  const later = { kind: 'history' as const, key: 'fuuko_0260', accepts: ['fuuko_0270'] }
  const absent = { start, current: { fuuko_0190: null } }
  const exit = { start, current: { fuuko_0190: menu.key } }
  assert.equal(planner.canSkipHistory(menu, start, []), false)
  assert.equal(planner.canRecordHistory(later, 'fuuko_0270', start, [], absent), false)
  assert.equal(planner.canRecordHistory(later, 'fuuko_0270', start, [], exit), true)
  assert.equal(planner.plan('fuuko_1700', [], absent).status, 'unavailable')
  const rewind = planner.rewind('fuuko_1700', [], { start, current: { ...absent.current, fuuko_0260: 'fuuko_0270' } })
  assert.equal(rewind?.key, menu.key)
  assert.ok(rewind.accepts.includes(menu.key) && !rewind.accepts.includes(null))
  const sets = historySets(data)
  assert.ok(sets.reachable('fuuko_0220', sets.equals(menu.key, menu.key)))
})

test('save points keep the first positive split and reject gag, bad and duplicate forks', () => {
  assert.equal(data.savePoints.length, 16)
  const menus = new Map(data.savePoints.map((point) => [point.menu, point]))
  for (const id of ['apr16_0410', 'apr24_0780']) assert.equal(menus.get(id)?.scope, 'cross-route')
  for (const id of ['fujibayashi_0200', 'fuuko_1450', 'nagisa_1630', 'after_story_1680']) {
    assert.equal(menus.get(id)?.scope, 'in-route')
  }
  for (const id of [
    'misae_0020',
    'apr15_0290',
    'apr17_0420',
    'apr20_0110',
    'apr22_0660',
    'apr23_0240',
    'fujibayashi_0320',
  ])
    assert.ok(!menus.has(id), id)
  for (const [menu, point] of menus) {
    assert.ok(!menu.startsWith('kotomi_'))
    assert.ok(new Set(point.arms.map((arm) => arm.choice)).size >= 2)
    for (const arm of point.arms)
      for (const id of arm.targets) {
        assert.ok(data.targets.some((t) => t.id === id && t.kind !== 'bad'))
        assert.ok(!planner.sectionOf(id).startsWith('public/'))
      }
  }
})

test('save hints filter completed arms before grouping and mask every late outcome', () => {
  for (const locale of ['zh', 'en', 'ja'] as const) {
    const index = guide.buildNodeIndex(locale)
    const hidden = { zh: '剧透已隐藏', en: 'Spoiler hidden', ja: 'ネタバレ非表示' }[locale]
    const hints = (progress: string[]) =>
      activeSavePoints(
        data,
        (id) => progress.includes(id),
        (id) => visibleText(index[id], true, hidden),
        (gate) => JSON.stringify(gate),
        String,
        planner.requirements(progress),
      )
    const active = hints([])
    const late = active.get('after_story_1680')!
    assert.ok(late.arms.some((arm) => arm.destinations.some((dest) => dest.id === 'after_story_1860')))
    assert.ok(JSON.stringify(late).includes(hidden))
    assert.doesNotMatch(JSON.stringify(late), /汐|Ushio/)
    const point = active.get('fujibayashi_0200')!
    const arm = point.arms.find((arm) => arm.destinations.length === 2)!
    assert.ok(hints([arm.destinations[0].id]).has(point.menu))
    const exhausted = hints(arm.destinations.map((dest) => dest.id))
    assert.ok(!exhausted.has(point.menu))
    assert.ok(!activeSavePointsBySection(exhausted).has(point.section))
  }
})

test('save hints separate persistent menu and destination gates and filter checklist alternatives', () => {
  const hints = (progress: string[]) =>
    activeSavePoints(
      data,
      (id) => progress.includes(id),
      (id) => id,
      (gate) => JSON.stringify(gate),
      (done) => 'unlock:' + done,
      planner.requirements(progress),
    )
  const menu = 'after_story_0430'
  const step = planner.plan('after_story_1740', setOrbCount(unlocked, MAX_ORBS)).choices.find((s) => s.menu === menu)!
  assert.equal(step.kind, 'critical')
  const nine = hints(setOrbCount(unlocked, 9))
  const eleven = hints(setOrbCount(unlocked, 11))
  const akio = (points: typeof nine) =>
    points
      .get(menu)!
      .arms.flatMap((a) => a.destinations)
      .find((dest) => dest.id === 'after_story_0590')!
  const minimum = { kind: 'progress', matches: true, requirement: { kind: 'orbs', minimum: 11 } }
  assert.deepEqual(
    akio(nine).missing.map((label) => JSON.parse(label)),
    [minimum],
  )
  assert.deepEqual(akio(eleven).missing, [])
  assert.deepEqual(alternativeRecoveryForStep(nine, step), [])
  assert.deepEqual(alternativeRecoveryForStep(eleven, step), [])
  for (const n of [9, 10, 11]) {
    const progress = setOrbCount(unlocked, n)
    const plan = planner.plan('after_story_0590', progress)
    assert.equal(plan.status, n < 11 ? 'blocked' : 'reachable')
    assert.equal(hints(progress).get(menu)!.missing.length, 0)
    assert.equal(akio(hints(progress)).missing.length, Number(n < 11))
  }
  for (const n of [12, 13])
    for (const cleared of [false, true]) {
      const progress = setOrbCount(cleared ? [...unlocked, plannerClearKey(43)] : unlocked, n)
      for (const target of ['after_story_1740', 'after_story_1860']) {
        const plan = planner.plan(target, progress)
        assert.equal(
          plan.choices.some((s) => s.menu === 'after_story_1680'),
          n === 13 && cleared,
        )
      }
    }
  const locked = hints(setOrbCount([], 11))
  assert.deepEqual(locked.get(menu)!.missing, ['unlock:0'])
  assert.deepEqual(alternativeRecoveryForStep(locked, step), [])
  const late = 'after_story_1680'
  const full = setOrbCount(unlocked, MAX_ORBS)
  const repeat = hints([...full, plannerClearKey(43)])
  assert.equal(nine.get(late)!.missing.length, 2)
  assert.deepEqual(
    hints(full)
      .get(late)!
      .missing.map((label) => JSON.parse(label)),
    [{ kind: 'clear', flag: 43, matches: true }],
  )
  assert.deepEqual(repeat.get(late)!.missing, [])
  const school = hints([]).get('apr16_0410')!
  const gated = school.arms.flatMap((arm) => arm.destinations).filter((dest) => dest.missing.length)
  assert.deepEqual(
    gated.map((dest) => dest.id),
    ['tomoyo_0520', 'tomoyo_0930'],
  )
  assert.deepEqual(JSON.parse(gated[1].missing[0]), { kind: 'clear', flag: 13, matches: true })
  assert.deepEqual(JSON.parse(gated[0].missing[0]), { kind: 'clear', flag: 15, matches: true })
})

function saveHints(history: RunHistory = {}, plan?: ReturnType<typeof planner.plan>) {
  const points = activeSavePoints(
    data,
    () => false,
    (id, route) => route ?? id,
    JSON.stringify,
    String,
    plan ?? planner.requirements([], history.school),
  )
  return new Map(
    [...points].map(([menu, point]) => [
      menu,
      {
        ...point,
        arms: point.arms.map((arm) => ({
          ...arm,
          destinations: arm.destinations.map((d) => ({
            ...d,
            prior: d.prior.map((r) => r.label),
            outcome: d.prior.filter((r) => r.outcome).map((r) => r.label),
          })),
        })),
      },
    ]),
  )
}

test('selected plans retain full-search results and browse never predicts partial runs', () => {
  const full = createPathPlanner({ ...data, transfers: undefined })
  const progress = setOrbCount(unlocked, MAX_ORBS)
  const school = { apr20_0210: 'apr20_0230' }
  const start = 'apr16_0240'
  const path = full.plan('fuuko_0850', []).path
  assert.ok(path.includes(start))
  const current = Object.fromEntries(
    path.slice(0, path.indexOf(start)).flatMap((id) => {
      const pick = data.nodes.find((n) => n.id === id)!.pick
      return pick ? [pick] : []
    }),
  )
  const cases: [string[], RunHistory, string?][] = [
    [[], { current: { apr18_0550: null, apr19_0230: 'apr19_0260' } }],
    [[], {}, 'kotomi_0950'],
    [[], { start, current }, 'fuuko_0850'],
    [setOrbCount(unlocked, 11), { school }],
    [progress, {}, 'after_story_1740'],
  ]
  for (const [keys, history, target] of cases) {
    if (target) assert.deepEqual(planner.plan(target, keys, history), full.plan(target, keys, history))
    else assert.deepEqual(saveHints(history), saveHints({ school: history.school }))
  }
})

// Keep the old partial-history counterexamples as independent compiler
// checks. They must never become a browser query for every other goal.
const proof = historySets(data)
function admits(menu: string, choice: string, id: string, current: History) {
  const { success, possible } = proof.analyze(menu, choice, id, prerequisites(id).progress)
  return possible(
    Object.entries(current).reduce((set, [key, value]) => proof.and(set, proof.equals(key, value)), success),
  )
}

test('save prerequisites allow omitted menus, alternate calls and later recovery', () => {
  const hints = saveHints()
  const skipped = saveHints({ current: { apr15_0260: null } })
  for (const menu of ['apr18_0580', 'apr24_0380']) {
    for (const points of [hints, skipped]) {
      const yukine = points
        .get(menu)!
        .arms.flatMap((a) => a.destinations)
        .find((d) => d.label === 'yukine')!
      assert.doesNotMatch(JSON.stringify(yukine.prior), /apr15_0270/)
    }
  }
  const menu = 'apr24_0780'
  const hug = (points: typeof hints) => points.get(menu)!.arms.find((a) => a.choice === 'apr24_0800')!.destinations
  for (const points of [hints, saveHints({ current: { apr23_1100: 'apr23_1110' } })]) {
    assert.doesNotMatch(JSON.stringify(hug(points).find((d) => d.label === 'nagisa')!.prior), /apr23_1120/)
  }
  const fuko = (points: typeof hints) => hug(points).find((d) => d.label === 'fuuko')
  assert.deepEqual(fuko(hints)!.outcome, ['apr23_0010 apr23_0940 / apr24_0010 apr24_0210'])
  const passed = { apr23_0930: 'apr23_0950' }
  assert.ok(admits(menu, 'apr24_0800', 'fuuko_1870', passed))
  assert.ok(admits(menu, 'apr24_0800', 'fuuko_1870', { ...passed, apr24_0200: 'apr24_0210' }))
  const missed = { ...passed, apr24_0200: 'apr24_0220' }
  assert.ok(!admits(menu, 'apr24_0800', 'fuuko_1870', missed))
  assert.ok(admits(menu, 'apr24_0790', 'fuuko_1700', missed))
})

test('the 64-hit save needs one prior Yukine encounter, even before entering Tomoyo’s route', () => {
  const combo = (current: RunHistory['current']) =>
    saveHints({ current })
      .get('apr21_0080')!
      .arms.flatMap((a) => a.destinations)
      .find((d) => d.id === 'tomoyo_0520')
  assert.ok(combo({})!.outcome.includes('apr18_0010 apr18_0560 / apr19_0010 apr19_0260'))
  // Reaching this save and setting the later bonus are incompatible
  // with a confirmed absence at the first menu.
  const possible = (current: History) => admits('apr21_0080', 'apr21_0090', 'tomoyo_0520', current)
  assert.ok(!possible({ apr18_0550: null }))
  assert.ok(!possible({ apr18_0550: null, apr19_0230: 'apr19_0260' }))
  assert.ok(possible({ apr18_0550: 'apr18_0560', apr19_0230: null }))
  assert.ok(possible({ apr19_0230: 'apr19_0260' }))
  assert.ok(!possible({ apr18_0550: null, apr19_0230: null }))
})

test('cross-route saves retain dated entry choices and separate event requirements', () => {
  const hints = saveHints()
  function destination(menu: string, label: string) {
    const dest = hints
      .get(menu)
      ?.arms.flatMap((a) => a.destinations)
      .find((d) => d.label === label)
    assert.ok(dest, menu + ' → ' + label)
    return dest
  }
  function prior(menu: string, label: string, ...options: string[]) {
    const dest = destination(menu, label)
    for (const option of options)
      assert.ok(
        dest.prior.some((item) => item.endsWith(' ' + option)),
        menu + ' → ' + option,
      )
  }
  prior('apr16_0410', 'tomoyo', 'apr15_0210', 'apr16_0210')
  prior('apr18_0290', 'kotomi', 'apr15_0160', 'apr17_0240')
  prior('apr18_0290', 'fuuko', 'apr17_0440')
  assert.equal(destination('apr18_0290', 'fuuko_0850').id, 'fuuko_0850')
  assert.deepEqual(
    destination('apr18_0290', 'tomoyo_0520').missing.map((s) => JSON.parse(s)),
    [{ kind: 'clear', flag: 15, matches: true }],
  )
  prior('apr20_0210', 'misae', 'apr17_0550', 'apr18_0870')
  prior('apr20_0210', 'tomoyo_0930', 'apr19_0060')
  prior('apr21_0080', 'tomoyo', 'apr19_0060', 'apr18_0680')
  prior('apr23_1100', 'gunfight', 'apr20_0220')
  // The shortest example can use the cafeteria, but it must never be mandatory.
  const path = data.savePoints.find((p) => p.menu === 'apr23_1100')!.arms.find((a) => a.paths.gunfight_0760)!
    .paths.gunfight_0760
  assert.ok(!path.prior.includes('apr21_0060'))
  assert.ok(admits('apr23_1100', 'apr23_1120', 'gunfight_0760', { apr21_0050: null }))
  assert.ok(!admits('apr23_1100', 'apr23_1120', 'gunfight_0760', { apr21_0050: 'apr21_0070' }))
  prior('apr24_0820', 'kappei', 'apr21_0200', 'apr22_0870')
  assert.ok(!destination('apr24_0820', 'kappei').prior.some((item) => item.endsWith('apr22_0610')))
})

test('resume history can bypass the lunch scene while preserving the Kotomi result', () => {
  const start = 'apr18_0810'
  // The result card itself is reachable only after lunch. Its exit is
  // the first real join with the bypass.
  const lunch: Gate = { kind: 'history', key: 'apr18_0520', accepts: [null] }
  assert.equal(planner.canSkipHistory(lunch, 'apr18_0790', []), false)
  assert.equal(
    planner.plan('kotomi_0950', [], { start: 'apr18_0790', current: { apr18_0520: null } }).status,
    'unavailable',
  )
  assert.equal(planner.canSkipHistory(lunch, start, []), true)
  const target = 'kotomi_0950'
  const questions = planner.plan(target, [], { start }).missing
  for (const [key, expected] of [
    ['apr18_0550', true],
    ['apr15_0290', false],
  ] as const) {
    const gate = questions.find((g) => g.kind === 'history' && g.key === key)
    assert.ok(gate?.kind === 'history')
    assert.equal(planner.canSkipHistory(gate, start, []), expected)
  }
  const current = {
    apr15_0290: 'apr15_0300',
    apr17_0540: 'apr17_0550',
    apr16_0410: null,
    apr17_0260: 'apr17_0270',
    apr18_0460: 'apr18_0470',
    apr18_0520: null,
    apr18_0550: null,
    apr18_0670: 'apr18_0680',
  }
  const plan = planner.plan(target, [], { start, current })
  assert.equal(plan.path.at(-1), target)
  assert.deepEqual(plan.missing, [])
  const encounter = planner
    .plan(target, [], { start, current: { apr18_0520: null } })
    .missing.find((g) => g.kind === 'history' && g.key === 'apr18_0460')
  assert.ok(encounter?.kind === 'history' && planner.canSkipHistory(encounter, start, []))
})

test('a shared exit alone cannot bypass an unrelated history requirement', () => {
  const gate = { kind: 'history' as const, key: 'nagisa_1130', accepts: ['nagisa_1140'] }
  assert.equal(planner.canSkipHistory(gate, 'nagisa_1300', []), false)
})

test('a composite resume card does not require earning its special outcome', () => {
  const gate = { kind: 'history' as const, key: 'apr17_0260', accepts: ['apr17_0270'] }
  for (const start of ['tomoyo_0520', 'apr22_0870', 'fuuko_0850']) {
    assert.ok(planner.canSkipHistory(gate, start, []), start)
  }
  assert.equal(planner.plan('tomoyo_0520', []).status, 'blocked')
})

test('a skipped menu can be reported even when it rules out the requested ending', () => {
  for (const [start, target, key, ...options] of [
    ['apr18_0290', 'kotomi_0950', 'apr17_0230', 'apr17_0240'],
    ['apr18_0290', 'kotomi_0950', 'apr17_0260', 'apr17_0270', 'apr17_0280'],
    ['apr20_0210', 'misae_0140', 'apr18_0860', 'apr18_0870'],
    ['apr20_0210', 'tomoyo_0950', 'apr19_0050', 'apr19_0060'],
    ['apr22_0600', 'kappei_0270', 'apr21_0180', 'apr21_0200'],
  ]) {
    const gate = planner.plan(target, [], { start }).missing.find((g) => g.kind === 'history' && g.key === key)
    assert.ok(gate?.kind === 'history')
    assert.ok(planner.canSkipHistory(gate, start, []), key)
    const run = { start, current: { [key]: null } }
    const result = planner.plan(target, [], run)
    assert.equal(result.status, 'unavailable')
    assert.deepEqual(result.missing, [])
    assert.deepEqual(planner.rewind(target, [], run)?.accepts, options)
  }
  const mandatory = planner
    .plan('kotomi_0950', [], { start: 'apr18_0290' })
    .missing.find((g) => g.kind === 'history' && g.key === 'apr15_0290')
  assert.ok(mandatory?.kind === 'history' && !planner.canSkipHistory(mandatory, 'apr18_0290', []))
})

test('rewind keeps the last viable prefix and identifies the dated failed choice', () => {
  const cases: [string, string, RunHistory['current'], string, string][] = [
    [
      'nagisa_1690',
      'nagisa_1630',
      { nagisa_1010: 'nagisa_1020', nagisa_1130: 'nagisa_1140' },
      'nagisa_1030',
      'nagisa_0280',
    ],
    ['kappei_0270', 'kappei_0180', { apr20_0210: 'apr20_0230' }, 'apr20_0220', 'apr20_0010'],
    ['kappei_0270', 'apr22_0600', { apr21_0180: 'apr21_0210' }, 'apr21_0200', 'apr21_0010'],
    ['kappei_0270', 'apr22_0600', { apr21_0180: 'apr21_0210', apr20_0210: 'apr20_0230' }, 'apr20_0220', 'apr20_0010'],
  ]
  for (const [target, start, current, expected, date] of cases) {
    const history = { start, current }
    assert.equal(planner.plan(target, [], history).status, 'unavailable')
    const gate = planner.rewind(target, [], history)
    assert.deepEqual(gate?.accepts, expected === 'nagisa_1030' ? [expected, null] : [expected])
    assert.equal(data.saveDates[expected], date)
    assert.equal(data.saveDates[gate!.key], date)
  }
  const school = { start: 'after_story_0430', school: { apr20_0210: 'apr20_0230' } }
  assert.equal(planner.plan('after_story_0970', unlocked, school).status, 'unavailable')
  const gate = planner.rewind('after_story_0970', unlocked, school)
  assert.ok(gate?.school && planner.canSkipHistory(gate, school.start, unlocked))
  assert.deepEqual(gate.accepts, ['apr20_0220'])
})

test('Botan save lists critical choices in play order and highlights the later Yoshino check', () => {
  const arm = saveHints()
    .get('apr22_0600')!
    .arms.find((a) => a.choice === 'apr22_0610')!
  const dest = arm.destinations.find((d) => d.label === 'kappei')!
  assert.deepEqual(dest.prior, [
    'apr18_0010 apr18_0560',
    'apr18_0010 apr18_0590',
    'apr20_0010 apr20_0160',
    'apr20_0010 apr20_0200',
    'apr20_0010 apr20_0220',
    'apr21_0010 apr21_0100',
    'apr21_0010 apr21_0120',
    'apr21_0010 apr21_0200',
  ])
  assert.deepEqual(dest.outcome, ['apr20_0010 apr20_0220'])
  assert.ok(!admits('apr22_0600', 'apr22_0610', 'kappei_0270', { apr20_0210: 'apr20_0230' }))
})

test('history filters menu variants, incompatible paths and active plan skips', () => {
  const menu = 'apr18_0290'
  const library = { apr15_0140: 'apr15_0160', apr17_0230: 'apr17_0240' }
  const current = { ...library, apr17_0420: 'apr17_0440' }
  assert.ok(admits(menu, 'apr18_0300', 'kotomi_0950', current))
  assert.ok(admits(menu, 'apr18_0310', 'fuuko_1700', current))
  assert.ok(!admits(menu, 'apr18_0310', 'fuuko_1700', { ...library, apr17_0420: null, apr17_0510: null }))
  assert.ok(!admits(menu, 'apr18_0300', 'kotomi_0950', { apr17_0230: null }))
  assert.ok(!saveHints({}, planner.plan('kotomi_0950', [])).has(menu))
  assert.ok(!admits('apr24_0820', 'apr24_0840', 'kappei_0270', { apr22_0600: 'apr22_0620' }))
})

test('in-route saves distinguish earlier requirements and later critical choices', () => {
  const hints = saveHints()
  const hair = hints.get('fujibayashi_0200')!
  assert.ok(hair.arms.every((a) => a.destinations.every((d) => d.followUp)))
  const pass = hints.get('nagisa_1630')!.arms.find((a) => a.choice === 'nagisa_1640')!
  assert.ok(pass.destinations.every((d) => d.prior.some((item) => item.includes('nagisa_0280 nagisa_1150'))))
  const passPossible = (current: History) => admits('nagisa_1630', 'nagisa_1640', 'nagisa_1690', current)
  assert.ok(passPossible({ nagisa_1130: 'nagisa_1150' }))
  assert.ok(!passPossible({ nagisa_1130: 'nagisa_1140' }))
  assert.ok(!passPossible({ nagisa_1130: 'nagisa_1140', apr23_1100: 'apr23_1120' }))
  const night = 'fuuko_1450'
  for (const arm of hints.get(night)!.arms) {
    assert.ok(arm.destinations[0].prior.includes('fuuko_1360 fuuko_1390'))
    assert.ok(
      arm.destinations[0].prior.includes('apr23_0010 apr23_0940 / apr24_0010 apr24_0210 / apr25_0010 apr25_0120'),
    )
  }
  assert.ok(!saveHints({}, planner.plan('fuuko_1850', [])).has(night))
  const called = (current: History) => admits(night, 'fuuko_1470', 'fuuko_1700', current)
  assert.ok(called({ apr24_0200: 'apr24_0210' }))
  assert.ok(!called({ fuuko_1370: 'fuuko_1380' }))
  assert.ok(!called({ apr23_0930: null, apr24_0200: null, apr25_0110: null }))
})

test('browse uses imported answers only for inherited prerequisites', () => {
  // Give a School Life destination the same question as Yoshino's inherited gate.
  const engine = createPathPlanner({
    ...data,
    saveRequirements: {
      ...data.saveRequirements,
      fujibayashi_0490: [
        { kind: 'history', key: 'apr20_0210', accepts: ['apr20_0220'] },
        { kind: 'history', key: 'apr18_0550', accepts: [null] },
      ],
    },
  })
  for (const answer of [null, 'apr20_0230', 'apr20_0220']) {
    const flags = Array(120).fill(0)
    flags[1] = 1
    flags[55] = Number(answer === 'apr20_0220')
    flags[62] = Number(answer === 'apr20_0230')
    const { schoolHistory } = describeSave(parseSaveBuffer(syntheticGlobal(flags))).import
    assert.equal(schoolHistory?.apr20_0210, answer)
    const points = activeSavePoints(
      data,
      () => false,
      (id) => id,
      JSON.stringify,
      String,
      engine.requirements([], schoolHistory),
    )
    const prior = (menu: string, id: string) =>
      points
        .get(menu)
        ?.arms.flatMap((a) => a.destinations)
        .find((d) => d.id === id)
        ?.prior.map((reason) => reason.label)
    assert.deepEqual(prior('fujibayashi_0200', 'fujibayashi_0490'), ['apr20_0010 apr20_0220'])
    assert.deepEqual(prior('after_story_0430', 'after_story_0970'), answer === 'apr20_0220' ? [] : undefined)
  }
})

test('transferred School Life answers resolve or exclude the bread award', () => {
  const yoshino = (school?: RunHistory['school']) =>
    saveHints({ school })
      .get('after_story_0430')!
      .arms.flatMap((a) => a.destinations)
      .find((d) => d.id === 'after_story_0970')
  assert.deepEqual(yoshino()?.prior, ['School Life · apr20_0010 apr20_0220'])
  assert.deepEqual(yoshino({ apr20_0210: 'apr20_0220' })?.prior, [])
  assert.equal(yoshino({ apr20_0210: 'apr20_0230' }), undefined)
})

test('the full-orb fork offers only replay endings with either shield setting', () => {
  const menu = 'after_story_1680'
  const ids = ['after_story_1740', 'after_story_1860']
  assert.deepEqual(
    data.savePoints.find((p) => p.menu === menu)!.arms.flatMap((a) => a.targets),
    ids,
  )
  for (const shield of [true, false]) {
    const progress = new Set(setOrbCount([...unlocked, plannerClearKey(43)], MAX_ORBS))
    const point = activeSavePoints(
      data,
      () => true,
      (id) => visibleText(guide.buildNodeIndex('zh')[id], shield, '剧透已隐藏'),
      JSON.stringify,
      String,
      planner.requirements([...progress]),
    ).get(menu)!
    assert.ok(point.replay)
    assert.deepEqual(point.missing, [])
    assert.deepEqual(
      point.arms.flatMap((a) => a.destinations.map((d) => d.id)),
      ids,
    )
    assert.match(point.arms[1].destinations[0].label, shield ? /剧透已隐藏/ : /汐/)
  }
})

// Exercise local script truth tables, including counterfactual inputs
// that the complete game cannot produce. Supply an explicit fixture prefix
// that writes each input before entering the real script fragment.
function fragment(target: string, start: string, current: History = {}) {
  const inputs = Object.entries(current).filter(([, value]) => value !== null)
  const prefix: PlannerNode[] = inputs.map(([key, value], i) => ({
    id: 'input' + i,
    section: 0,
    pick: [key, value!],
    edges: [{ to: i + 1 < inputs.length ? 'input' + (i + 1) : start }],
  }))
  const root = { id: 'fixture', section: 0, edges: [{ to: prefix[0]?.id ?? start }] }
  return createPathPlanner({
    ...data,
    roots: { ...data.roots, school: root.id },
    nodes: [root, ...prefix, ...data.nodes],
    targets: [{ id: target, kind: 'ending' }],
  }).plan(target, [], { start, current })
}

function withTarget(id: string) {
  return createPathPlanner({ ...data, targets: [{ id, kind: 'ending' }] })
}

test('save hints include only live alternatives and retain both unlocked destinations', () => {
  const menu = 'apr18_0290'
  const alternatives = (plan: ReturnType<typeof planner.plan>) => {
    const step = plan.choices.find((s) => s.menu === menu)!
    assert.equal(step.kind, 'critical')
    const hints = activeSavePoints(
      data,
      () => false,
      (id) => id,
      JSON.stringify,
      String,
      plan,
    )
    return alternativeRecoveryForStep(hints, step).map((arm) => arm.choice)
  }
  assert.deepEqual(alternatives(planner.plan('tomoyo_0520', [plannerClearKey(15)])), [])
  assert.deepEqual(alternatives(planner.plan('kotomi_0950', [])), [])
  const current = { apr15_0140: 'apr15_0160', apr17_0230: 'apr17_0240', apr17_0420: 'apr17_0440' }
  for (const [choice, other] of [
    ['apr18_0300', 'apr18_0310'],
    ['apr18_0310', 'apr18_0300'],
  ]) {
    const visit = withTarget(choice).plan(choice, [], { start: menu, current })
    assert.ok(visit.choices.find((s) => s.menu === menu)!.traps.includes(other))
    assert.deepEqual(alternatives(visit), [])
  }
})

test('joint April 18 witness retains both visible options and both named continuations', () => {
  const start = 'apr18_0290'
  const fuko = proof.analyze(start, 'apr18_0310', 'fuuko_1700', [])
  const library = proof.analyze(start, 'apr18_0300', 'kotomi_0950', [])
  const prefix = fuko.witness(proof.and(fuko.success, library.success))
  const current: Record<string, string | null> = Object.fromEntries(
    prefix.map(({ choice }) => data.nodes.find((n) => n.id === choice)!.pick!),
  )
  for (const key of Object.keys(data.questions)) if (planner.canHaveHistory(key, start)) current[key] ??= null
  const visit = planner.plan('fuuko_1700', [], { start, current })
  assert.equal(visit.path.at(-1), 'fuuko_1700')
  assert.deepEqual(visit.choices[0].fork?.alternatives, [{ choice: 'apr18_0300', targets: ['kotomi_0950'] }])
  assert.equal(planner.plan('kotomi_0950', [], { start, current }).path.at(-1), 'kotomi_0950')
  const combo = planner.plan('tomoyo_0520', [plannerClearKey(15)])
  const step = combo.choices.find((s) => s.menu === start)!
  assert.ok(!step.traps.includes('apr18_0300'))
  assert.deepEqual(step.fork?.alternatives, [])
})

test('inherited facts cannot be assembled from different clears', () => {
  const state = setOrbCount(unlocked, 13)
  const at = (school: History) => planner.plan('after_story_1740', state, { school })
  const a = { nagisa_0520: 'nagisa_0520' }
  const b = { nagisa_0930: 'nagisa_0930' }
  assert.equal(at(a).status, 'reachable')
  assert.equal(at(b).status, 'reachable')
  assert.equal(at({ ...a, ...b }).status, 'unavailable')
  assert.equal(saveHints({}, at({ ...a, ...b })).size, 0)
})

test('verified forks bind the selected visit and keep return links after one side expires', () => {
  const hair = 'fujibayashi_0200'
  for (const [goal, choice, other, completed] of [
    ['fujibayashi_0680', 'fujibayashi_0210', 'fujibayashi_0220', ['fujibayashi_0490']],
    ['fujibayashi_0490', 'fujibayashi_0220', 'fujibayashi_0210', ['fujibayashi_0660', 'fujibayashi_0680']],
  ] as const) {
    const plan = planner.plan(goal, [])
    const step = plan.choices.find((s) => s.menu === hair)!
    assert.equal(step.choice, choice)
    assert.equal(plan.path[step.visit], hair)
    const project = (done: readonly string[]) =>
      activeSavePoints(
        data,
        (id) => done.includes(id),
        () => 'same',
        JSON.stringify,
        String,
        plan,
      )
    const points = project([])
    assert.deepEqual(
      alternativeRecoveryForStep(points, step).map((a) => a.choice),
      [other],
    )
    assert.deepEqual(alternativeRecoveryForStep(points, { ...step, visit: step.visit - 1 }), [])
    assert.ok(!points.has('apr18_0290') && !points.has('fujibayashi_0320'))
    assert.ok(!project(completed).has(hair))
    assert.equal(project(completed).returns[0].menu, hair)
    assert.equal(project([...completed, goal]).returns.length, 0)
  }
  assert.ok(saveHints({}, planner.plan('fuuko_1700', [])).has('apr24_0780'))
  assert.equal(saveHints({}, planner.plan('after_story_1740', [])).size, 0)
})

test('a later dependency invisible to the selected plan defeats a blanket recommendation', () => {
  const graph = fixture([
    { section: 0, id: 'start', menu: true, edges: [{ to: 'yes' }, { to: 'no' }] },
    { section: 0, id: 'yes', pick: ['start', 'yes'], edges: [{ to: 'menu' }] },
    { section: 0, id: 'no', pick: ['start', 'no'], edges: [{ to: 'menu' }] },
    { section: 0, id: 'menu', menu: true, edges: [{ to: 'a' }, { to: 'b' }] },
    { section: 0, id: 'a', pick: ['menu', 'a'], edges: [{ to: 'end' }] },
    {
      section: 0,
      id: 'b',
      pick: ['menu', 'b'],
      edges: [{ to: 'other', gates: [{ kind: 'history', key: 'start', accepts: ['yes'] }] }],
    },
    { section: 0, id: 'end', edges: [] },
    { section: 0, id: 'other', edges: [] },
  ])
  graph.roots.school = 'start'
  graph.questions = { start: ['yes', 'no'], menu: ['a', 'b'] }
  graph.targets = [
    { id: 'end', kind: 'ending' },
    { id: 'other', kind: 'ending' },
  ]
  const points = [
    {
      menu: 'menu',
      section: 'school',
      scope: 'in-route' as const,
      arms: [
        { choice: 'a', targets: ['end'], paths: {} },
        { choice: 'b', targets: ['other'], paths: {} },
      ],
    },
  ]
  graph.forks = verifyForks(graph, points)
  const engine = createPathPlanner(graph)
  const visit = (start: string) => engine.plan('end', [], { start: 'menu', current: { start } }).choices
  assert.deepEqual(visit('yes'), visit('no'))
  assert.deepEqual(visit('yes')[0].fork?.alternatives, [])
  assert.equal(graph.forks.b.other[0].choice, 'a')
  const check = () => assert.deepEqual(graph.forks, verifyForks(graph, points))
  check()
  graph.forks.a.end.push({ choice: 'b', targets: ['other'] })
  assert.throws(check)
  const onlyNo: Gate = { kind: 'history', key: 'start', accepts: ['no'] }
  graph.nodes.find((n) => n.id === 'a')!.gates = [onlyNo]
  const disjoint = verifyForks(graph, points)
  assert.deepEqual(disjoint.a.end, [])
  assert.deepEqual(disjoint.b.other, [])
  graph.nodes.find((n) => n.id === 'a')!.gates = []
  graph.nodes.find((n) => n.id === 'b')!.edges.push({ to: 'menu' })
  assert.deepEqual(verifyForks(graph, points), {})
})

test('planner catalog is deterministic and distinguishes ending, award, and spend cards', () => {
  assert.deepEqual(generatePlanner(), data)
  assert.equal(data.sections.length, 24)
  assert.equal(data.nodes.length, 1927)
  assert.deepEqual(Object.keys(data.clears).map(Number), PLANNER_CLEAR_FLAGS)
  assert.equal(data.targets.filter((target) => target.kind === 'orb').length, 14)
  assert.equal(data.targets.filter((target) => ['good', 'true', 'bad', 'ending'].includes(target.kind)).length, 49)
  assert.equal(data.targets.find((target) => target.id === 'nagisa_1330')?.kind, 'event')
  assert.ok(data.targets.some((target) => target.id === 'apr23_0560' && target.kind === 'ending'))
  const merged = {
    apr20: '0780',
    fuuko: '1180 1340 1350',
    nagisa: '0520 0600 0670 0780 0860 0930 1510 1580 1590',
    sunohara: '0130 0170 0270 0370 0470',
    yukine: '0100 0190 0200 0360 0440 0470 0480',
  }
  for (const [prefix, suffixes] of Object.entries(merged)) {
    for (const suffix of suffixes.split(' ')) {
      const id = prefix + '_' + suffix
      // Merged scenes may be event or achievement destinations, never standalone endings.
      const targets = data.targets.filter((target) => target.id === id)
      const kind = prefix === 'sunohara' ? 'event' : prefix === 'apr20' ? 'achievement' : undefined
      assert.deepEqual(targets, kind === 'event' ? [{ id, kind, eventMark: 'FakeGF' }] : kind ? [{ id, kind }] : [], id)
      assert.ok(data.nodes.find((node) => node.id === id)?.edges.length, id)
    }
  }
  assert.ok(data.nodes.every((node) => node.edges.every((edge) => !edge.unresolved)))
})

test('special events reach the intended scene and preserve their prerequisites', () => {
  const events = data.targets.filter((target) => target.kind === 'event')
  for (const { id } of events) {
    const section: NeutralSection = guide.sections.get(planner.sectionOf(id)!)!
    const node = section.nodes.find((node) => node.id === id)
    assert.ok(node, id)
    assert.notEqual(node.kind, 'condition', id + ' stops before its branch is evaluated')
  }
  const scenes = [
    'apr20_0360',
    'apr23_0660',
    'yukine_0050',
    'sunohara_0130',
    'sunohara_0170',
    'sunohara_0270',
    'sunohara_0370',
    'sunohara_0470',
    'nagisa_1330',
    'nagisa_1360',
    'nagisa_1630',
    'after_story_1250',
  ]
  assert.deepEqual(
    events
      .filter((item) => !item.eventKey)
      .map((item) => item.id)
      .sort(),
    scenes.sort(),
  )
  assert.deepEqual(
    events
      .filter((item) => item.eventKey)
      .map((item) => item.eventKey)
      .sort(),
    ['64HIT', 'Master'],
  )
  for (const id of scenes) {
    const graduation = id === 'after_story_1250'
    const wish = id === 'nagisa_1330' || id === 'nagisa_1360'
    const progress = graduation ? setOrbCount(unlocked, 13) : wish ? setOrbCount(['clear:2'], 1) : []
    if (graduation || wish) assert.equal(planner.plan(id, []).status, 'blocked', id)
    if (graduation) assert.equal(planner.plan(id, progress).status, 'reachable')
    const plan = planner.plan(
      id,
      progress,
      graduation ? { school: { nagisa_1780: 'nagisa_1790', apr20_0210: 'apr20_0220' } } : {},
    )
    assert.ok(['reachable', 'conditional'].includes(plan.status), id)
    assert.equal(plan.path.at(-1), id)
    assert.deepEqual(plan.missing, [])
    if (id === 'nagisa_1630') {
      assert.equal(plan.status, 'conditional')
      assert.ok(plan.path.includes('nagisa_1410'))
      assert.deepEqual(plan.path.slice(-3), ['nagisa_1600', 'nagisa_1610', id])
      assert.ok(
        plan.conditions.some(
          (check) => check.node === 'nagisa_1600' && check.branch === 'nagisa_1610' && check.modeled,
        ),
      )
    }
    if (id.startsWith('sunohara_')) {
      assert.deepEqual(
        plan.path.filter((node) => node.startsWith('sunohara_') && scenes.includes(node)),
        [id],
      )
    }
  }
})

test('April 20 game overs cannot bypass the choices leading to forced escape', () => {
  const exit = 'apr20_0800'
  const game = withTarget(exit)
  for (const suffix of '0410 0450 0490 0530 0570 0610 0690 0700 0710 0750 0790'.split(' ')) {
    const start = 'apr20_' + suffix
    assert.ok(!data.targets.some((target) => target.id === start), start)
    assert.equal(game.plan(exit, [], { start }).status, 'unavailable', start)
  }
  const plan = game.plan(exit, [], { start: 'apr20_0370' })
  assert.equal(plan.status, 'reachable')
  assert.deepEqual(plan.path.slice(-3), ['apr20_0770', 'apr20_0780', exit])
  assert.deepEqual(
    plan.choices.map((step) => step.choice),
    [
      'apr20_0390',
      'apr20_0430',
      'apr20_0460',
      'apr20_0500',
      'apr20_0540',
      'apr20_0590',
      'apr20_0620',
      'apr20_0730',
      'apr20_0770',
    ],
  )
  assert.ok(plan.choices.every((step) => step.kind === 'critical'))

  const achievement = getSteamAchievement('ACH_GAMEBOOK')
  assert.ok(achievement?.kind === 'target')
  assert.equal(achievement.targetId, 'apr20_0780')
  assert.equal(data.targets.find((t) => t.id === achievement.targetId)?.kind, 'achievement')
  const full = planner.plan(achievement.targetId, [])
  assert.equal(full.path[0], 'apr14_0010')
  assert.equal(full.path.at(-1), achievement.targetId)
  assert.ok(!full.path.includes('apr20_0690'))
  const keys = full.choices.filter(isKeyChoice).map((step) => step.choice)
  assert.deepEqual(keys.slice(keys.indexOf('apr20_0350')), ['apr20_0350', ...plan.choices.map((step) => step.choice)])
})

test('Fuko True Ending marks key options and keeps their prompts on the path', () => {
  const { status, choices, overlay } = planner.plan('fuuko_1700', [])
  assert.equal(status, 'conditional')
  assert.ok(overlay)
  const decisions = choices.filter(isKeyChoice)
  assert.ok(overlay.critical.has('apr18_0350'))
  assert.ok(!overlay.nodes.has('apr23_0530'), 'the Forbidden Route menu requires F3 and F405')
  assert.deepEqual(overlay.critical, new Set(decisions.map((step) => step.choice)))
  assert.ok(decisions.every((step) => overlay.nodes.has(step.menu)))
})

test('April 16 drama club advice agrees with later route checks and the chart', () => {
  for (const id of ['tomoyo_0940', 'tomoyo_0950', 'misae_0140', 'kappei_0270']) {
    const full = planner.plan(id, [])
    const current = Object.fromEntries(
      full.choices.filter((c) => full.path.includes(c.menu) && c.menu < 'apr16_0410').map((c) => [c.menu, c.choice]),
    )
    // A valid route may skip the menu. Check the advice when the menu actually appears.
    const plan = full.path.includes('apr16_0410') ? full : planner.plan(id, [], { start: 'apr16_0410', current })
    const step = plan.choices.find((step) => step.menu === 'apr16_0410')
    assert.equal(step?.kind, 'critical', id)
    assert.equal(step.choice, 'apr16_0430')
    assert.deepEqual(step.traps, ['apr16_0420'])
    assert.ok(plan.overlay?.critical.has(step.choice))
    assert.ok(plan.overlay?.trapEdges.has('apr16_0410--apr16_0420'))
    assert.equal(planner.plan(id, [], { start: 'apr16_0420', current }).status, 'unavailable', id)
    for (const branch of ['apr19_0100', 'apr20_0040', 'apr21_0040']) assert.ok(plan.path.includes(branch), id)
  }
})

test('prior clears and the first-run assumption stay separate from dated automatic checks', () => {
  const plan = planner.plan('tomoyo_0930', [plannerClearKey(13)])
  assert.ok(!plan.conditions.some((c) => c.node === 'apr14_0050'))
  for (const start of ['apr14_0030', 'apr14_0050']) {
    const resumed = planner.plan('tomoyo_0930', [plannerClearKey(13)], { start })
    assert.ok(
      resumed.conditions.some((c) => c.node === 'apr14_0050' && c.branch === 'apr14_0070' && c.prior && c.modeled),
    )
  }
  assert.deepEqual(planner.plan('apr14_0080', []).missing, [{ kind: 'clear', flag: 20, matches: true }])
  for (const id of ['apr14_0060', 'apr14_0080', 'apr14_0090', 'apr14_0100']) {
    const player = withTarget(id)
    assert.equal(player.plan(id, []).status, 'blocked')
    assert.ok(player.plan(id, [plannerClearKey(20)]).path.includes('apr14_0060'))
  }
  assert.equal(planner.plan('apr14_0080', [], { start: 'apr14_0060' }).status, 'unavailable')
  assert.equal(planner.plan('apr14_0080', ['clear:20'], { start: 'apr14_0060' }).status, 'reachable')
  assert.equal(withTarget('apr14_0070').plan('apr14_0070', [plannerClearKey(20)]).status, 'blocked')
  for (const value of [0, 1, 7, 8]) {
    const flags = Array(120).fill(0)
    flags[20] = value
    const mark = describeSave(parseSaveBuffer(syntheticGlobal(flags))).import.clears?.find((c) => c.flag === 20)
    assert.equal(mark?.cleared, value === 8 ? undefined : value > 0)
  }
  assert.ok(plan.conditions.some((c) => c.node === 'tomoyo_0900' && c.prior && c.modeled))
  for (const day of [19, 20, 21]) {
    assert.ok(plan.conditions.some((c) => c.date === 'apr' + day + '_0010' && c.basis === 'routeState' && !c.prior))
  }
})

test('Kotomi lunch can bypass the F9 write after Help only with the right earlier history', () => {
  const current = {
    apr15_0020: 'apr15_0040',
    apr15_0050: 'apr15_0060',
    apr15_0140: 'apr15_0160',
    apr15_0260: 'apr15_0270',
    apr15_0290: 'apr15_0310',
    apr16_0080: 'apr16_0090',
    apr16_0200: 'apr16_0210',
  }
  assert.equal(planner.plan('tomoyo_0940', [], { start: 'apr16_0420', current }).status, 'unavailable')
  const plan = fragment('tomoyo_0940', 'apr16_0420', current)
  for (const id of ['apr18_0530', 'apr20_0130', 'apr21_0040', 'tomoyo_0940']) assert.ok(plan.path.includes(id), id)
  assert.equal(planner.plan('misae_0140', [], { start: 'apr16_0420' }).status, 'unavailable')
})

test('early route choices are required while skipping the empty classroom leaves F128 clear', () => {
  const misae = planner.plan('misae_0140', [])
  const nagisa = planner.plan('nagisa_2010', [])
  for (const id of ['apr15_0300', 'apr17_0550']) assert.ok(misae.overlay?.critical.has(id), id)
  for (const id of ['apr15_0120', 'apr15_0160', 'apr15_0270', 'apr16_0420'])
    assert.ok(nagisa.overlay?.critical.has(id), id)
  for (const id of ['apr19_0090', 'apr20_0030', 'apr21_0030']) assert.ok(nagisa.path.includes(id), id)
  for (const plan of [misae, nagisa, planner.plan('fujibayashi_0680', []), planner.plan('tomoyo_0940', [])]) {
    assert.ok(plan.overlay)
    assert.ok(!plan.overlay.critical.has('apr18_0310'))
    assert.ok(!plan.overlay.traps.has('apr18_0300'))
    assert.ok(!plan.overlay.traps.has('apr18_0320'))
  }
  const run = { start: 'apr21_0270', current: { apr18_0330: null } }
  assert.equal(withTarget('apr21_0290').plan('apr21_0290', [], run).status, 'reachable')
  assert.equal(withTarget('apr21_0280').plan('apr21_0280', [], run).status, 'unavailable')
})

test('a mixed menu marks the chosen option even with a free alternative', () => {
  const { overlay } = planner.plan('misae_0150', [], { start: 'misae_0060' })
  assert.deepEqual(overlay?.critical, new Set(['misae_0070', 'misae_0130']))
  assert.deepEqual(overlay?.traps, new Set(['misae_0110']))
})

test('plans a personal route and retains its common-day entry, traps and flavor choices', () => {
  const plan = planner.plan('misae_0140', [])
  assert.equal(plan.status, 'conditional')
  assert.equal(plan.path[0], 'apr14_0010')
  const entry = plan.path.indexOf('misae_0010')
  assert.ok(['apr21_0600', 'apr21_0650'].includes(plan.path[entry - 1]))
  assert.equal(plan.path.at(-1), 'misae_0140')
  assert.ok(plan.choices.some((step) => step.kind === 'free' && step.free.length))
  const critical = plan.choices.find((step) => step.menu === 'misae_0020')
  assert.equal(critical?.kind, 'critical')
  assert.equal(critical?.choice, 'misae_0030')
  assert.ok(critical?.traps.includes('misae_0040'))
  assert.ok(plan.overlay?.trapEdges.has('misae_0020--misae_0040'))
  assert.ok(plan.overlay?.edges.has('misae_0020--misae_0030'))
  assert.equal(planner.plan('misae_0140', [], { start: 'misae_0010' }).status, 'reachable')
  assert.ok(
    planner.plan('gunfight_0830', []).path.includes('apr15_0130'),
    'skipping the courtyard conversation takes the supported false arm',
  )
})

test('Misae distinguishes optional encounters from unavoidable choices without taking detours', () => {
  const plan = planner.plan('misae_0140', [])
  const current = Object.fromEntries(
    plan.choices.filter((step) => step.menu < 'apr20_0210').map((step) => [step.menu, step.choice]),
  )
  for (const [menu, choice, trap] of [
    ['apr20_0110', 'apr20_0130', 'apr20_0140'],
    ['apr20_0210', 'apr20_0230', 'apr20_0220'],
    ['apr21_0590', 'apr21_0640', 'apr21_0610'],
  ]) {
    const onPath = plan.path.includes(menu)
    const encounter = onPath
      ? plan
      : fragment('misae_0140', menu, { ...current, apr18_0330: null, apr18_0520: 'apr18_0530', apr19_0300: null })
    const step = encounter.choices.find((step) => step.menu === menu)
    assert.equal(step?.conditional, onPath, menu)
    assert.equal(step.choice, choice)
    assert.deepEqual(step.traps, [trap])
    assert.ok(encounter.overlay?.critical.has(choice))
    assert.ok(encounter.overlay?.edges.has(menu + '--' + choice))
    assert.ok(encounter.overlay?.trapEdges.has(menu + '--' + trap))
    assert.equal(plan.choices.includes(step), onPath)
  }
  assert.deepEqual(
    plan.choices.filter((step) => step.menu.startsWith('apr20_') && step.traps.length).map((step) => step.menu),
    ['apr20_0210', 'apr20_0270'],
  )
  assert.equal(plan.choices.find((step) => step.choice === 'apr15_0300')?.conditional, false)
  const limited = plan.choices.find((step) => step.choice === 'apr20_0290')!
  assert.equal(limited.conditional, 'unknown')
  const without = createPathPlanner({
    ...data,
    nodes: data.nodes.map((node) => (node.id === limited.menu ? { ...node, edges: [] } : node)),
  })
  assert.equal(without.plan('misae_0140', []).status, 'unavailable')
  for (const id of ['apr15_0060', 'apr17_0460', 'apr17_0530', 'apr18_0600', 'apr20_0110', 'apr21_0480', 'apr21_0590']) {
    assert.ok(!plan.path.includes(id), id)
  }
  const midrun = planner.plan('misae_0140', [], {
    start: 'apr20_0210',
    current: { apr16_0410: null, apr18_0150: null, ...current, apr18_0330: null, apr19_0300: null },
  })
  assert.equal(midrun.choices[0]?.conditional, false)
  assert.equal(midrun.choices[0]?.menu, 'apr20_0210')
  assert.ok(!midrun.choices.some((step) => step.menu === 'apr20_0110'))
})

test('Tomoyo cannot skip the courtyard conversation even when alternatives are expensive', () => {
  const step = planner.plan('tomoyo_0470', []).choices.find((step) => step.menu === 'apr15_0110')
  assert.equal(step?.choice, 'apr15_0120')
  assert.ok(step.unresolvedAlternatives || step.traps.includes('apr15_0130'))
  assert.notEqual(step.kind, 'free')
  const forced = createPathPlanner({
    ...data,
    nodes: data.nodes.map((node) =>
      node.id === 'apr15_0110' ? { ...node, edges: node.edges.filter((edge) => edge.to === 'apr15_0130') } : node,
    ),
  })
  assert.equal(forced.plan('tomoyo_0470', []).status, 'unavailable')
})

test('a current After Story card can resolve unknown school history but never bypass unlocks', () => {
  const progress = setOrbCount(unlocked, 8)
  const history = { start: 'after_story_0620' }
  assert.equal(planner.plan('after_story_0630', progress).status, 'blocked')
  assert.equal(planner.plan('after_story_0630', progress, history).status, 'reachable')
  assert.equal(planner.plan('after_story_0630', setOrbCount([], 8), history).status, 'blocked')
})

test('April 24 distinguishes both earlier choices and the skipped menu after a merge', () => {
  const start = 'apr24_0080'
  const plain = withTarget('apr24_0110')
  const skipped = withTarget('apr24_0120')
  const run = (choice?: string | null): RunHistory =>
    choice === undefined ? { start } : { start, current: { apr23_1160: choice } }
  assert.equal(plain.plan('apr24_0110', [], run('apr23_1170')).status, 'reachable')
  assert.equal(plain.plan('apr24_0110', [], run('apr23_1190')).status, 'unavailable')
  assert.equal(plain.plan('apr24_0110', [], run(null)).status, 'unavailable')
  assert.equal(skipped.plan('apr24_0120', [], run('apr23_1170')).status, 'unavailable')
  assert.equal(skipped.plan('apr24_0120', [], run(null)).status, 'reachable')
  assert.equal(skipped.plan('apr24_0120', [], run()).status, 'blocked', 'unknown is not a skipped menu')
})

test('repeated script menus retain separate in-game dates and rounds', () => {
  const pick = (id: string) => data.nodes.find((node) => node.id === id)?.pick
  assert.deepEqual(pick('apr18_0590'), ['apr18_0580', 'apr18_0590'])
  assert.deepEqual(pick('apr19_0320'), ['apr19_0300', 'apr19_0320'])
  assert.deepEqual(pick('fuuko_1080'), ['fuuko_1070', 'fuuko_1080'])
  assert.deepEqual(pick('fuuko_1120'), ['fuuko_1110', 'fuuko_1120'])
})

test('choiceRef rejects a branch that contradicts its earlier option', () => {
  const positive = withTarget('apr17_0030')
  assert.equal(
    positive.plan('apr17_0030', [], { start: 'apr17_0020', current: { apr16_0200: 'apr16_0210' } }).status,
    'reachable',
  )
  const wrong = positive.plan('apr17_0030', [], { start: 'apr17_0020', current: { apr16_0200: 'apr16_0220' } })
  assert.equal(wrong.status, 'unavailable')
  assert.deepEqual(wrong.path, [])
})

test('history distinguishes the courtyard bypass and the two stages of the father visit', () => {
  const courtyard = withTarget('apr15_0250')
  const leave = (choice: string | null) =>
    courtyard.plan('apr15_0250', [], {
      start: 'apr15_0230',
      current: { apr15_0140: choice },
    }).status
  assert.equal(leave(null), 'reachable')
  assert.equal(leave('apr15_0150'), 'reachable')
  assert.equal(leave('apr15_0160'), 'unavailable')

  const visit = (target: string, first: string | null, second: string | null) =>
    withTarget(target).plan(target, unlocked, {
      start: 'after_story_1140',
      current: { after_story_0790: first, after_story_0820: second },
    }).status
  assert.equal(visit('after_story_1150', 'after_story_0810', 'after_story_0830'), 'reachable')
  assert.equal(visit('after_story_1160', 'after_story_0810', 'after_story_0840'), 'reachable')
  assert.equal(visit('after_story_1150', 'after_story_0810', 'after_story_0840'), 'unavailable')
  assert.equal(visit('after_story_1150', 'after_story_0800', null), 'unavailable')
  assert.equal(visit('after_story_1170', 'after_story_0800', null), 'reachable')
})

test('unlessChoice and excludedChoices reject a shortcut even when the required option is present', () => {
  const start = 'tomoyo_0680'
  const current = { apr19_0230: 'apr19_0240', apr18_0550: 'apr18_0570' }
  const target = 'tomoyo_0690'
  const planner = withTarget(target)
  assert.equal(planner.plan(target, [], { start, current }).status, 'reachable')
  assert.equal(
    planner.plan(target, [], { start, current: { ...current, apr18_0550: 'apr18_0560' } }).status,
    'unavailable',
  )
  assert.equal(planner.plan(target, [], { start, current: { apr19_0230: 'apr19_0240' } }).status, 'blocked')
})

test('After Story checks every clear flag before its title entry and Akio needs 11 orbs', () => {
  const target = 'after_story_0590'
  for (const flag of AFTER_STORY_CLEAR_FLAGS) {
    const progress = setOrbCount(
      unlocked.filter((key) => key !== plannerClearKey(flag)),
      13,
    )
    const result = planner.plan(target, progress)
    assert.equal(result.status, 'blocked')
    assert.deepEqual(result.missing, [{ kind: 'clear', flag, matches: true }])
    assert.deepEqual(result.path, [])
  }
  const below = planner.plan(target, setOrbCount(unlocked, 10))
  assert.equal(below.status, 'blocked')
  assert.deepEqual(below.missing, [{ kind: 'progress', matches: true, requirement: { kind: 'orbs', minimum: 11 } }])
  const enough = planner.plan(target, setOrbCount(unlocked, 11))
  assert.equal(enough.status, 'reachable')
  assert.ok(enough.path.includes('after_story_0470'))
  assert.ok(!enough.path.includes('after_story_0480'))
  assert.ok(enough.conditions.some((check) => check.basis === 'counter' && check.modeled))
})

test('True End requires exactly 13 at the birth arc and offers a choice only on repeat', () => {
  const start = 'after_story_1620'
  const target = 'after_story_1740'
  // A first award before the cut can raise twelve to thirteen.
  assert.equal(planner.plan(target, setOrbCount(unlocked, 12), { start }).status, 'reachable')
  assert.equal(
    planner.plan(target, setOrbCount([...unlocked, 'clear:7', 'clear:8', 'clear:11'], 12), { start }).status,
    'blocked',
  )
  const progress = setOrbCount(unlocked, 13)
  const first = planner.plan(target, progress, { start })
  assert.equal(first.status, 'reachable')
  assert.ok(first.path.includes('after_story_1660'))
  assert.ok(!first.path.includes('after_story_1690'))
  const repeat = planner.plan(target, [...progress, plannerClearKey(43)], { start })
  const replay = planner.plan(target, setOrbCount(PLANNER_CLEAR_FLAGS.map(plannerClearKey), 13), { start }, true)
  assert.ok(replay.path.includes('after_story_1670'))
  assert.ok(!replay.path.includes('after_story_1660'))
  assert.ok(replay.choices.some((step) => step.choice === 'after_story_1690'))
  assert.ok(repeat.path.includes('after_story_1670'))
  assert.ok(
    repeat.choices.some((step) => step.choice === 'after_story_1690' && step.traps.includes('after_story_1700')),
  )
})

test('After Story reads transferred School Life choices independently of the current run', () => {
  const start = 'after_story_0550'
  const progress = setOrbCount(unlocked, 12)
  const target = 'after_story_0630'
  const school = { nagisa_1780: 'nagisa_1790' }
  assert.equal(planner.plan(target, progress, { start, school }).status, 'reachable')
  assert.equal(planner.plan(target, progress, { start, current: school }).status, 'blocked')
  assert.equal(planner.plan(target, progress, { start, school: { nagisa_1780: 'nagisa_1800' } }).status, 'unavailable')
})

test('both wishes require a Fuko clear even with a manual orb', () => {
  assert.equal(data.clears[2], 'fuuko_1700')
  for (const id of ['fuuko_1700', 'fuuko_1860', 'fuuko_1870']) {
    assert.deepEqual(data.nodes.find((node) => node.id === id)?.award, { flag: 2, orbs: 0 })
  }
  for (const id of ['nagisa_1330', 'nagisa_1360']) {
    const blocked = planner.plan(id, setOrbCount([], 1))
    assert.equal(blocked.status, 'blocked')
    assert.deepEqual(blocked.missing, [{ kind: 'clear', flag: 2, matches: true }])
    assert.deepEqual(blocked.choices, [])
    assert.equal(planner.plan(id, ['clear:2']).status, 'blocked')
    const flags = new Array<number>(120).fill(0)
    flags[0] = flags[2] = 1
    const progress = applySaveImport([], describeSave(parseSaveBuffer(syntheticGlobal(flags))).import)
    assert.equal(planner.plan(id, progress).path.at(-1), id)
  }
})

test('manual Fuko endings share a route clear until the last mark is removed', () => {
  const sources = new Set(data.targets.flatMap((t) => (t.kind === 'orb' ? [plannerClearKey(t.flag!)] : [])))
  const toggle = (progress: string[], key: string) => toggleProgressMark(progress, key, sources)
  const initial = setOrbCount([], 1)
  for (const ending of ['fuuko_1700', 'fuuko_1860', 'fuuko_1870']) {
    const marked = toggle(initial, ending)
    assert.ok(marked.includes(ending) && marked.includes('clear:2'))
    assert.equal(countOrbs(marked), 1)
    const removed = toggle(marked, ending)
    assert.deepEqual(removed, initial)
    for (const id of ['nagisa_1330', 'nagisa_1360']) {
      assert.equal(planner.plan(id, marked).path.at(-1), id)
      assert.equal(planner.plan(id, removed).status, 'blocked')
    }
  }
  const first = toggle(initial, 'fuuko_1860')
  const both = toggle(first, 'fuuko_1870')
  const second = toggle(both, 'fuuko_1860')
  assert.ok(second.includes('clear:2') && second.includes('fuuko_1870'))
  assert.deepEqual(toggle(second, 'fuuko_1870'), initial)

  // Explicit school progress and imported clears are independent of ending marks.
  const checked = toggle(initial, 'clear:2')
  assert.deepEqual(toggle(toggle(checked, 'fuuko_1860'), 'fuuko_1860'), checked)
  assert.ok(toggle(setSchoolClears(first, true, sources), 'fuuko_1860').includes('clear:2'))
  for (const cleared of [true, false]) {
    const synced = applySaveImport(first, { inspectOnly: false, events: [], clears: [{ flag: 2, cleared }] })
    assert.equal(toggle(synced, 'fuuko_1860').includes('clear:2'), cleared)
  }
})

test('64 hits require Koumura and six bonuses, including either reference room visit', () => {
  const id = 'tomoyo_0520'
  const blocked = planner.plan(id, [])
  assert.equal(blocked.status, 'blocked')
  assert.deepEqual(blocked.missing, [{ kind: 'clear', flag: 15, matches: true }])
  const keys = checklist(id)
  for (const choice of [
    'apr15_0270',
    'apr17_0550',
    'apr18_0310',
    'apr18_0350',
    'tomoyo_0080',
    'tomoyo_0400',
    'tomoyo_0500',
  ]) {
    assert.ok(keys.has(choice), choice)
  }
  assert.ok(keys.has('apr18_0560') || keys.has('apr19_0260'))
  const current = {
    apr15_0260: 'apr15_0270',
    apr17_0540: 'apr17_0550',
    apr18_0330: 'apr18_0350',
    tomoyo_0060: 'tomoyo_0080',
    tomoyo_0380: 'tomoyo_0400',
    apr18_0550: 'apr18_0570',
    apr19_0230: 'apr19_0260',
  }
  const resume = (answers: Record<string, string | null>) =>
    planner.plan(id, ['clear:15'], { start: 'tomoyo_0490', current: answers })
  assert.equal(resume(current).path.at(-1), id)
  for (const menu of Object.keys(current).filter((key) => key !== 'apr18_0550')) {
    assert.equal(resume({ ...current, [menu]: null }).status, 'unavailable', menu)
  }
  for (const ending of ['tomoyo_0470', 'tomoyo_0940', 'tomoyo_0950']) {
    assert.equal(planner.plan(ending, []).path.at(-1), ending)
  }
})

test('ranked panels retry at MAX and retry-only choices require another live answer', () => {
  const current = { apr21_0310: 'apr21_0320', apr22_0760: 'apr22_0770' }
  const start = 'apr23_1040'
  const target = 'apr23_1061'
  const player = withTarget(target)
  const retry = player.plan(target, [], { start, current })
  assert.equal(retry.path[1], 'apr23_1030')
  assert.ok(['apr23_1050', 'apr23_1060'].includes(retry.choices[0].choice))
  const forced = createPathPlanner({
    ...data,
    targets: [{ id: target, kind: 'event', routes: [[{ kind: 'history', key: start, accepts: [start] }]] }],
  })
  const panel = forced.plan(target, [], { start: 'apr23_1030', current })
  assert.deepEqual(panel.path, ['apr23_1030', ...retry.path])
  for (const key of Object.keys(current)) {
    assert.deepEqual(fragment(target, start, { ...current, [key]: null }).path, [start, target])
  }
  for (const [start, menu, target] of [
    ['kappei_0130', 'kappei_0120', 'kappei_0170'],
    ['apr24_0700', 'apr24_0690', 'apr24_0731'],
    ['apr25_0220', 'apr25_0210', 'apr25_0260'],
    ['fuuko_0410', 'fuuko_0190', 'fuuko_0220'],
    ['fuuko_0520', 'fuuko_0490', 'fuuko_0550'],
    ['fuuko_0700', 'fuuko_0660', 'fuuko_0730'],
  ]) {
    const plan = fragment(target, start, current)
    assert.equal(plan.path[1], menu, start)
    assert.equal(plan.choices[0].menu, menu)
    assert.notEqual(plan.choices[0].choice, start)
  }
})

test('failed basketball searches return to the building menu until all four rooms are exhausted', () => {
  const rooms = ['nagisa_0400', 'nagisa_0550', 'nagisa_0700', 'nagisa_0810']
  const target = 'nagisa_0950'
  for (const start of ['nagisa_0320', 'nagisa_0660', 'nagisa_0920']) {
    const current = {
      apr17_0110: 'apr17_0120',
      nagisa_0400: null,
      nagisa_0550: null,
      nagisa_0700: 'nagisa_0700',
      nagisa_0810: 'nagisa_0810',
    }
    const plan = fragment(target, start, current)
    assert.ok(plan.path.includes('nagisa_0300'), start)
    assert.equal(plan.choices[0].choice, 'nagisa_0310')
    if (start !== 'nagisa_0320') {
      const exhausted = fragment(target, start, Object.fromEntries(rooms.map((id) => [id, id])))
      assert.equal(exhausted.path.at(-1), target)
      assert.ok(!exhausted.path.includes('nagisa_0300'))
    }
    const id = 'nagisa_2010'
    const forced = createPathPlanner({
      ...data,
      targets: [{ id, kind: 'good', routes: [[{ kind: 'history', key: start, accepts: [start] }]] }],
    }).plan(id, [])
    assert.ok(forced.path.includes(start))
    assert.ok(forced.path.lastIndexOf('nagisa_0300') > forced.path.indexOf(start))
  }
})

test('a no-teammate plan searches each room once before leaving the building menu', () => {
  const id = 'nagisa_2010'
  for (const choice of ['nagisa_1020', 'nagisa_1030']) {
    const player = createPathPlanner({
      ...data,
      targets: [{ id, kind: 'good', routes: [[{ kind: 'history', key: 'nagisa_1010', accepts: [choice] }]] }],
    })
    const plan = player.plan(id, [])
    assert.equal(plan.path.at(-1), id)
    assert.ok(plan.path.includes(choice))
    const rooms = new Set(['nagisa_0400', 'nagisa_0550', 'nagisa_0700', 'nagisa_0810'])
    const search = plan.path.slice(plan.path.indexOf('nagisa_0300'), plan.path.indexOf('nagisa_0950'))
    const steps = search.filter((node) => node === 'nagisa_0300' || rooms.has(node))
    assert.equal(steps.length, 8)
    for (let i = 0; i < steps.length; i += 2) {
      assert.equal(steps[i], 'nagisa_0300')
      assert.ok(rooms.delete(steps[i + 1]), steps[i + 1])
    }
  }
})

test('Fuko Master upgrades each prank twice on successful days before both titles', () => {
  const id = 'fuuko_0850'
  const keys = checklist(id)
  const days = [
    'apr21_0310',
    'apr22_0760',
    'apr23_1030',
    'apr24_0690',
    'apr25_0210',
    'fuuko_0190',
    'fuuko_0490',
    'fuuko_0660',
  ]
  const levels = [0, 0, 0, 0]
  const answers = Object.fromEntries([...keys.values()].map((step) => [step.menu, step.choice]))
  for (const [day, menu] of days.entries()) {
    const index = data.questions[menu].indexOf(answers[menu])
    assert.ok(['0', '01', '012', '0123', '0123', '01', '03', '013'][day].includes(String(index)), menu)
    assert.ok(++levels[index] <= 2, menu + ' retries at MAX')
  }
  assert.deepEqual(levels, [2, 2, 2, 2])
  for (const choice of ['apr24_0790', 'apr25_0120', 'fuuko_0270', 'fuuko_0470', 'fuuko_0610', 'fuuko_0800']) {
    assert.ok(keys.has(choice), choice)
  }
  for (const [menu, wrong] of Object.entries({
    apr24_0780: 'apr24_0800',
    apr25_0210: null,
    fuuko_0260: 'fuuko_0280',
    fuuko_0490: 'fuuko_0510',
    fuuko_0600: 'fuuko_0620',
    fuuko_0660: 'fuuko_0700',
  })) {
    assert.equal(
      planner.plan(id, [], { start: 'fuuko_0780', current: { ...answers, [menu]: wrong } }).status,
      'unavailable',
      menu,
    )
  }
})

test('achievement targets guide an unchecked run and recognize manual or imported completion', () => {
  const achievements = [
    { id: 'fuuko_0850', key: 'Master', slot: 117, choice: 'fuuko_0830' },
    { id: 'tomoyo_0520', key: '64HIT', slot: 118, choice: 'tomoyo_0500' },
  ]
  for (const { id, key, slot, choice } of achievements) {
    const plan = planner.plan(id, [id, ...prerequisites(id).progress])
    assert.equal(plan.status, 'conditional', id)
    assert.equal(plan.path.at(-1), id)
    assert.ok(plan.path.includes(choice))
    assert.deepEqual(plan.missing, [])
    assert.ok(plan.conditions.some((check) => check.node === id && check.basis === 'eventOutcome' && !check.modeled))
    assert.equal(planner.plan(id, [], { start: id }).status, 'blocked')
    const current = Object.fromEntries(plan.choices.map((step) => [step.menu, step.choice]))
    assert.equal(planner.plan(id, prerequisites(id).progress, { start: id, current }).status, 'conditional')

    const checked = planner.plan(id, [key])
    assert.equal(checked.status, 'collected')
    assert.deepEqual(checked.path, [])
    const flags = new Array<number>(120).fill(0)
    flags[slot] = 1
    const imported = describeSave(parseSaveBuffer(syntheticGlobal(flags))).import
    assert.equal(planner.plan(id, applySaveImport([], imported)).status, 'collected')
  }
})

test('an achievement marker does not satisfy a downstream event prerequisite', () => {
  const start = 'fuuko_0850'
  const goal = 'fuuko_0860'
  const gate: PersistentGate = { kind: 'progress', matches: true, requirement: { kind: 'event', key: 'Master' } }
  const gated = createPathPlanner({
    ...data,
    targets: [...data.targets, { id: goal, kind: 'ending' }],
    nodes: data.nodes.map((node) => (node.id === goal ? { ...node, gates: [gate] } : node)),
  })
  const blocked = gated.plan(goal, [], { start })
  assert.equal(blocked.status, 'blocked')
  assert.deepEqual(blocked.missing, [gate])
  assert.deepEqual(blocked.path, [])
  assert.deepEqual(gated.plan(goal, ['Master'], { start }).path, [start, goal])
})

test('save reports update confirmed orbs and clears without treating visits or slots as proof', () => {
  const prior = ['apr26_0010', 'nagisa_2010']
  const g = new Array<number>(120).fill(0)
  for (const flag of AFTER_STORY_CLEAR_FLAGS) g[flag] = 1
  g[0] = 11
  const apply = (progress: string[], bytes: Uint8Array) =>
    applySaveImport(progress, describeSave(parseSaveBuffer(bytes)).import)
  const progress = apply(prior, syntheticGlobal(g))
  assert.equal(planner.plan('after_story_0590', progress).status, 'reachable')
  assert.equal(planner.plan('after_story_0590', apply(prior, syntheticSlot(37, 204))).status, 'blocked')
  g[0] = 10
  assert.equal(planner.plan('after_story_0590', apply(progress, syntheticGlobal(g))).status, 'blocked')
  g[0] = 11
  g[1] = 0
  assert.equal(planner.plan('after_story_0590', apply(progress, syntheticGlobal(g))).status, 'blocked')
  assert.equal(planner.plan('tomoyo_0940', progress).status, 'collected')
})

test('replay simulates only the requested first award and preserves other prerequisites', () => {
  const progress = [plannerClearKey(3), plannerClearKey(31), plannerClearKey(13)]
  for (const id of ['tomoyo_0940', 'tomoyo_0930']) {
    assert.equal(planner.plan(id, progress).status, 'collected')
    const replay = planner.plan(id, progress, {}, true)
    assert.ok(replay.status === 'reachable' || replay.status === 'conditional')
    assert.equal(replay.path.at(-1), id)
  }
  const missingMisae = planner.plan('tomoyo_0930', [plannerClearKey(31)], {}, true)
  assert.equal(missingMisae.status, 'blocked')
  assert.deepEqual(missingMisae.missing, [{ kind: 'clear', flag: 13, matches: true }])
  assert.deepEqual(progress, ['clear:3', 'clear:31', 'clear:13'])
})

test('first and repeat awards follow different paths, with prerequisite pivots backed by the catalog', () => {
  const history = { start: 'sunohara_0510', current: { apr20_0210: null } }
  const first = planner.plan('sunohara_0560', [], history)
  const repeat = planner.plan('sunohara_0570', [], history)
  assert.ok(first.path.includes('sunohara_0550'))
  const earned = [plannerClearKey(9)]
  assert.equal(planner.plan('sunohara_0560', earned, history).status, 'blocked')
  assert.deepEqual(planner.plan('sunohara_0560', earned, history, true).path, first.path)
  assert.deepEqual(planner.plan('sunohara_0570', earned, history, true).path, [
    'sunohara_0510',
    'sunohara_0541',
    'sunohara_0543',
    'sunohara_0570',
  ])
  assert.deepEqual(repeat.missing, [{ kind: 'clear', flag: 9, matches: true }])
  assert.ok(data.targets.some((target) => target.id === data.clears[9] && target.kind === 'orb'))
  assert.deepEqual(planner.plan('sunohara_0570', [plannerClearKey(9)], history).path, [
    'sunohara_0510',
    'sunohara_0541',
    'sunohara_0543',
    'sunohara_0570',
  ])
})

function prerequisites(id: string) {
  const school = {
    nagisa_1780: 'nagisa_1790',
    apr20_0210: 'apr20_0220',
    apr22_0180: 'apr22_0190',
    nagisa_0520: 'nagisa_0520',
    apr22_0310: 'apr22_0320',
    apr23_1100: 'apr23_1110',
    nagisa_0110: 'nagisa_0120',
  }
  const after = planner.sectionOf(id) === 'after-story'
  const progress = after ? [...unlocked] : []
  if (id === 'tomoyo_0520') progress.push(plannerClearKey(15))
  if (id === 'nagisa_1330' || id === 'nagisa_1360') progress.push(plannerClearKey(2))
  if (id === 'tomoyo_0930') progress.push(plannerClearKey(13))
  if (id === 'sunohara_0570') progress.push(plannerClearKey(9))
  if (['after_story_1830', 'after_story_1840'].includes(id)) progress.push(plannerClearKey(32))
  const orbs = ['after_story_0560', 'after_story_0590', 'after_story_1740'].includes(id) ? 11 : after ? 8 : 1
  return { progress: setOrbCount(progress, orbs), school }
}

function planWithPrerequisites(id: string) {
  const { progress, school } = prerequisites(id)
  return planner.plan(id, progress, { school })
}

test('skipped introductions and unanswered resume gates do not imply losing choices', () => {
  const tomoyo = planner.plan('tomoyo_0950', [])
  const intro = tomoyo.choices.find((step) => step.menu === 'apr15_0260')!
  assert.ok(!isKeyChoice(intro))
  assert.ok(intro.free.includes('apr15_0280'))
  const alternate = createPathPlanner({
    ...data,
    nodes: data.nodes.map((node) =>
      node.id === intro.menu ? { ...node, edges: node.edges.filter((e) => e.to !== intro.choice) } : node,
    ),
  })
  const skipped = alternate.plan('tomoyo_0950', [])
  assert.equal(skipped.path.at(-1), 'tomoyo_0950')
  assert.ok(!skipped.path.includes('apr16_0410'))
  const resumed = planner.plan('yukine_0620', [], { start: 'yukine_0060' })
  assert.ok(resumed.choices[0].unresolvedAlternatives)
  assert.ok(!resumed.overlay!.traps.has('yukine_0070'))
  for (const answer of ['apr15_0270', 'apr15_0280', null]) {
    const plan = planner.plan('yukine_0620', [], { start: 'yukine_0060', current: { apr15_0260: answer } })
    assert.ok(!plan.choices[0].traps.length)
  }
})

test('every Avoid marker loses from the actual menu state, including composite goals', () => {
  const sets = historySets(data)
  const nodes = new Map(data.nodes.map((n) => [n.id, n]))
  for (const target of data.targets) {
    const { progress, school } = prerequisites(target.id)
    const current: Record<string, string> = planner.sectionOf(target.id) === 'after-story' ? { ...school } : {}
    const plan = planWithPrerequisites(target.id)
    const winning = sets.backward(target.id, target.routes?.map(sets.guards).reduce(sets.or, 0) ?? 1, undefined, true)
    const steps = new Map(plan.choices.map((step) => [step.menu, step]))
    let state = progress
    for (const id of plan.path) {
      const node = nodes.get(id)!
      if (node.pick) current[node.pick[0]] = node.pick[1]
      if (node.seen) current[id] = id
      if (node.award)
        state = setOrbCount(
          [...state, plannerClearKey(node.award.flag)],
          Math.min(MAX_ORBS, countOrbs(state) + node.award.orbs),
        )
      const step = steps.get(id)
      if (!step) continue
      const succeeds = (choice: string) => sets.matches(winning.get(choice) ?? 0, state, current)
      assert.ok(succeeds(step.choice), target.id + ' via ' + step.choice)
      for (const trap of step.traps) assert.ok(!succeeds(trap), target.id + ' via ' + trap)
    }
  }
})

test('save prerequisites exclude dominators and exactly cover successful histories for every arm', () => {
  const { analyze, and, or, picked, invert } = historySets(data)
  for (const point of data.savePoints)
    for (const arm of point.arms)
      for (const id of arm.targets) {
        const path = arm.paths[id]
        const context = point.menu + ' → ' + id
        const { progress, school } = prerequisites(id)
        const state = point.replay ? setOrbCount([...progress, plannerClearKey(43)], MAX_ORBS) : progress
        const { success, possible } = analyze(
          point.menu,
          arm.choice,
          id,
          state,
          point.section === 'after-story' ? school : {},
        )
        assert.ok(possible(success), context)
        function check(conditions: string[], examples: string[][]) {
          for (const c of [...conditions, ...examples.flat()]) {
            assert.ok(possible(invert(picked(c))), context + ' dominator ' + c)
          }
          for (const c of conditions) {
            assert.ok(!possible(and(success, invert(picked(c)))), context + ' unnecessary ' + c)
          }
          let cover = 0
          for (const example of examples.length ? examples : [[]]) {
            const fixed = [...conditions, ...example].map(picked).reduce(and, 1)
            assert.ok(possible(fixed), context + ' impossible example ' + example)
            assert.ok(!possible(and(fixed, invert(success))), context + ' insufficient ' + example)
            for (const c of example) {
              const reduced = [...conditions, ...example.filter((x) => x !== c)].map(picked).reduce(and, 1)
              assert.ok(possible(and(reduced, invert(success))), context + ' redundant ' + c)
            }
            cover = or(cover, fixed)
          }
          assert.ok(!possible(and(success, invert(cover))), context + ' missed alternative')
        }
        check(path.prior, path.alternatives)
        if (id === 'tomoyo_0950' && point.menu === 'apr16_0410') {
          assert.throws(() => check([...path.prior, 'apr15_0270'], []), /dominator/)
        }
        if (point.menu === 'fujibayashi_0200') assert.throws(() => check(['fujibayashi_0040'], []), /dominator/)
        if (id === 'nagisa_1690' && point.menu === 'nagisa_1630') {
          assert.throws(() => check([], [['apr23_1110'], ['nagisa_1150']]), /insufficient/)
        }
      }
})

test('every ending, light and special event has a plan with its prerequisites', () => {
  assert.equal(data.targets.length, 49 + 14 + 14 + 2)
  for (const { id } of data.targets) {
    const plan = planWithPrerequisites(id)
    assert.equal(plan.path.at(-1), id, id + ': ' + plan.status)
    if (plan.path.includes('apr18_0200')) {
      const picked = (id: string) => plan.path.includes(id)
      assert.equal(picked('apr18_0160') || picked('apr18_0180'), !picked('apr18_0170') && !picked('apr18_0190'), id)
    }
    assert.equal(new Set(plan.choices.map((step) => step.menu)).size, plan.choices.length, id)
    for (const step of plan.choices) {
      assert.ok(plan.path.includes(step.menu) && plan.path.includes(step.choice), step.menu)
      assert.equal(plan.overlay?.critical.has(step.choice), isKeyChoice(step), step.choice)
    }
  }
})

test('an uncharted first-clear test rejoins after the award on repeat', () => {
  for (const [start, award, next] of [
    ['kotomi_0870', 'kotomi_0880', 'kotomi_0950'],
    ['kappei_0220', 'kappei_0240', 'kappei_0270'],
  ]) {
    const { progress } = prerequisites(award)
    const flag = data.targets.find((t) => t.id === award)!.flag!
    const run = withTarget(next)
    const history = { start, current: award === 'kappei_0240' ? { apr20_0210: 'apr20_0220' } : undefined }
    assert.deepEqual(run.plan(next, progress, history).path, [start, award, next])
    assert.deepEqual(run.plan(next, [...progress, plannerClearKey(flag)], history).path, [start, next])
  }
})

test('first and repeat clears follow opposite arms at each light gate', () => {
  for (const [gate, award, next] of [
    ['tomoyo_0921', 'tomoyo_0930', 'tomoyo_0931'],
    ['tomoyo_0931', 'tomoyo_0940', 'tomoyo_0950'],
    ['fujibayashi_0641', 'fujibayashi_0660', 'fujibayashi_0680'],
    ['yukine_0581', 'yukine_0590', 'yukine_0620'],
    ['nagisa_1671', 'nagisa_1690', 'nagisa_1710'],
    ['after_story_0541', 'after_story_0560', 'after_story_0590'],
    ['after_story_0621', 'after_story_0630', 'after_story_0640'],
    ['after_story_0961', 'after_story_0970', 'after_story_0980'],
    ['after_story_1751', 'after_story_1760', 'after_story_1770'],
    ['after_story_1811', 'after_story_1830', 'after_story_1831'],
    ['after_story_1831', 'after_story_1840', 'after_story_1850'],
  ]) {
    const flag = data.targets.find((t) => t.id === award)!.flag!
    const base = prerequisites(award).progress
    const run = withTarget(next)
    const first = run.plan(next, base, { start: gate })
    const repeat = run.plan(next, [...base, plannerClearKey(flag)], { start: gate })
    assert.equal(first.path.at(-1), next)
    assert.equal(repeat.path.at(-1), next)
    assert.ok(first.path.includes(award), gate)
    assert.ok(!repeat.path.includes(award), gate)
    assert.notEqual(first.path[1], repeat.path[1], gate)
  }
})

test('the April 23 Kappei branch requires the résumé and room choices and allows a skipped Botan menu', () => {
  const start = 'apr23_0010'
  assert.equal(
    withTarget('apr23_0012').plan('apr23_0012', [], { start, current: { apr21_0180: null } }).status,
    'unavailable',
  )
  const choices = { apr21_0180: 'apr21_0200', apr22_0600: 'apr22_0610', apr22_0850: 'apr22_0870' }
  for (const [override, matches] of [
    [{}, true],
    [{ apr22_0600: null }, true],
    [{ apr22_0600: 'apr22_0620' }, false],
    [{ apr21_0180: null }, false],
    [{ apr22_0850: 'apr22_0860' }, false],
  ] as const) {
    const run = { start, current: { ...choices, ...override } }
    assert.equal(fragment('apr23_0012', start, run.current).status, matches ? 'reachable' : 'unavailable')
    assert.equal(fragment('apr23_0013', start, run.current).status, matches ? 'unavailable' : 'reachable')
  }
})

test('award prerequisites prefer satisfied flags and merge upper-bounded counter arms', () => {
  const twelve = setOrbCount([...unlocked, ...[7, 8, 11, 14].map(plannerClearKey)], 12)
  for (const id of ['after_story_1830', 'after_story_1840']) {
    assert.deepEqual(planner.plan(id, twelve).missing, [{ kind: 'clear', flag: 32, matches: true }])
  }
  assert.equal(planner.wishForFuko(twelve)?.id, 'nagisa_1330')
  assert.equal(planner.wishForFuko([...twelve, 'clear:32']), undefined)
  assert.equal(planner.wishForFuko([...twelve, 'clear:33', 'clear:10']), undefined)
  const lowArm = withTarget('after_story_0480').plan('after_story_0480', twelve, { start: 'after_story_0460' })
  assert.deepEqual(lowArm.missing, [{ kind: 'progress', matches: true, requirement: { kind: 'orbs', maximum: 10 } }])
  const repeat = [{ kind: 'clear', flag: 43, matches: true }]
  const full = setOrbCount([...unlocked, 'clear:8', 'clear:11'], 13)
  assert.deepEqual(planner.plan('after_story_1860', full).missing, repeat)
  const all = setOrbCount([...twelve, 'clear:32', 'clear:33', 'clear:10'], 13)
  for (const id of ['after_story_1760', 'after_story_1830', 'after_story_1840']) {
    assert.deepEqual(planner.plan(id, all, {}, true).missing, repeat)
    assert.equal(planner.plan(id, [...all, 'clear:43'], {}, true).status, 'reachable')
  }
  for (const id of ['nagisa_1330', 'nagisa_1360']) {
    assert.deepEqual(planner.plan(id, all).missing, [{ kind: 'clear', flag: 32, matches: false }])
    assert.equal(planner.plan(id, all, {}, true).status, 'conditional')
  }
})

test('school questions distinguish critical choices from reconverging flavor branches', () => {
  const full = setOrbCount(unlocked, 13)
  for (const id of ['after_story_1250', 'after_story_1740', 'after_story_1180', 'after_story_1860']) {
    // At 13 the repeat choice leading to Ushio only exists after the first True Ending.
    const progress = id === 'after_story_1860' ? [...full, 'clear:43'] : full
    const plan = planner.plan(id, progress, { school: {} })
    assert.equal(plan.status, 'reachable', id)
    assert.deepEqual(plan.missing, [])
  }
  const sanae = { kind: 'history', school: true, key: 'nagisa_1780', accepts: ['nagisa_1790'] }
  const yoshino = { kind: 'history', school: true, key: 'apr20_0210', accepts: ['apr20_0220'] }
  assert.deepEqual(planner.plan('after_story_0630', full).missing, [sanae])
  assert.deepEqual(planner.plan('after_story_0970', full).missing, [yoshino])
  assert.deepEqual(planner.plan('after_story_1740', setOrbCount(unlocked, 11)).missing, [sanae, yoshino])
  for (const suffix of ['0580', '1350', '1390', '1420', '1460']) {
    const gate = data.nodes.find((node) => node.id === 'after_story_' + suffix)?.gates?.[0]
    assert.ok(gate?.kind === 'history')
    assert.equal(planner.canSkipHistory(gate, undefined, full), gate.key === 'nagisa_0110')
  }
})

test('bulk school clears preserve manual counts and unrelated progress', () => {
  const sources = new Set(data.targets.flatMap((t) => (t.kind === 'orb' ? [plannerClearKey(t.flag!)] : [])))
  const manual = setOrbCount(['Master'], 13)
  const marked = setSchoolClears(manual, true, sources)
  assert.equal(countOrbs(marked), 13)
  assert.deepEqual(setSchoolClears(marked, false, sources), manual)
  assert.equal(countOrbs(setSchoolClears([], true, sources)), 8)
})

test('clearing Ushio cannot replace helping Yoshino on April 20', () => {
  const full = setOrbCount(unlocked, 13)
  const menus = ['after_story_0670', 'after_story_0700', 'after_story_0730', 'after_story_0760']
  for (const progress of [full, [...full, 'after_story_1860']]) {
    for (const apr20_0210 of ['apr20_0230', null]) {
      for (const target of [...menus, 'after_story_0970']) {
        assert.equal(planner.plan(target, progress, { school: { apr20_0210 } }).status, 'unavailable', target)
      }
    }
    const plan = planner.plan('after_story_0970', progress, { school: { apr20_0210: 'apr20_0220' } })
    assert.equal(plan.status, 'reachable')
    assert.deepEqual(
      plan.path.filter((id) => menus.includes(id)),
      menus,
    )
  }
})

const badgeTargets = {
  misae: ['misae_0140'],
  tomoyo: ['tomoyo_0950'],
  yukine: ['yukine_0620'],
  kyou: ['fujibayashi_0680'],
  ryou: ['fujibayashi_0490'],
  kappei: ['kappei_0270'],
  mei: ['sunohara_0560', 'sunohara_0570'],
  kotomi: ['kotomi_0950'],
  fuko: ['fuuko_1700', 'fuuko_1860', 'fuuko_1870', 'after_story_1830'],
  nagisa: ['nagisa_2010'],
  koumura: ['nagisa_1710'],
  akio: ['after_story_0560', 'after_story_0590'],
  yoshino: ['after_story_0970'],
  naoyuki: ['after_story_1760'],
  ushio: ['after_story_1860'],
  kouko: ['after_story_1840'],
}

function routeBadges() {
  const badges = new Map<string, Map<string, string>>()
  for (const section of guide.sections.values()) {
    for (const node of section.nodes) {
      const effects = node.routeBadges.filter((b) => b.effect === 'enter' || b.effect === 'exit')
      badges.set(node.id, new Map(effects.map((b) => [b.key, b.effect])))
    }
  }
  return badges
}

function assertPlanBadges(key: string, id: string, badges: Map<string, Map<string, string>>) {
  const plan = planWithPrerequisites(id)
  assert.ok(['reachable', 'conditional'].includes(plan.status), id + ': ' + plan.status)
  assert.equal(plan.path.at(-1), id)
  for (const node of plan.path)
    assert.ok(badges.get(node)?.get(key) !== 'exit', `${id} path includes exit:${key} at ${node}`)
  for (const step of plan.choices)
    for (const trap of step.traps)
      assert.ok(badges.get(trap)?.get(key) !== 'enter', `${id} trap includes enter:${key} at ${trap}`)
}

test('every route badge agrees with planned paths and traps', () => {
  const badges = routeBadges()
  const keys = new Set([...badges.values()].flatMap((effects) => [...effects.keys()]))
  assert.deepEqual(new Set(Object.keys(badgeTargets)), keys)
  for (const [key, ids] of Object.entries(badgeTargets)) for (const id of ids) assertPlanBadges(key, id, badges)
})

test('inverted route badges fail on both the planned option and its trap', () => {
  const badges = routeBadges()
  const check = () => assertPlanBadges('misae', 'misae_0140', badges)
  badges.set('apr20_0220', new Map([['misae', 'enter']]))
  assert.throws(check, /trap includes enter:misae at apr20_0220/)
  badges.set('apr20_0230', new Map([['misae', 'exit']]))
  assert.throws(check, /path includes exit:misae at apr20_0230/)
})

test('both Fuko endings require drama club help and the April 21 Nagisa branch', () => {
  for (const id of ['fuuko_1700', 'fuuko_1860']) {
    const plan = planner.plan(id, [])
    assert.equal(plan.path.at(-1), id)
    assert.ok(plan.path.includes('apr21_0070'), id)
    const help = plan.choices.find((step) => step.menu === 'apr16_0410')
    assert.equal(help?.choice, 'apr16_0420', id)
    assert.deepEqual(help.traps, ['apr16_0430'], id)
    assert.equal(planner.plan(id, [], { start: 'apr16_0430' }).status, 'unavailable', id)
  }
})

test('formula branches and conditional destinations respect selected and skipped menus', () => {
  function reachable(start: string, target: string, current: RunHistory['current']) {
    const plan = withTarget(target).plan(target, [], { start, current })
    return plan.path.at(-1) === target && !plan.missing.length
  }
  // Exactly one fortune-telling menu runs. Exercise both outcomes of each variant.
  for (const choice of ['apr18_0160', 'apr18_0170', 'apr18_0180', 'apr18_0190']) {
    const history = {
      apr16_0410: null,
      apr18_0140: choice < 'apr18_0180' ? choice : null,
      apr18_0150: choice >= 'apr18_0180' ? choice : null,
    }
    const eligible = choice !== 'apr18_0170' && choice !== 'apr18_0190'
    assert.equal(reachable('apr20_0280', 'apr20_0310', history), eligible)
    assert.equal(reachable('apr20_0280', 'apr20_0320', history), !eligible)
  }
  for (const help of ['apr16_0420', null]) {
    const history = { apr23_0820: null, apr16_0410: help }
    assert.equal(reachable('yukine_0160', 'yukine_0170', history), !!help)
    assert.equal(reachable('yukine_0160', 'yukine_0180', history), !help)
  }
  assert.ok(reachable('yukine_0160', 'yukine_0170', { apr23_0820: 'apr23_0820', apr16_0410: null }))
  for (const [start, yes] of [
    ['apr23_0570', 'apr23_0580'],
    ['apr24_0490', 'apr24_0500'],
  ]) {
    for (const choice of ['apr20_0230', null, 'apr20_0220']) {
      assert.equal(
        reachable(start, yes, {
          apr18_0580: 'apr18_0600',
          apr21_0050: null,
          apr20_0210: choice,
          apr22_0120: 'apr22_0140',
        }),
        choice !== 'apr20_0220',
      )
    }
  }
  for (const choice of ['apr15_0160', 'apr15_0150', null]) {
    const history = { apr15_0140: choice, apr17_0230: 'apr17_0240', apr17_0420: null, apr17_0510: null }
    assert.equal(reachable('apr18_0260', 'apr18_0270', history), choice === 'apr15_0160')
    assert.equal(reachable('apr18_0290', 'apr18_0300', history), choice === 'apr15_0160')
  }
})

// Replay independently of solver reachability. Only displayed instructions
// constrain menus. At an unmodeled fork use the explicit route assumption.
function replayChecklist(id: string, omit?: string) {
  const { progress, school } = prerequisites(id)
  const plan = planWithPrerequisites(id)
  const nodes = new Map(data.nodes.map((node) => [node.id, node]))
  const instructions = new Map(plan.choices.filter(isKeyChoice).map((step) => [step.menu, step.choice]))
  if (omit) instructions.delete(omit)
  const assumptions = new Map(plan.conditions.map((c) => [c.node, c.branch]))
  assert.equal(assumptions.size, plan.conditions.length, id)
  for (const [node, branch] of assumptions) {
    assert.ok(plan.path.includes(node), node)
    if (node !== branch) assert.equal(plan.path[plan.path.indexOf(node) + 1], branch)
  }
  assert.ok(!assumptions.has('apr14_0050'), id)
  const inBook = id === 'apr20_0360' || id === 'apr20_0780'
  if (!inBook) assert.ok(!plan.path.includes('apr20_0360'), id)
  const start = planner.sectionOf(id) === 'after-story' ? data.roots.after : data.roots.school
  const routes = data.targets.find((target) => target.id === id)?.routes
  const written = new Set(
    [
      ...(routes?.flat() ?? []),
      ...data.nodes.flatMap((node) => [...(node.gates ?? []), ...node.edges.flatMap((edge) => edge.gates ?? [])]),
    ].flatMap((g) => (g.kind === 'history' && !g.school ? [g.key] : [])),
  )
  const visited = new Set<string>()
  const stack = new Set<string>()
  function walk(at: string, current: Record<string, string>, flags: Set<string>, count: number) {
    const node = nodes.get(at)!
    const key = JSON.stringify([at, current, [...flags], count])
    assert.ok(!stack.has(key), id + ' cycles at ' + at)
    if (visited.has(key)) return
    stack.add(key)
    function allows(gate: Gate) {
      if (gate.kind === 'history') {
        const answers: Record<string, string> = gate.school ? school : current
        return gate.accepts.includes(answers[gate.key] ?? null)
      }
      if (gate.kind === 'clear') return flags.has(plannerClearKey(gate.flag)) === gate.matches
      const r = gate.requirement
      const met =
        r.kind === 'event'
          ? flags.has(r.key)
          : 'exact' in r
            ? count === r.exact
            : 'maximum' in r
              ? count <= r.maximum
              : count >= r.minimum
      return met === gate.matches
    }
    assert.ok(node.gates?.every(allows) ?? true, id + ' invalid entry ' + at)
    if (at === id) {
      assert.ok(!routes || routes.some((route) => route.every(allows)), id + ' missing event prerequisites')
      stack.delete(key)
      return
    }
    if (node.seen) current = { ...current, [at]: at }
    if (node.pick && written.has(node.pick[0])) current = { ...current, [node.pick[0]]: node.pick[1] }
    if (node.award) {
      flags = new Set(flags).add(plannerClearKey(node.award.flag))
      count = Math.min(MAX_ORBS, count + node.award.orbs)
    }
    const choice = instructions.get(at)
    const edges = node.edges
    const next = new Set(
      edges
        .filter((edge) => {
          if (choice && edge.to !== choice) return false
          if (edge.basis && !edge.modeled && assumptions.has(at) && edge.to !== assumptions.get(at)) return false
          return (edge.gates?.every(allows) ?? true) && (nodes.get(edge.to)!.gates?.every(allows) ?? true)
        })
        .map((edge) => edge.to),
    )
    assert.ok(next.size, id + ' dead end at ' + at)
    if (assumptions.has(at) && assumptions.get(at) !== at) {
      assert.deepEqual([...next], [assumptions.get(at)], id + ' contradicts ' + at)
    }
    for (const to of next) walk(to, current, flags, count)
    stack.delete(key)
    visited.add(key)
  }
  walk(start, {}, new Set(progress), countOrbs(progress))
}

test('every displayed checklist survives every unlisted choice from its root', () => {
  assert.equal(data.targets.length, 79)
  for (const { id } of data.targets) replayChecklist(id)
  assert.throws(() => replayChecklist('fuuko_0850', 'fuuko_0260'), /missing event prerequisites/)
  assert.throws(() => replayChecklist('tomoyo_0520', 'tomoyo_0060'), /missing event prerequisites/)
  assert.throws(() => replayChecklist('misae_0140', 'misae_0020'), /dead end at misae_0150/)
})

function checklist(id: string) {
  const plan = planWithPrerequisites(id)
  assert.equal(plan.path.at(-1), id)
  return new Map(plan.choices.filter(isKeyChoice).map((step) => [step.choice, step]))
}

test('shared days commit to a single route before reference room and dorm checks', () => {
  for (const { id } of data.targets) {
    if (id.startsWith('yukine_') || id === 'apr23_0660') {
      const keys = [...checklist(id).keys()]
      assert.deepEqual(
        keys.filter((key) => ['apr18_0560', 'apr18_0600'].includes(key)),
        ['apr18_0560', 'apr18_0600'],
        id,
      )
    }
    if (/^(kappei_|fujibayashi_|apr20_0360|apr20_0780)/.test(id)) {
      const keys = checklist(id)
      assert.ok(keys.has('apr16_0430'), id)
      assert.ok(!keys.has('apr20_0290') && !keys.has('apr21_0060'), id)
      assert.ok(keys.has('apr18_0680') || keys.has('apr20_0220') || keys.has('apr20_0300'), id)
    }
  }
  assert.ok(checklist('fujibayashi_0670').has('fujibayashi_0420'))
  const kiss = {
    start: 'fujibayashi_0410',
    current: { fujibayashi_0200: 'fujibayashi_0220', fujibayashi_0320: 'fujibayashi_0330' },
  }
  assert.equal(planner.plan('fujibayashi_0670', [], kiss).status, 'unavailable')
  assert.equal(planner.plan('fujibayashi_0490', [], kiss).status, 'reachable')
  const bad = checklist('misae_0150')
  assert.ok(bad.has('misae_0040') || bad.has('misae_0050'))
  assert.ok(![...bad.values()].some((step) => ['misae_0060', 'misae_0100'].includes(step.menu)))
})

test('Heartbeat game overs remain individually reachable inside the gamebook', () => {
  for (const suffix of '0410 0450 0490 0530 0570 0610 0690 0700 0710 0750 0790'.split(' ')) {
    const id = 'apr20_' + suffix
    const plan = planner.plan(id, [])
    assert.ok(plan.path.includes('apr20_0360'), id)
    assert.equal(plan.path.at(-1), id)
  }
})

test('Sunohara can return to the sisters and resume without guessing a dominating observation', () => {
  const nagisa = checklist('sunohara_0270')
  for (const key of ['apr16_0430', 'apr23_1110', 'sunohara_0250']) assert.ok(nagisa.has(key), key)
  assert.ok(!nagisa.has('apr21_0060'))
  for (const id of ['sunohara_0550', 'sunohara_0560', 'sunohara_0570']) {
    const { progress } = prerequisites(id)
    for (const choice of ['sunohara_0360', 'sunohara_0460']) {
      assert.ok(!planWithPrerequisites(id).overlay?.traps.has(choice))
      const resumed = planner.plan(id, progress, {
        start: choice,
        current: choice === 'sunohara_0360' ? { apr18_0330: null, apr20_0210: null } : { apr20_0210: null },
      })
      assert.ok(resumed.path.includes('sunohara_0030'), choice)
      assert.equal(resumed.path.at(-1), id)
    }
    const asks = (start: string) =>
      planner.plan(id, progress, { start }).missing.some((g) => g.kind === 'history' && g.key === 'apr21_0030')
    assert.equal(asks('apr21_0060'), false)
    assert.equal(asks('apr21_0371'), true)
  }
  assert.equal(planner.observationParent('apr21_0030'), 'apr21_0020')
})

test('Kotomi counts confession before testing six points and can always decline', () => {
  const current = {
    apr15_0080: null,
    apr16_0290: 'apr16_0300',
    apr19_0420: 'apr19_0430',
    apr19_0450: 'apr19_0470',
    kotomi_0020: 'kotomi_0030',
    kotomi_0250: 'kotomi_0270',
    kotomi_0370: 'kotomi_0380',
  }
  const request = withTarget('kotomi_0680')
  assert.equal(request.plan('kotomi_0680', [], { start: 'kotomi_0630', current }).status, 'unavailable')
  assert.equal(request.plan('kotomi_0680', [], { start: 'kotomi_0640', current }).status, 'reachable')
  for (const key of ['apr16_0290', 'apr19_0420', 'apr19_0450', 'kotomi_0020', 'kotomi_0250']) {
    assert.equal(fragment('kotomi_0680', 'kotomi_0630', { ...current, [key]: null }).status, 'reachable', key)
  }
  const alternate = {
    ...current,
    apr15_0080: 'apr15_0090',
    apr16_0290: null,
    kotomi_0250: null,
    kotomi_0370: 'kotomi_0390',
  }
  assert.equal(request.plan('kotomi_0680', [], { start: 'kotomi_0630', current: alternate }).status, 'unavailable')
  assert.ok(checklist('kotomi_0920').has('kotomi_0640'))
  for (const id of ['kotomi_0930', 'kotomi_0940', 'kotomi_0950']) {
    assert.equal(checklist(id).get('kotomi_0700')?.conditional, true, id)
  }
})

test('Fuko endings call out in the corridor and avoid MAX retries', () => {
  for (const id of ['fuuko_1700', 'fuuko_1860', 'fuuko_1870']) {
    const keys = checklist(id)
    assert.ok(keys.has('apr23_0940') || keys.has('apr24_0210') || keys.has('apr25_0120'), id)
    assert.ok(!keys.has('fuuko_0200') && !keys.has('fuuko_0500'))
    if (id === 'fuuko_1870') assert.ok(!keys.has('apr25_0120'))
    const start = id === 'fuuko_1700' ? 'fuuko_1600' : id === 'fuuko_1860' ? 'fuuko_1690' : 'fuuko_1710'
    assert.equal(
      planner.plan(id, [], {
        start,
        current: { apr23_0930: null, apr24_0200: null, apr25_0110: null },
      }).status,
      'unavailable',
    )
  }
  for (const [menu, exit, next] of [
    ['fuuko_0190', 'fuuko_0190', 'fuuko_0220'],
    ['fuuko_0490', 'fuuko_0540', 'fuuko_0550'],
  ]) {
    const plan = withTarget(next).plan(next, [], { start: menu })
    assert.equal(plan.choices.filter(isKeyChoice)[0]?.choice, exit)
  }
})

test('basketball uses the same recruit on both dates and the bakery visit decides Koumura', () => {
  for (const id of ['nagisa_1630', 'nagisa_1990', 'nagisa_2000', 'nagisa_2010']) {
    const plan = planWithPrerequisites(id)
    for (const key of ['nagisa_0310', 'nagisa_0360', 'nagisa_0580'])
      assert.ok(plan.choices.some((c) => c.choice === key && isKeyChoice(c)))
    for (const node of ['nagisa_0600', 'nagisa_1110', 'nagisa_1440', 'nagisa_1610'])
      assert.ok(plan.path.includes(node), id)
    assert.ok(!plan.path.includes('apr18_0520') && !plan.path.includes('apr18_0540'))
    assert.ok(plan.conditions.find((c) => c.node === 'apr19_0080')?.skipped?.includes('apr18_0520'))
  }
  for (const id of ['nagisa_1690', 'nagisa_1710', 'nagisa_1700']) {
    const met = id !== 'nagisa_1700'
    assert.ok(checklist(id).has(met ? 'nagisa_1150' : 'nagisa_1140'))
    assert.ok(planWithPrerequisites(id).path.includes(met ? 'nagisa_1670' : 'nagisa_1680'))
  }
  const bakery = withTarget('nagisa_1670')
  for (const plan of [null, 'nagisa_1030', 'nagisa_1020']) {
    const current = {
      apr23_1100: 'apr23_1110',
      nagisa_0110: 'nagisa_0120',
      nagisa_0180: 'nagisa_0200',
      nagisa_1010: plan,
    }
    assert.equal(
      bakery.plan('nagisa_1670', [], { start: 'nagisa_1660', current }).status,
      plan === 'nagisa_1020' ? 'unavailable' : 'reachable',
    )
  }
  const recruits = ['0520', '0600', '0670', '0780', '0860', '0930', '1510', '1580']
  for (const recruit of [...recruits, '1590']) {
    const current = Object.fromEntries(recruits.map((n) => ['nagisa_' + n, n === recruit ? 'nagisa_' + n : null]))
    for (const [start, yes] of [
      ['nagisa_0980', 'nagisa_0990'],
      ['nagisa_1100', 'nagisa_1120'],
      ['nagisa_1420', 'nagisa_1430'],
      ['nagisa_1600', 'nagisa_1610'],
    ]) {
      const expected =
        start === 'nagisa_1600' ? ['0520', '0600', '0930', '1510', '1580'].includes(recruit) : recruit >= '1510'
      assert.equal(fragment(yes, start, current).status, expected ? 'reachable' : 'unavailable', start + recruit)
    }
  }
})

test('gunfight losses lock the lunch branch and baseball uses only one April 17 path', () => {
  for (const id of ['gunfight_0470', 'gunfight_0450']) {
    const keys = checklist(id)
    assert.ok(keys.has('gunfight_0090'))
    assert.ok(keys.has('apr22_0520'))
    assert.ok(planWithPrerequisites(id).path.includes('gunfight_0260'))
    if (id === 'gunfight_0470') assert.ok(keys.get('apr23_0250')?.traps.includes('apr23_0260'))
    else assert.ok(keys.has('apr23_0260') && keys.has('apr24_0400'))
  }
  for (const id of ['gunfight_0760', 'gunfight_0770']) {
    const keys = checklist(id)
    for (const choice of ['apr23_1120', 'gunfight_0100', 'gunfight_0130', 'gunfight_0160'])
      assert.ok(keys.has(choice), id)
    assert.ok(planWithPrerequisites(id).path.includes('gunfight_0270'))
    assert.notEqual(keys.has('apr17_0440'), keys.has('apr17_0530'))
  }
})

test('Jet Saito requires the exact F805 count and the TV scene', () => {
  const id = 'apr22_0870'
  const plan = planner.plan(id, [])
  assert.ok(['reachable', 'conditional'].includes(plan.status))
  assert.equal(plan.path.at(-1), id)
  const picked = (choice: string) => plan.choices.some((step) => step.choice === choice)
  assert.notEqual(picked('apr17_0070'), picked('apr17_0100'))
  for (const choice of [
    'apr16_0210',
    'apr17_0130',
    'apr18_0560',
    'apr18_0600',
    'apr20_0230',
    'apr21_0200',
    'apr22_0520',
    id,
  ])
    assert.ok(picked(choice), choice)
  for (const choice of ['apr21_0070', 'apr22_0620']) assert.ok(!picked(choice))
  for (const current of [
    { apr17_0050: 'apr17_0070', apr17_0080: 'apr17_0100' },
    { apr17_0050: 'apr17_0060', apr17_0080: 'apr17_0090' },
  ])
    assert.equal(planner.plan(id, [], { start: 'apr17_0110', current }).status, 'unavailable')
  assert.equal(
    planner.plan(id, [], { start: 'apr21_0080', current: { apr21_0050: 'apr21_0070' } }).status,
    'unavailable',
  )
})

function fixture(nodes: PlannerNode[]): PlannerGraph {
  return {
    schoolClear: 1,
    replayClear: 43,
    spend: { flag: 32, enables: [33, 10] },
    nodes,
    questions: { X: ['A', 'B'] },
    clears: { 1: 'step' },
    sections: ['school', 'after-story'],
    roots: { school: 'X', after: 'after' },
    targets: [{ id: 'end', kind: 'ending' }],
  }
}

test('seen menus retain the visit value exactly once alongside ordinary answers', () => {
  const graph = fixture([{ id: 'X', section: 0, menu: true, seen: true, edges: [] }])
  for (const choices of [
    ['A', 'B'],
    ['A', 'B', 'X'],
  ]) {
    graph.questions.X = choices
    assert.deepEqual(historyDiagram(graph).domains.get('X'), [null, 'A', 'B', 'X'])
  }
})

test('save witnesses evaluate earlier menus after observations and first awards', () => {
  const graph = fixture([
    { id: 'step', section: 0, seen: true, award: { flag: 1, orbs: 1 }, edges: [{ to: 'X' }] },
    { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }] },
    { id: 'A', section: 0, pick: ['X', 'A'], edges: [{ to: 'Y' }] },
    { id: 'Y', section: 0, menu: true, edges: [{ to: 'end' }] },
    { id: 'end', section: 0, pick: ['Y', 'end'], edges: [] },
  ])
  graph.roots.school = 'step'
  graph.questions.Y = ['end']
  const sets = historySets(graph)
  const [visit] = sets.analyze('Y', 'end', 'end', []).witness(sets.picked('A'))
  assert.equal(visit.menu.id, 'X')
  assert.ok(visit.matches(sets.equals('step', 'step')))
  assert.ok(visit.matches(sets.equals(plannerClearKey(1), 'yes')))
  assert.ok(visit.matches(sets.equals('orbs', '1')))
  assert.ok(visit.matches(sets.equals('X', null)))
  assert.ok(!visit.matches(sets.picked('A')))
})

test('forward and backward agree on every local state and singleton postcondition', () => {
  const history: Gate = { kind: 'history', key: 'X', accepts: [null, 'A'] }
  const clear: Gate = { kind: 'clear', flag: 1, matches: true }
  const event: Gate = { kind: 'progress', requirement: { kind: 'event', key: 'event' }, matches: true }
  const exact: Gate = { kind: 'progress', requirement: { kind: 'orbs', exact: 4 }, matches: true }
  const minimum: Gate = { kind: 'progress', requirement: { kind: 'orbs', minimum: 3 }, matches: false }
  const maximum: Gate = { kind: 'progress', requirement: { kind: 'orbs', maximum: 8 }, matches: true }
  const pick: PlannerNode['pick'] = ['X', 'B']
  const award = { flag: 1, orbs: 1 }
  const cases: [Partial<PlannerNode>, Gate[]][] = [
    ...[history, clear, event, exact, minimum, maximum].map((g): [Partial<PlannerNode>, Gate[]] => [
      { gates: [g] },
      [],
    ]),
    [{ pick }, []],
    [{ seen: true }, []],
    [{ award }, []],
    [{ award: { flag: 1, orbs: -1 } }, []],
    [
      { gates: [history], pick, seen: true, award },
      [{ ...history, accepts: ['B'] }, { kind: 'history', key: 'step', accepts: ['step'] }, clear, exact],
    ],
  ]
  for (const [effects, gates] of cases) {
    const edge = { to: 'end', gates }
    const node = { id: 'step', section: 0, edges: [edge], ...effects }
    const sets = historySets(
      fixture([{ id: 'X', menu: true, section: 0, edges: [] }, node, { id: 'end', section: 0, edges: [] }]),
    )
    const states: { current: History; progress: string[]; key: string; singleton: number; next?: string }[] = []
    for (const X of [null, 'A', 'B'])
      for (const step of node.seen ? [null, 'step'] : [null]) {
        for (const owned of [false, true])
          for (const n of allCounts)
            for (const done of effects.gates?.includes(event) ? [false, true] : [false]) {
              const current = { X, step }
              const progress = setOrbCount([...(owned ? ['clear:1'] : []), ...(done ? ['event'] : [])], n)
              const { enter, leave } = forward(new Set(progress), (g, s) => s.current[g.key] ?? null)
              const entered = enter(node, initialState(n, owned ? 2n : 0n, current), [], 'strict')
              const result = entered && leave(edge, entered, [], 'strict')
              const key = (h: History, count: number, flag: boolean) => JSON.stringify([h.X, h.step, count, flag, done])
              if (effects.award && !gates.length)
                assert.equal(result?.orbs, owned ? n : Math.max(0, Math.min(MAX_ORBS, n + effects.award.orbs)))
              let singleton = sets.and(sets.equals('X', X), sets.equals('orbs', String(n)))
              singleton = sets.and(singleton, sets.equals('clear:1', owned ? 'yes' : null))
              if (node.seen) singleton = sets.and(singleton, sets.equals('step', step))
              if (effects.gates?.includes(event))
                singleton = sets.and(singleton, sets.equals('event', done ? 'yes' : null))
              states.push({
                current,
                progress,
                key: key(current, n, owned),
                singleton,
                next: result && key(result.current, result.orbs, Boolean(result.clears & 2n)),
              })
            }
      }
    for (const post of states) {
      const pre = sets.backward('end', post.singleton).get('step') ?? 0
      for (const state of states)
        assert.equal(sets.matches(pre, state.progress, state.current), state.next === post.key)
    }
  }
})

test('a resume needs one run through both sides of a diamond', () => {
  const gate = (value: string): Gate => ({ kind: 'history', key: 'X', accepts: [value] })
  const graph = fixture([
    { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    ...['A', 'B'].map((id): PlannerNode => ({ id, section: 0, pick: ['X', id], edges: [{ to: 'join' }] })),
    { id: 'join', section: 0, edges: [{ to: 'start', gates: [gate('A')] }] },
    { id: 'start', section: 0, edges: [{ to: 'end', gates: [gate('B')] }] },
    { id: 'end', section: 0, edges: [] },
  ])
  const game = createPathPlanner(graph)
  assert.equal(game.plan('end', []).status, 'unavailable')
  for (const current of [{}, { X: 'A' }, { X: 'B' }, { X: null }] as History[]) {
    assert.equal(game.resume('end', [], { start: 'start', current }).status, 'unavailable')
  }
  graph.nodes[4].edges[0].gates = [gate('A')]
  assert.equal(createPathPlanner(graph).resume('end', [], { start: 'start', current: { X: 'A' } }).status, 'reachable')
})

test('reversing ranking preserves feasibility across all targets and starting states', () => {
  const nodes = new Map(data.nodes.map((node) => [node.id, node]))
  const parents = new Map<string, string[]>()
  for (const node of data.nodes)
    for (const { to } of node.edges) {
      if (!parents.has(to)) parents.set(to, [])
      parents.get(to)!.push(node.id)
    }
  const reversed = createPathPlanner(data, 'reverse')
  let changed = 0
  for (const { id } of data.targets) {
    const { progress, school } = prerequisites(id)
    // At every possible starting card the same declarations must survive
    // by identity. This checks the entire guarded relation for every valuation,
    // including states that no sampled root playthrough visits.
    const order = new Map([[id, 0]])
    for (const child of order.keys())
      for (const parent of parents.get(child) ?? []) {
        if (!order.has(parent)) order.set(parent, order.size)
      }
    const after = planner.sectionOf(id) === 'after-story'
    const forward = rankChoices(nodes, order, after, 'normal', data.preferences.preferred)
    const backward = rankChoices(nodes, order, after, 'reverse', data.preferences.preferred)
    for (const node of data.nodes) {
      const a = forward.get(node.id) ?? node.edges
      const b = backward.get(node.id) ?? node.edges
      assert.equal(a.length, node.edges.length)
      assert.equal(b.length, a.length)
      for (const edge of node.edges) assert.ok(a.includes(edge) && b.includes(edge))
      if (node.menu && order.has(node.id)) a.forEach((edge, i) => assert.equal(edge, b[b.length - i - 1]))
    }
    const normal = planner.plan(id, progress, { school })
    const other = reversed.plan(id, progress, { school })
    assert.equal(other.path.length > 0, normal.path.length > 0, id)
    if (normal.path.join() !== other.path.join()) changed++
    const cut = Math.floor(normal.path.length / 2)
    const current: Record<string, string | null> = {}
    for (const at of normal.path.slice(0, cut)) {
      const node = nodes.get(at)!
      if (node.pick) current[node.pick[0]] = node.pick[1]
      if (node.seen) current[node.id] = node.id
    }
    const midway = { start: normal.path[cut], school, current }
    assert.equal(reversed.resume(id, progress, midway).status, planner.resume(id, progress, midway).status, id)
    for (const state of [[], unlocked, setOrbCount(unlocked, MAX_ORBS), progress]) {
      for (const history of [{}, { school, start: normal.path[1] }]) {
        const feasible = (game: typeof planner) =>
          ['conditional', 'reachable'].includes(game.resume(id, state, history).status)
        assert.equal(feasible(reversed), feasible(planner), id + ' from ' + history.start)
      }
    }
  }
  assert.ok(changed > 0)
})

test('unresolved predicates remain conditional and a relaxed blocker never produces a path', () => {
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'end', unresolved: true }] },
    { id: 'end', section: 0, edges: [] },
  ])
  const conditional = createPathPlanner(graph).plan('end', [])
  assert.equal(conditional.status, 'conditional')
  assert.equal(conditional.conditions[0].branch, 'end')
  graph.nodes[0].gates = [{ kind: 'clear', flag: 1, matches: true }]
  const blocked = createPathPlanner(graph).plan('end', [])
  assert.equal(blocked.status, 'blocked')
  assert.deepEqual(blocked.path, [])
})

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
  for (const collide of [false, true]) {
    const changed = loadGuide((file) => {
      const raw = readGuideJson(file)
      if (file === 'menus.json') (raw as typeof guide.menuTable).bindings.reverse()
      if (file.startsWith('sections/')) (raw as NeutralSection).clearAwards?.reverse()
      if (file.startsWith('locales/en/sections/')) {
        const { values } = raw as { values: Record<string, string> }
        for (const [key, value] of Object.entries(values))
          if (key.endsWith('.text'))
            values[key] = collide ? 'same' : value === 'Yes' ? 'No' : value === 'No' ? 'Yes' : value
      }
      return raw
    })
    const regenerated = generatePlanner(changed)
    assert.equal(JSON.stringify(regenerated), JSON.stringify(data))
    assert.deepEqual(
      partition(regenerated, (id) => changed.buildNodeIndex('en')[id]?.text ?? id),
      expected,
    )
  }
})

test('additional menu guards distinguish occurrences and live choice negation uses the question domain', () => {
  function occurrence(taken: boolean) {
    const input = loadGuide((file) => {
      const raw = readGuideJson(file)
      if (file === 'menus.json') {
        const table = raw as typeof guide.menuTable
        const pair = table.bindings.filter((b) => b.scriptMenuId === '1417:75' && b.role === 'live-choice')
        for (const [i, b] of pair.entries()) {
          b.scope = pair[0].scope
          b.additionalScope = [{ scene: 'seen0417.ss', line: 1, taken: i === 0 || taken }]
        }
      }
      return raw
    })
    const { graph } = generateGraph(input)
    return ['apr17_0440', 'apr17_0530'].map((id) => graph.nodes.find((n) => n.id === id)!.pick![0])
  }
  assert.deepEqual(occurrence(true), ['apr17_0420', 'apr17_0420'])
  assert.deepEqual(occurrence(false), ['apr17_0420', 'apr17_0510'])
  assert.ok(!data.nodes.find((n) => n.id === 'apr24_0400')!.seen)
  const skipped = (graph: PlannerGraph) =>
    graph.nodes.find((n) => n.id === 'gunfight_0430')!.edges.find((e) => e.to === 'gunfight_0460')!.gates
  assert.deepEqual(data.nodes.find((n) => n.id === 'gunfight_0440')!.gates, [
    { kind: 'history', key: 'apr24_0380', accepts: ['apr24_0400'], school: undefined },
  ])
  assert.deepEqual(skipped(data), [{ kind: 'history', key: 'apr24_0380', accepts: [null], school: undefined }])

  // Negating one answer also accepts the other answer, unlike an absent-only branch.
  const input = loadGuide((file) => {
    const raw = readGuideJson(file)
    if (file === 'sections/gunfight.json') {
      const { nodes } = raw as NeutralSection
      nodes.find((n) => n.id === 'gunfight_0430')!.conditionRef!.nodeId = 'apr24_0400'
      delete nodes.find((n) => n.id === 'gunfight_0460')!.skippedOnly
    }
    return raw
  })
  assert.deepEqual(skipped(generateGraph(input).graph), [
    { kind: 'history', key: 'apr24_0380', accepts: ['apr24_0390', null], school: undefined },
  ])
})

test('a dropped Library guard contradicts the two-option Steam occurrence', () => {
  const menu = 'apr18_0290'
  const occurrence = guide.menuTable.bindings.find((b) => b.scriptMenuId === '0418:389')!
  const combo = planner.plan('tomoyo_0520', [plannerClearKey(15)])
  const prefix = combo.path.slice(0, combo.choices.find((step) => step.menu === menu)!.visit)
  const current = Object.fromEntries(
    prefix.flatMap((id) => {
      const pick = data.nodes.find((n) => n.id === id)!.pick
      return pick ? [pick] : []
    }),
  )
  function check(graph: PlannerGraph) {
    const { guards, matches } = historySets(graph)
    const visible = graph.nodes.find((n) => n.id === menu)!.edges.filter((e) => matches(guards(e.gates), [], current))
    assert.deepEqual([...new Set(visible.map((e) => e.to))].sort(), occurrence.choiceNodes)
  }
  check(data)
  const changed = structuredClone(data)
  delete changed.nodes.find((n) => n.id === menu)!.edges.find((e) => e.to === 'apr18_0300')!.gates
  assert.throws(() => check(changed))
})

test('a repeat award cannot justify crossing an orb threshold at a fork', () => {
  const graph = fixture([
    { section: 0, id: 'X', menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    { section: 0, id: 'A', pick: ['X', 'A'], edges: [{ to: 'end' }] },
    { section: 0, id: 'B', pick: ['X', 'B'], edges: [{ to: 'step' }] },
    { section: 0, id: 'step', award: { flag: 1, orbs: 1 }, edges: [{ to: 'other' }] },
    {
      section: 0,
      id: 'other',
      edges: [],
      gates: [{ kind: 'progress', matches: true, requirement: { kind: 'orbs', minimum: 11 } }],
    },
    { section: 0, id: 'end', edges: [] },
  ])
  graph.targets.push({ id: 'other', kind: 'good' })
  const sets = historySets(graph)
  const wins = sets.analyze('X', 'B', 'other', []).success
  assert.ok(sets.matches(wins, setOrbCount([], 10)))
  assert.ok(!sets.matches(wins, setOrbCount([plannerClearKey(1)], 10)))
  const forks = verifyForks(graph, [
    {
      menu: 'X',
      section: 'school',
      scope: 'in-route',
      arms: [
        { choice: 'A', targets: ['end'], paths: {} },
        { choice: 'B', targets: ['other'], paths: {} },
      ],
    },
  ])
  assert.deepEqual(forks.A.end, [])
})

function checkAwards(graph: PlannerGraph) {
  const parents = (id: string) => graph.nodes.filter((n) => n.edges.some((e) => e.to === id))
  for (const card of graph.nodes) {
    if (!card.award) continue
    const { flag, orbs } = card.award
    if (!orbs) {
      // Ending clears are idempotent writes, never first-only entrances.
      assert.ok(!card.gates?.some((g) => g.kind === 'clear' && g.flag === flag), card.id)
      continue
    }
    assert.ok(
      card.gates?.some((g) => g.kind === 'clear' && g.flag === flag && !g.matches),
      card.id,
    )
    for (const parent of parents(card.id)) {
      const bypass = parent.edges.find(
        (e) => e.to !== card.id && e.gates?.some((g) => g.kind === 'clear' && g.flag === flag && g.matches),
      )
      if (bypass) {
        assert.deepEqual(bypass.gates, [{ kind: 'clear', flag, matches: true }], card.id)
        assert.ok(
          card.edges.some((e) => e.to === bypass.to),
          card.id,
        )
        continue
      }
      const forks = parents(parent.id)
      assert.ok(forks.length, card.id)
      for (const fork of forks) {
        assert.ok(
          fork.edges.some(
            (e) => e.to === parent.id && e.gates?.some((g) => g.kind === 'clear' && g.flag === flag && !g.matches),
          ),
          card.id,
        )
        assert.ok(
          fork.edges.some(
            (e) =>
              e.to !== parent.id &&
              e.gates?.length === 1 &&
              e.gates[0].kind === 'clear' &&
              e.gates[0].flag === flag &&
              e.gates[0].matches,
          ),
          card.id,
        )
      }
    }
  }
}

test('every persistent award has an owned continuation independent of other flags', () => {
  checkAwards(data)
  for (const misae of [false, true])
    for (const owned of [false, true])
      for (const tomoyo of [false, true]) {
        const progress = [misae && 13, owned && 31, tomoyo && 3].flatMap((f) => (f ? [plannerClearKey(f)] : []))
        const plan = planner.plan('tomoyo_0950', progress, { start: 'tomoyo_0880' })
        assert.equal(plan.path.at(-1), 'tomoyo_0950')
        assert.equal(plan.path.includes('tomoyo_0930'), misae && !owned)
        assert.equal(plan.path.includes('tomoyo_0940'), !tomoyo)
      }
})

test('Kyou recovery respects earlier answers even when an intervening menu was not recorded', () => {
  const start = 'apr16_0410',
    target = 'fujibayashi_0680'
  const current = { apr15_0020: 'apr15_0040' }
  const gate = { kind: 'history' as const, key: 'apr16_0080', accepts: ['apr16_0090'] }
  assert.ok(planner.canSkipHistory(gate, start, [], { current }))
  assert.ok(!planner.canSkipHistory(gate, start, [], { current: { apr15_0020: 'apr15_0030' } }))
  assert.ok(!planner.canRecordHistory(gate, 'apr16_0090', start, [], { current }))
  for (const answers of [
    current,
    { ...current, apr16_0080: null },
    { ...current, apr15_0140: 'apr15_0150', apr16_0080: 'apr16_0090' },
  ]) {
    const history = { start, current: answers }
    const plan = planner.plan(target, [], history)
    assert.equal(plan.status, 'unavailable')
    assert.deepEqual(plan.choices, [])
    assert.deepEqual(planner.rewind(target, [], history)?.accepts, ['apr15_0030'])
  }
})

test('public menus across days reject mutually exclusive earlier answers', () => {
  const menus = data.nodes.filter(
    (n) =>
      n.menu &&
      data.sections[n.section].startsWith('public/') &&
      n.section > data.nodes.find((x) => x.id === 'apr16_0080')!.section,
  )
  const game = createPathPlanner({ ...data, targets: menus.map((n) => ({ id: n.id, kind: 'event' })) })
  const current = { apr15_0020: 'apr15_0040', apr16_0080: 'apr16_0090' }
  assert.ok(new Set(menus.map((n) => n.section)).size >= 9)
  for (const { id } of menus) {
    assert.equal(game.resume(id, [], { start: id, current }).status, 'unavailable', id)
  }
})

test('late targets prefer the stable bread choice and only consequential decisions', () => {
  for (const id of ['after_story_1860', 'after_story_1760']) {
    for (const n of [8, 9, 10]) {
      const plan = planner.plan(id, setOrbCount(unlocked, n))
      assert.ok(plan.path.includes('after_story_0440'))
      assert.deepEqual(
        plan.choices.filter(isKeyChoice).map((c) => c.choice),
        ['after_story_0810', 'after_story_0840'],
      )
    }
    const full = setOrbCount(unlocked, 13)
    const blocked = planner.plan(id, full)
    assert.equal(blocked.status, 'blocked')
    assert.deepEqual(blocked.path, [])
    assert.deepEqual(blocked.missing, [{ kind: 'clear', flag: 43, matches: true }])
    assert.equal(planner.plan(id, [...full, 'clear:43']).status, 'reachable')
  }
})

test('regeneration rejects a reversed first-award guard and incompatible hidden prefix', () => {
  const changed = loadGuide()
  const condition = changed.sections.get('tomoyo')!.nodes.find((n) => n.id === 'tomoyo_0931')!
  assert.ok(condition.kind === 'condition' && condition.persistentGuard?.kind === 'flag')
  delete condition.persistentGuard.absent
  assert.throws(() => generatePlanner(changed), /Missing save-point path for tomoyo_0940/)

  const regenerated = generatePlanner()
  // The start requires continuing the courtyard conversation. Neither
  // that answer nor the intervening concern menu was supplied by the player.
  const id = 'apr16_0420'
  for (const answer of ['apr15_0150', 'apr15_0160']) {
    const gate: Gate = { kind: 'history', key: 'apr15_0140', accepts: [answer] }
    const engine = createPathPlanner({ ...regenerated, targets: [{ id, kind: 'event', routes: [[gate]] }] })
    const history = { start: 'apr16_0410' }
    const expected = answer === 'apr15_0150' ? 'unavailable' : 'blocked'
    assert.equal(engine.plan(id, [], history).status, expected)
    assert.equal(engine.resume(id, [], history).status, expected)
  }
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
    }
  }
})

test('planner regeneration follows the checked unlock snapshot in both orders', () => {
  const original = [1, 2, 3, 4, 5, 6, 9, 12, 13, 15, 30, 31]
  const modified = [1, 3, 4, 5, 6, 9, 12, 13, 15, 30, 31]
  function compile(change: boolean) {
    const input = change
      ? loadGuide((file) => {
          if (file === 'planner-preferences.json')
            return { ...guide.preferences, schoolOrder: guide.preferences.schoolOrder.filter((flag) => flag !== 2) }
          if (file !== 'save-bindings.json') return readGuideJson(file)
          const saves = readGuideJson(file) as typeof guide.saves
          const clear = saves.clears.find((c) => c.flag === 2)!
          assert.ok('unlock' in clear)
          delete clear.unlock
          return saves
        })
      : loadGuide()
    const expected = change ? modified : original
    assert.deepEqual(
      input.saves.clears.flatMap((c) => ('unlock' in c && c.unlock ? [c.flag] : [])),
      expected,
    )
    for (const graph of [generateGraph(input).graph, generatePlanner(input)]) {
      const root = graph.nodes.find((n) => n.id === graph.roots.after)!
      assert.deepEqual(
        root.gates,
        expected.map((flag) => ({ kind: 'clear', flag, matches: true })),
      )
      assert.equal(createPathPlanner(graph).requirements(modified.map(plannerClearKey)).locked, change ? undefined : 11)
    }
  }
  for (const change of [false, true, false, true, false]) compile(change)
})

test('school transfer analysis and fallback use the same checked ending', () => {
  const changed = loadGuide((file) => {
    if (file !== 'save-bindings.json') return readGuideJson(file)
    const saves = readGuideJson(file) as typeof guide.saves
    saves.school.requires = 2
    return saves
  })
  const gate = { kind: 'history', school: true, key: 'nagisa_1780', accepts: ['nagisa_1790'] } as const
  for (const input of [changed, guide]) {
    const { graph } = generateGraph(input)
    const sets = historySets(graph)
    const expected = input === guide
    assert.equal(sets.reachable(graph.roots.after, sets.equals(gate.key, gate.accepts[0])), expected)
    for (const transfers of [undefined, sets.schoolTransfers()]) {
      const game = createPathPlanner({ ...graph, transfers })
      assert.equal(
        game.canRecordHistory({ ...gate, accepts: [...gate.accepts] }, gate.accepts[0], undefined, []),
        expected,
      )
    }
  }
})

test('replay, orb, spend and event targets follow a replacement catalog', () => {
  const input = loadGuide((file) => {
    if (file === 'save-bindings.json') {
      const saves = readGuideJson(file) as typeof guide.saves
      saves.clears.find((c) => c.flag === 43)!.flag = 44
      saves.clears.find((c) => c.flag === 33)!.flag = 34
      saves.clears.find((c) => c.kind === 'spend')!.enables = [34]
      saves.events.find((e) => e.key === 'Master')!.key = 'changed'
      return saves
    }
    if (file === 'sections/after-story.json' || file === 'sections/fuuko.json') {
      const section = readGuideJson(file) as import('@clannad/core/node-schema').StoredSection
      for (const award of section.clearAwards ?? []) if (award.flag === 33) award.flag = 34
      for (const node of section.nodes) {
        const guard = node.persistentGuard
        if (guard?.kind === 'flag' && guard.flag === 43) guard.flag = 44
        if (guard?.kind === 'flag' && guard.flag === 33) guard.flag = 34
        if (node.progressRequirement?.kind === 'event') node.progressRequirement.key = 'changed'
      }
      return section
    }
    return readGuideJson(file)
  })
  const compiled = generatePlanner(input)
  assert.equal(compiled.replayClear, 44)
  assert.ok(compiled.savePoints.some((p) => p.menu === 'after_story_1680' && p.replay))
  assert.equal(compiled.targets.find((t) => t.id === 'fuuko_0850')?.eventKey, 'changed')
  assert.equal(compiled.targets.find((t) => t.id === 'after_story_1830')?.flag, 34)
  const game = createPathPlanner(compiled)
  assert.equal(game.wishForFuko(['clear:34']), undefined)
  assert.equal(game.wishForFuko(['clear:33', 'clear:10'])?.id, 'nagisa_1330')
})

test('negated flag guards preserve both VM destinations', () => {
  for (const [id, flag, yes, no] of [
    ['tomoyo_0900', 13, 'tomoyo_0910', 'tomoyo_0920'],
    ['tomoyo_0921', 31, 'tomoyo_0923', 'tomoyo_0922'],
    ['tomoyo_0931', 3, 'tomoyo_0933', 'tomoyo_0932'],
    ['after_story_1770', 32, 'after_story_1780', 'after_story_1790'],
  ] as const) {
    const edges = data.nodes.find((n) => n.id === id)!.edges
    for (const to of [yes, no])
      assert.deepEqual(edges.find((e) => e.to === to)?.gates, [{ kind: 'clear', flag, matches: to === yes }])
  }
})

// Mutate the actual implementation in memory. No production switches for
// intentionally unsound caching policies are shipped to the browser.
const sourceURL = new URL(import.meta.resolve('@clannad/core/path-planner'))
const solverSource = readFileSync(sourceURL, 'utf8')
async function variant(...edits: [string | RegExp, string][]): Promise<typeof createPathPlanner> {
  let source = solverSource
  for (const [from, to] of edits) {
    assert.equal(source.split(from).length, 2, String(from))
    source = source.replace(from, to)
  }
  const js = stripTypeScriptTypes(source).replace(
    /from '(\.\/[^']+)'/g,
    (_, file) => "from '" + new URL(file, sourceURL).href + "'",
  )
  const code = js + '\nexport let unreachable; export function configure(fn) { unreachable = fn }'
  const module = await import('data:text/javascript;base64,' + Buffer.from(code).toString('base64'))
  if (js.includes('unreachable(')) module.configure(unreachableFactory())
  return module.createPathPlanner
}

const withoutPruning: [string, string] = ['if (forbidden?.has(id)) return', 'return new Map()']
const uncached = await variant(
  withoutPruning,
  ['if (budget >= 0 && base)', 'if (false)'],
  ['school ? undefined : remember', 'undefined'],
)
const accepts = (key: string, ...values: string[]) => ({ kind: 'history' as const, key, accepts: values })
const decoy: PlannerNode = {
  id: 'locked',
  section: 0,
  gates: [{ kind: 'clear', flag: 1, matches: true }],
  edges: [{ to: 'end' }],
}
const endNode: PlannerNode = { id: 'end', section: 0, edges: [] }

test('a recovery witness reaches the resume node before applying its updates', () => {
  const y = accepts('Y', 'Y')
  const k = { kind: 'history' as const, key: 'K', accepts: [null] }
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'Y' }, { to: 'K' }] },
    { id: 'Y', section: 0, seen: true, edges: [{ to: 'K' }] },
    { id: 'K', section: 0, menu: true, seen: true, gates: [y, k], edges: [{ to: 'end' }] },
    endNode,
  ])
  const game = createPathPlanner(graph)
  const history = { start: 'K' }
  const plan = game.plan('end', [], history)
  assert.equal(plan.status, 'blocked')
  assert.deepEqual(plan.missing, [y, k])
  assert.equal(game.canSkipHistory(k, history.start, [], history), false)

  const [first, resume] = game.recoveryQuestions(plan, 'end', [], history)
  assert.deepEqual(first.options, ['Y'])
  assert.equal(resume.key, 'K')
  assert.equal(resume.skip, false)
  assert.deepEqual(resume.accepts, [])
  assert.deepEqual(resume.options, [])
  assert.deepEqual(resume, uncached(graph).recoveryQuestions(plan, 'end', [], history)[1])
})

async function counterexample(nodes: PlannerNode[], ...edits: [string, string][]) {
  const graph = fixture([...nodes, decoy, endNode])
  const oracle = uncached(graph).plan('end', [])
  assert.equal(oracle.status, 'reachable')
  assert.deepEqual(createPathPlanner(graph).plan('end', []), oracle)
  const broken = await variant(...edits)
  assert.notEqual(broken(graph).plan('end', []).status, oracle.status)
}

test('fault injection: stack-relative failure cannot close another entry into a cycle', async () => {
  await counterexample(
    [
      { id: 'X', section: 0, edges: [{ to: 'A' }, { to: 'B' }] },
      { id: 'A', section: 0, pick: ['X', 'A'], edges: [{ to: 'H' }] },
      { id: 'B', section: 0, pick: ['X', 'B'], edges: [{ to: 'J' }] },
      { id: 'H', section: 0, edges: [{ to: 'J' }, { to: 'end', gates: [accepts('X', 'B')] }, { to: 'locked' }] },
      { id: 'J', section: 0, edges: [{ to: 'H' }] },
    ],
    ['!result && frame.low >= frame.depth', '!result'],
  )
})

test('fault injection: a fresh option advances a loop that a repeat cannot', async () => {
  // Reproduce the old observation-only stack identity. With full answer
  // tracking, writing Y also advances the first entry through P.
  await counterexample(
    [
      { id: 'X', section: 0, edges: [{ to: 'prior' }, { to: 'H' }] },
      { id: 'prior', section: 0, pick: ['P', 'P'], edges: [{ to: 'H' }] },
      {
        id: 'H',
        section: 0,
        menu: true,
        edges: [
          { to: 'P' },
          { to: 'end', gates: [accepts('Y', 'win')] },
          { to: 'locked' },
          { to: 'dead', gates: [accepts('P', 'P')] },
        ],
      },
      { id: 'dead', section: 0, edges: [] },
      { id: 'P', section: 0, seen: true, pick: ['Y', 'win'], edges: [{ to: 'H' }] },
    ],
    ['if (cycleFacts.has(node.id)) retryMask', 'if (op.key === op.value) retryMask'],
    ['ancestor.reads |= progress', ''],
    ['frame.reads |= progress', ''],
  )
})

test('fault injection: failed sibling guards must contribute their reads', async () => {
  await counterexample(
    [
      { id: 'X', section: 0, edges: [{ to: 'A' }, { to: 'B' }] },
      { id: 'A', section: 0, pick: ['X', 'A'], edges: [{ to: 'H' }] },
      { id: 'B', section: 0, pick: ['X', 'B'], edges: [{ to: 'H' }] },
      { id: 'H', section: 0, edges: [{ to: 'end', gates: [accepts('X', 'B')] }, { to: 'locked' }] },
    ],
    ['if (active && !gate.school)', 'if (false)'],
  )
})

test('fault injection: exhaustion of a bypass probe proves neither outcome', async () => {
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'menu' }, { to: 'end' }] },
    { id: 'menu', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    { id: 'A', section: 0, pick: ['menu', 'A'], edges: [{ to: 'end' }] },
    { id: 'B', section: 0, pick: ['menu', 'B'], edges: [] },
    endNode,
  ])
  const probe = (make: typeof createPathPlanner) => make(graph).plan('end', []).choices[0].conditional
  assert.equal(probe(uncached), true)
  const limit: [string, string] = ['(start, initial, 500)', '(start, initial, 1)']
  const expected = probe(await variant(limit, ['if (budget >= 0 && base)', 'if (false)']))
  assert.equal(expected, 'unknown')
  assert.equal(probe(await variant(limit)), expected)
  for (const value of ['true', 'false']) {
    assert.notEqual(
      probe(await variant(limit, ["attempt.limited ? 'unknown'", 'attempt.limited ? ' + value])),
      expected,
    )
  }
})

// A cache hit costs one step. Replay its entire subtree without memoization,
// charging that same one step so 500/12000-step probes have identical clocks.
// The replay result replaces the lookup result, including an unexpected win.
// For large School Life subtrees use the independent least fixed point to
// rule out dead prefixes before descending through exponentially many paths.
function unreachableFactory() {
  const graph = {
    ...data,
    nodes: data.nodes.map((node) => ({
      ...node,
      edges: node.edges.map((edge) => ({ ...edge, unresolved: false })),
    })),
  }
  const whole = historyDiagram(graph)
  let last: string | undefined
  let wins: Map<string, number>
  let contains = whole.contains
  return (
    target: string,
    skip: string | undefined,
    id: string,
    state: State,
    events: Set<string>,
    routes: Gate[][] | undefined,
    forbidden: Set<string> | undefined,
  ) => {
    const key = JSON.stringify([target, skip, routes, forbidden && [...forbidden]])
    if (last !== key) {
      // A resume joins before entry, so the terminal does not run the
      // resume card's guards or writes. Preserve the original domains.
      const diagram = forbidden
        ? historyDiagram({
            ...data,
            nodes: [
              ...data.nodes.map((node) => ({
                ...node,
                edges: node.edges
                  .filter((edge) => !forbidden.has(edge.to))
                  .map((edge) => (edge.to === target ? { ...edge, to: 'join' } : edge)),
              })),
              { id: 'join', section: 0, edges: [] },
            ],
          })
        : whole
      const { guards, or, backward } = diagram
      contains = diagram.contains
      wins = backward(forbidden ? 'join' : target, routes?.map(guards).reduce(or, 0) ?? 1, skip, true)
      last = key
    }
    return !contains(wins.get(id) ?? 0, (name) =>
      name === 'orbs'
        ? String(state.orbs)
        : name.startsWith('clear:')
          ? state.clears & flagBit(Number(name.slice(6)))
            ? 'yes'
            : null
          : events.has(name)
            ? 'yes'
            : (state.current[name] ?? null),
    )
  }
}

test('cached plans and recovery agree with uncached replay across the corpus and resumes', async (t) => {
  const reference = await variant(
    [
      'let budget = Infinity',
      `
      let budget = Infinity, replaying = false, work = 0
      function uncachedVisit(id, previous) {
        const remaining = budget
        replaying = true
        budget = Infinity
        const verified = solve(id, previous)
        budget = remaining
        replaying = false
        return verified
      }`,
    ],
    [
      'const result = explore(id, previous, frame)',
      `
      if (replaying && ++work > 1000 && id !== targetId && knownStart && !after && mode === 'strict' &&
          unreachable(targetId, skip, id, previous, keys, routes, forbidden)) {
        active = parent
        return
      }
      const result = explore(id, previous, frame)`,
    ],
    ['const base = (reverse', 'const base = !replaying && (reverse'],
    [/frame\.reads \|= mask\s+return/, 'frame.reads |= mask; return uncachedVisit(id, previous)'],
    ['return prepend(cached, state, missing)', 'return uncachedVisit(id, previous)'],
    ['const workspace: Workspace = new Map()', 'const workspace = undefined'],
    ['school ? undefined : remember', 'undefined'],
  )
  // Independent feasibility has no bounded overlay probes. Their step
  // counts depend on pruning, so compare the full overlay separately above.
  const exhaustive = await variant(
    withoutPruning,
    // Expose the exact join's persistent equality to the backward oracle.
    [
      'const required = recordedGates(current)',
      `
      const required = recordedGates(current)
      required.push({kind:'progress', matches:true, requirement:{kind:'orbs', exact:initial.orbs}})
      for (const flag of Object.keys(data.clears).map(Number)) {
        required.push({kind:'clear', flag, matches:Boolean(initial.clears & flagBit(flag))})
      }`,
    ],
    ['if (!first) {', "if (!first && knownStart) return blank('unavailable'); if (!first) {"],
    ['if (budget >= 0 && base)', 'if (false)'],
    [
      'const result = explore(id, previous, frame)',
      `
      if (id !== targetId && knownStart && !after && mode === 'strict' &&
          unreachable(targetId, skip, id, previous, keys, routes, forbidden)) {
        active = parent
        return
      }
      const result = explore(id, previous, frame)`,
    ],
  )
  const independent = exhaustive(data)
  let comparisons = 0
  const oracle = reference(data)
  function compare(id: string, progress: string[], history: RunHistory = {}) {
    const actual = planner.plan(id, progress, history)
    comparisons++
    const expected = oracle.plan(id, progress, history)
    const context = JSON.stringify({ id, progress, history })
    assert.deepEqual(actual, expected, context)
    const check = independent.resume(id, progress, history)
    if (history.start) assert.deepEqual(check, planner.resume(id, progress, history), context)
    else {
      const success = (status: string) => ['reachable', 'conditional'].includes(status)
      assert.equal(success(check.status), success(actual.status), context)
    }
    assert.deepEqual(
      planner.recoveryQuestions(actual, id, progress, history),
      oracle.recoveryQuestions(expected, id, progress, history),
      context,
    )
  }
  const full = setOrbCount(PLANNER_CLEAR_FLAGS.map(plannerClearKey), MAX_ORBS)
  for (const { id } of data.targets) for (const progress of [[], full]) compare(id, progress)
  const start = 'nagisa_1630'
  const current = { nagisa_0110: 'nagisa_0130', nagisa_0520: null }
  const trial = { ...current, nagisa_0600: null }
  const conditional = { ...trial, nagisa_0050: 'nagisa_0070' }
  const complete = { ...trial, nagisa_0930: 'nagisa_0930', nagisa_1130: 'nagisa_1150' }
  const retry = {
    ...data,
    targets: [{ id: 'nagisa_2010', kind: 'good' as const, routes: [[accepts('nagisa_1010', 'nagisa_1020')]] }],
  }
  const loop = createPathPlanner(retry).plan('nagisa_2010', [])
  assert.equal(loop.path.filter((id) => id === 'nagisa_0300').length, 4)
  assert.deepEqual(loop, reference(retry).plan('nagisa_2010', []))
  compare('nagisa_1700', [], { start })
  for (const answers of [current, trial, conditional, { ...conditional, apr20_0210: 'apr20_0230' }, complete]) {
    compare('nagisa_1710', [], { start, current: answers })
  }
  const blocked = planner.plan('nagisa_1710', [], { start, current: trial })
  assert.equal(blocked.status, 'blocked')
  assert.deepEqual(
    blocked.missing.map((g) => g.kind === 'history' && g.key),
    ['nagisa_0930', 'nagisa_1130'],
  )
  assert.equal(planner.plan('nagisa_1710', [], { start, current: complete }).status, 'reachable')
  for (const answers of [conditional, { ...conditional, apr20_0210: 'apr20_0230' }]) {
    assert.equal(planner.canSkipHistory(accepts('nagisa_0930'), start, [], { start, current: answers }), false)
  }
  compare('fuuko_1700', [], { start: 'fuuko_0850' })
  for (const answer of [null, 'fuuko_0190']) {
    compare('fuuko_1700', [], { start: 'fuuko_0490', current: { fuuko_0190: answer } })
  }
  for (const school of [{}, { apr20_0210: 'apr20_0220' }, { apr20_0210: null }] as History[]) {
    compare('after_story_0970', setOrbCount(unlocked, 8), { start: 'after_story_0430', school })
  }
  t.diagnostic(JSON.stringify({ comparisons }))
})

test('a retry can establish an observation before its final answer', () => {
  const trace = ['X', 'H', 'P', 'N', 'H', 'Q', 'end']
  for (const visit of [true, false]) {
    const graph = fixture([
      { id: 'X', section: 0, edges: [{ to: 'H' }] },
      { id: 'H', section: 0, menu: true, edges: [{ to: 'P' }, { to: 'Q' }] },
      { id: 'P', section: 0, pick: ['H', 'P'], edges: [{ to: visit ? 'N' : 'H' }] },
      { id: 'N', section: 0, seen: true, edges: [{ to: 'H' }] },
      { id: 'Q', section: 0, pick: ['H', 'Q'], edges: [{ to: 'end', gates: [accepts('N', 'N')] }] },
      endNode,
    ])
    graph.questions = { H: ['P', 'Q'] }
    // Enumerate the finite state space directly, independent of forward() and the solver.
    const pending = [{ path: ['X'], answer: '', observed: false }]
    const seen = new Set<string>()
    let witness
    for (const { path, answer, observed } of pending) {
      const node = graph.nodes.find((n) => n.id === path.at(-1))!
      const state = JSON.stringify([node.id, answer, observed])
      if (seen.has(state)) continue
      seen.add(state)
      if (node === endNode) witness = path
      for (const edge of node.edges) {
        if (edge.to === 'end' && !observed) continue
        pending.push({ path: [...path, edge.to], answer: node.pick?.[1] ?? answer, observed: observed || !!node.seen })
      }
    }
    assert.deepEqual(witness, visit ? trace : undefined)
    const diagram = historyDiagram(graph)
    assert.equal(diagram.matches(diagram.backward('end', 1).get('X') ?? 0, []), visit)
    for (const make of [createPathPlanner, uncached]) {
      const result = make(graph).plan('end', [])
      assert.equal(result.status, visit ? 'reachable' : 'unavailable')
      assert.deepEqual(result.path, witness ?? [])
    }
  }
})

test('a retry can change an ordinary answer without any seen observation', () => {
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'H' }] },
    { id: 'H', section: 0, menu: true, edges: [{ to: 'P' }, { to: 'Q', gates: [accepts('H', 'P')] }] },
    { id: 'P', section: 0, pick: ['H', 'P'], edges: [{ to: 'H' }] },
    { id: 'Q', section: 0, pick: ['H', 'Q'], edges: [{ to: 'end' }] },
    endNode,
  ])
  graph.questions = { H: ['P', 'Q'] }
  const diagram = historyDiagram(graph)
  assert.ok(diagram.matches(diagram.backward('end', 1).get('X')!, []))
  for (const make of [createPathPlanner, uncached]) {
    assert.deepEqual(make(graph).plan('end', []).path, ['X', 'H', 'P', 'H', 'Q', 'end'])
  }
})

test('shared questions rewind at their route occurrence and preserve earlier choices', () => {
  const start = 'kappei_0180'
  const prefix = { apr24_0660: 'apr24_0670', kappei_0050: 'kappei_0060' }
  const site = planner.activeSite('apr25_0210', start)
  assert.equal(site, 'kappei_0120')
  assert.equal(
    planner.rewind('kappei_0270', [], { start, current: { ...prefix, apr25_0210: null } })?.key,
    'apr25_0210',
  )
  const current = { apr21_0310: 'apr21_0320', apr22_0760: 'apr22_0770', ...prefix, apr25_0210: 'apr25_0220' }
  const gate = planner.rewind('kappei_0270', [], { start, current })
  assert.equal(gate?.key, 'apr25_0210')
  assert.deepEqual(gate.accepts, ['apr25_0230', 'apr25_0240', 'apr25_0250'])
  assert.deepEqual(
    gate.accepts.map((id) => planner.siteChoice(site, id!)),
    ['kappei_0140', 'kappei_0150', 'kappei_0160'],
  )
  const gun = { start: 'gunfight_0660', current: { apr26_0230: null, gunfight_0630: 'gunfight_0650' } }
  const conflict = planner.rewind('gunfight_0760', [], gun)
  assert.equal(conflict?.key, 'apr26_0230')
  const menu = planner.activeSite(conflict.key, gun.start)
  assert.equal(menu, 'gunfight_0300')
  assert.deepEqual(
    conflict.accepts.map((id) => planner.siteChoice(menu, id!)),
    ['gunfight_0310', 'gunfight_0320'],
  )
})

test('all live sites forbid absence and recovery agrees with direct prefix checks', (t) => {
  const nodes = new Map(data.nodes.map((n) => [n.id, n]))
  const keys = new Set(Object.keys(data.questions))
  let menus = 0,
    blocked = 0,
    options = 0,
    skips = 0
  for (const node of data.nodes) {
    if (node.seen) keys.add(node.id)
    if (!node.menu) continue
    menus++
    const start = node.id
    const picks = node.edges.flatMap((e) => (nodes.get(e.to)!.pick ? [nodes.get(e.to)!.pick!] : []))
    const key = picks[0][0]
    assert.ok(
      picks.every((pick) => pick[0] === key),
      start,
    )
    assert.equal(planner.canSkipHistory(accepts(key), start, []), false, start)
    for (const edge of node.edges) {
      const option = nodes.get(edge.to)!
      if (option.pick) assert.equal(planner.siteChoice(start, option.pick[1]), option.id)
    }
    const progress = data.sections[node.section] === 'after-story' ? setOrbCount(unlocked, 8) : []
    const history = { start }
    // Exercise witness reuse even when the current targets do not read
    // this menu. A prior question can supply a witness ending at the site.
    const prior = Object.keys(data.questions).find((q) => q !== key && planner.canHaveHistory(q, start))
    const missing = [prior, key].flatMap((q) =>
      q
        ? [
            {
              kind: 'history' as const,
              key: q,
              accepts: [...data.questions[q], null],
            },
          ]
        : [],
    )
    const probes: [string, Pick<ReturnType<typeof planner.plan>, 'status' | 'missing'>][] = [
      [start, { status: 'blocked', missing }],
    ]
    const downstream = new Set([start])
    for (const id of downstream) for (const edge of nodes.get(id)!.edges) downstream.add(edge.to)
    const goal = data.targets.find((t) => downstream.has(t.id) && nodes.get(t.id)!.section === node.section)
    if (goal) probes.push([goal.id, planner.resume(goal.id, progress, history)])
    for (const [id, plan] of probes) {
      if (plan.status !== 'blocked' || !plan.missing.every((g) => g.kind === 'history')) continue
      if (id !== start) blocked++
      const questions = planner.recoveryQuestions(
        { ...plan, path: [], choices: [], conditions: [] },
        id,
        progress,
        history,
      )
      assert.equal(questions.length, plan.missing.length)
      for (const [index, gate] of plan.missing.entries()) {
        assert.equal(gate.kind, 'history')
        const question = questions[index]
        assert.equal(question.key, gate.key)
        const domain = data.questions[gate.key] ?? [gate.key]
        options += domain.length
        skips++
        assert.deepEqual(
          question.options,
          domain.filter((answer) => planner.canRecordHistory(gate, answer, start, progress, history)),
          start + ':' + gate.key,
        )
        assert.equal(question.skip, planner.canSkipHistory(gate, start, progress, history), start + ':' + gate.key)
      }
    }
  }
  for (const key of keys) {
    const parent = planner.observationParent(key)
    if (!parent) continue
    const card = nodes.get(parent)!
    assert.ok(!card.menu && !card.pick && card.edges.length > 1 && card.edges.some((e) => e.to === key), key)
  }
  assert.ok(blocked && options && skips)
  t.diagnostic(JSON.stringify({ menus, blocked, options, skips, keys: keys.size }))
})

test('rewind preserves strict causal predecessors across all sections', async (t) => {
  const nodes = new Map(data.nodes.map((n) => [n.id, n]))
  const traced = (
    await variant(['if (accepts.length) return { kind:', 'if (accepts.length) return { retained: trial.current, kind:'])
  )(data)
  const covered = new Set<string>()
  const descendants = (from: string) => {
    const seen = new Set([from])
    for (const id of seen) for (const edge of nodes.get(id)!.edges) seen.add(edge.to)
    return seen
  }
  let trials = 0,
    substitutions = 0
  for (const { id } of data.targets) {
    const progress = planner.sectionOf(id) === 'after-story' ? setOrbCount(unlocked, 8) : [plannerClearKey(20)]
    const sampler = covered.size ? planner : createPathPlanner(data, 'reverse')
    const { path } = sampler.plan(id, progress)
    const recorded = new Map<string, { site: string; answer: string }>()
    for (let i = 1; i < path.length - 1; i++) {
      const pick = nodes.get(path[i])!.pick
      const site = path[i - 1]
      if (!pick || !nodes.get(site)!.menu) continue
      const [last, answer] = pick
      const section = planner.sectionOf(site)
      const start = path[i + 1]
      const prior = [...recorded].filter(([, entry]) => !descendants(site).has(entry.site)).slice(-3)
      recorded.set(last, { site, answer })
      if (covered.has(section) || !prior.length || descendants(start).has(site)) continue
      const prefix = Object.fromEntries(prior.map(([key, entry]) => [key, entry.answer]))
      const check = (current: History) => planner.resume(id, progress, { start, current }).status
      if (check({ ...prefix, [last]: answer }) === 'unavailable') continue
      const single = { ...prefix, [last]: null }
      if (check(single) !== 'unavailable') continue
      const alternative = data.questions[last].find((value) => value !== answer)!
      const multi = { ...prefix, [prior.at(-1)![0]]: null, [last]: alternative }
      if (check(multi) !== 'unavailable') continue
      for (const current of [single, multi]) {
        const gate = traced.rewind(id, progress, { start, current })
        assert.ok(gate?.accepts.length, JSON.stringify({ id, start, current }))
        if (current === single) assert.equal(gate.key, last)
        const blamed = recorded.get(gate.key)!.site
        const upstream = Object.fromEntries(
          Object.entries(current).filter(([key]) => {
            const from = recorded.get(key)!.site
            return descendants(from).has(blamed) && !descendants(blamed).has(from)
          }),
        )
        assert.ok('retained' in gate)
        for (const [key, value] of Object.entries(upstream)) assert.equal((gate.retained as History)[key], value)
        if (current === single) assert.deepEqual(gate.retained, prefix)
        for (const value of gate.accepts) {
          assert.notEqual(
            check({ ...upstream, [gate.key]: value }),
            'unavailable',
            JSON.stringify({ id, start, current, gate, value }),
          )
          substitutions++
        }
        trials++
      }
      covered.add(section)
    }
    if (covered.size === data.sections.length) break
  }
  assert.deepEqual(covered, new Set(data.sections))
  assert.equal(covered.size, 24)
  t.diagnostic(JSON.stringify({ sections: covered.size, trials, substitutions }))
})
