import { historyLabel } from '../../packages/web/src/presentation.ts'
import type { History } from '@clannad/core/planner-transition'
import {
  activeSavePoints,
  activeSavePointsBySection,
  alternativeRecoveryForStep,
} from '../../packages/web/src/save-points.ts'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { historySets, verifyForks } from '../planner/generate-planner.ts'
import { syntheticGlobal } from './save-fixture.ts'
import { createPathPlanner, type RunHistory } from '@clannad/core/path-planner'
import type { Gate } from '@clannad/core/planner-types'
import { MAX_ORBS, describeSave, parseSaveBuffer, plannerClearKey, setOrbCount } from '@clannad/core/save'
import { guide } from './guide-fixture.ts'
import { data } from './planner-snapshot.ts'
import { planner, unlocked, prerequisites, fixture, withTarget } from './planner-fixture.ts'

test('both observation answers require a single compatible prefix', () => {
  const start = 'apr21_0371'
  const key = 'apr21_0030'
  const cases: [History, string | null][] = [
    [{ apr16_0410: 'apr16_0430' }, null],
    [{ apr16_0410: 'apr16_0420', apr18_0520: null }, key],
  ]
  for (const [current, answer] of cases) {
    const history = { start, current }
    const gate: Gate = { kind: 'history', key, accepts: [answer] }
    const result = planner.resume('sunohara_0560', [], history)
    assert.ok(!result.missing.some((g) => g.kind === 'history' && g.key === key))
    assert.deepEqual(result, planner.resume('sunohara_0560', [], { start, current: { ...current, [key]: answer } }))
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

test('save hints filter completed arms before grouping', () => {
  for (const locale of ['zh', 'en', 'ja'] as const) {
    const index = guide.buildNodeIndex(locale)
    const hints = (progress: string[]) =>
      activeSavePoints(
        data,
        (id) => progress.includes(id),
        (id) => index[id].text,
        (gate) => JSON.stringify(gate),
        String,
        planner.requirements(progress),
      )
    const active = hints([])
    const late = active.get('after_story_1680')!
    assert.ok(late.arms.some((arm) => arm.destinations.some((dest) => dest.id === 'after_story_1860')))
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
  const ushio = (points: typeof nine) =>
    points
      .get(menu)!
      .arms.flatMap((arm) => arm.destinations)
      .find((dest) => dest.id === 'after_story_1860')!
  assert.deepEqual(
    ushio(hints(full)).missing.map((label) => JSON.parse(label)),
    [{ kind: 'clear', flag: 43, matches: true }],
  )
  assert.deepEqual(ushio(repeat).missing, [])
  assert.deepEqual(ushio(nine).missing, [])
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
  assert.ok(!questions.some((g) => g.kind === 'history' && g.key === 'apr18_0550'))
  assert.ok(planner.canSkipHistory({ kind: 'history', key: 'apr18_0550', accepts: [null] }, start, []))
  const gate = questions.find((g) => g.kind === 'history' && g.key === 'apr15_0290')
  assert.ok(gate?.kind === 'history' && !planner.canSkipHistory(gate, start, []))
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

test('returning from Nagisa’s save point keeps all goals on the shared prefix', () => {
  const plan = planner.plan('nagisa_2010', [])
  assert.ok(plan.path.includes('nagisa_1810'))
  const points = activeSavePoints(
    data,
    () => false,
    (id) => id,
    JSON.stringify,
    String,
    plan,
  )
  const point = points.get('apr16_0410')!
  const alternatives = point.arms
    .find((arm) => arm.choice === 'apr16_0430')
    ?.destinations.map((destination) => destination.id)
  assert.ok(alternatives?.some((id) => id.startsWith('kappei_')))
  assert.ok(alternatives?.includes('misae_0140'))
  assert.ok(alternatives?.includes('tomoyo_0950'))
  const alternate = createPathPlanner({
    ...data,
    preferences: { ...data.preferences, preferred: [...data.preferences.preferred, 'apr15_0310'] },
  }).plan('nagisa_2010', [])
  assert.ok(alternate.path.includes('apr15_0310'))
  const step = alternate.choices.find((s) => s.menu === point.menu)!
  const other = alternativeRecoveryForStep(
    activeSavePoints(data, () => false, String, JSON.stringify, String, alternate),
    step,
  )
  assert.ok(other.length && !other.some((a) => a.destinations.some((d) => d.id === 'misae_0140')))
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

test('the full-orb fork offers only replay endings', () => {
  const menu = 'after_story_1680'
  const ids = ['after_story_1740', 'after_story_1860']
  assert.deepEqual(
    data.savePoints.find((p) => p.menu === menu)!.arms.flatMap((a) => a.targets),
    ids,
  )
  const progress = new Set(setOrbCount([...unlocked, plannerClearKey(43)], MAX_ORBS))
  const point = activeSavePoints(
    data,
    () => true,
    (id) => guide.buildNodeIndex('zh')[id].text,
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
  assert.match(point.arms[1].destinations[0].label, /汐/)
})

// Exercise local script truth tables, including counterfactual inputs
// that the complete game cannot produce. Supply an explicit fixture prefix
// that writes each input before entering the real script fragment.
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

test('replay retains the selected completed arm and filters other completed goals', () => {
  const plan = planner.plan('kappei_0270', ['clear:12'], {}, true)
  const points = activeSavePoints(
    data,
    (id) => id === 'kappei_0270' || id === 'misae_0140',
    String,
    JSON.stringify,
    String,
    { choices: plan.choices, replay: true },
  )
  const fork = points.get('apr16_0410')!
  assert.equal(fork.kind, 'reminder')
  assert.ok(points.returns.some((point) => point.menu === fork.menu))
  assert.ok(!fork.arms.some((arm) => arm.destinations.some((dest) => dest.id === 'misae_0140')))
})

test('browse requirements keep all reference save points while a collected plan has none', () => {
  const browse = activeSavePoints(data, () => false, String, JSON.stringify, String, planner.requirements([]))
  const collected = activeSavePoints(data, () => false, String, JSON.stringify, String, { choices: [] })
  assert.equal(browse.size, data.savePoints.length)
  assert.ok([...browse.values()].every((point) => point.kind === 'reference'))
  assert.equal(browse.returns.length, 0)
  assert.equal(collected.size, 0)
  assert.equal(collected.returns.length, 0)
})

test('resumed plans restore conditional save reminders from confirmed run history', () => {
  const menus = new Set<string>()
  const restored: string[] = []
  let hiddenWithoutCurrent = 0
  const destinations = (
    point: ReturnType<typeof activeSavePoints> extends ReadonlyMap<string, infer T> ? T | undefined : never,
  ) => (point ? point.arms.flatMap((arm) => arm.destinations.map((dest) => arm.choice + ':' + dest.id)).sort() : [])

  for (const target of data.targets) {
    const full = planner.plan(target.id, [], {})
    if (!full.choices.length) continue
    const unresumed = activeSavePoints(
      data,
      () => false,
      (id) => id,
      JSON.stringify,
      String,
      full,
    )
    for (const step of full.choices) {
      if (!step.fork?.alternatives.some((arm) => arm.conditional?.length)) continue
      const expected = unresumed.get(step.menu)
      if (!expected) continue
      const index = full.path.indexOf(step.menu)
      const current: Record<string, string | null> = Object.fromEntries(
        full.path.slice(0, index).flatMap((id) => {
          const pick = data.nodes.find((node) => node.id === id)?.pick
          return pick ? [pick] : []
        }),
      )
      for (const key of Object.keys(data.questions)) {
        if (planner.canHaveHistory(key, step.menu)) current[key] ??= null
      }
      const resumed = planner.plan(target.id, [], { start: step.menu, current })
      const withoutCurrent = activeSavePoints(
        data,
        () => false,
        (id) => id,
        JSON.stringify,
        String,
        resumed,
        false,
      )
      const withCurrent = activeSavePoints(
        data,
        () => false,
        (id) => id,
        JSON.stringify,
        String,
        { choices: resumed.choices, current },
        false,
      )
      if (JSON.stringify(destinations(expected)) === JSON.stringify(destinations(withoutCurrent.get(step.menu)))) {
        continue
      }
      menus.add(step.menu)
      if (!withoutCurrent.has(step.menu)) hiddenWithoutCurrent++
      restored.push(target.id + '@' + step.menu)
      assert.deepEqual(destinations(withCurrent.get(step.menu)), destinations(expected), target.id + '@' + step.menu)
    }
  }

  assert.deepEqual([...menus].sort(), ['apr16_0410', 'apr18_0580', 'apr20_0210', 'apr21_0080', 'apr24_0380'])
  assert.equal(restored.length, 15)
  assert.equal(hiddenWithoutCurrent, 8)
})

test('resumed plans exclude conditional destinations when prior history is missing, null or conflicting', () => {
  const full = planner.plan('nagisa_2010', [], {})
  const menu = 'apr16_0410'
  const index = full.path.indexOf(menu)
  const confirmed: Record<string, string | null> = Object.fromEntries(
    full.path.slice(0, index).flatMap((id) => {
      const pick = data.nodes.find((node) => node.id === id)?.pick
      return pick ? [pick] : []
    }),
  )
  for (const key of Object.keys(data.questions)) {
    if (planner.canHaveHistory(key, menu)) confirmed[key] ??= null
  }
  const project = (current: History) => {
    const resumed = planner.plan('nagisa_2010', [], { start: menu, current })
    return activeSavePoints(
      data,
      () => false,
      (id) => id,
      JSON.stringify,
      String,
      { choices: resumed.choices, current },
      false,
    )
      .get(menu)
      ?.arms.find((arm) => arm.choice === 'apr16_0430')
      ?.destinations.map((dest) => dest.id)
  }

  const complete = project(confirmed)
  assert.ok(complete?.includes('misae_0140'))
  assert.ok(complete?.includes('tomoyo_0950'))

  // Omitting, nulling, or contradicting apr15_0290 (misae_0140 prerequisite) excludes misae_0140.
  const { apr15_0290: _, ...omitted } = confirmed
  assert.ok(!project(omitted)?.includes('misae_0140'))
  assert.ok(!project({ ...confirmed, apr15_0290: null })?.includes('misae_0140'))
  assert.ok(!project({ ...confirmed, apr15_0290: 'apr15_0310' })?.includes('misae_0140'))

  // Omitting, nulling, or contradicting apr15_0200 (tomoyo_0950 prerequisite) excludes tomoyo_0950.
  const { apr15_0200: __, ...omittedTomoyo } = confirmed
  assert.ok(!project(omittedTomoyo)?.includes('tomoyo_0950'))
  assert.ok(!project({ ...confirmed, apr15_0200: null })?.includes('tomoyo_0950'))
  assert.ok(!project({ ...confirmed, apr15_0200: 'apr15_0220' })?.includes('tomoyo_0950'))
})

test('resumed plans fall back to saveChoices order for selected-arm reasons absent from visits', () => {
  const full = planner.plan('misae_0140', [], {})
  const menu = 'apr20_0210'
  const index = full.path.indexOf(menu)
  const current: Record<string, string | null> = Object.fromEntries(
    full.path.slice(0, index).flatMap((id) => {
      const pick = data.nodes.find((node) => node.id === id)?.pick
      return pick ? [pick] : []
    }),
  )
  for (const key of Object.keys(data.questions)) {
    if (planner.canHaveHistory(key, menu)) current[key] ??= null
  }
  const resumed = planner.plan('misae_0140', [], { start: menu, current })
  const point = activeSavePoints(
    data,
    () => false,
    (id) => id,
    JSON.stringify,
    String,
    { choices: resumed.choices, current },
    false,
  ).get(menu)!
  const selected = point.arms.find((arm) => arm.choice === 'apr20_0230')!.destinations[0]
  const path = data.savePoints.find((p) => p.menu === menu)!.arms.find((a) => a.choice === 'apr20_0230')!
    .paths.misae_0140
  const expectedIds = [...(path.example ?? path.prior)]
  for (const c of path.implied) if (!path.example?.includes(c)) expectedIds.push(c)
  expectedIds.sort((a, b) => data.saveChoices[a].order - data.saveChoices[b].order)
  assert.ok(expectedIds.length >= 2)
  assert.deepEqual(
    selected.prior.map((reason) => reason.alternatives[0][0][1]),
    expectedIds.map((id) => data.saveChoices[id].pick[1]),
  )
})
