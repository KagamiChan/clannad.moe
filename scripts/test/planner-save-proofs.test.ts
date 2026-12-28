import type { History } from '@clannad/core/planner-transition'
import { activeSavePoints, alternativeRecoveryForStep } from '../../packages/web/src/save-points.ts'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { verifyForks } from '../planner/generate-planner.ts'
import { createPathPlanner, type ChoiceStep } from '@clannad/core/path-planner'
import type { Gate } from '@clannad/core/planner-types'
import { plannerClearKey } from '@clannad/core/save'
import { data } from './planner-snapshot.ts'
import { planner, prerequisites, fixture, withTarget, sharedHistorySets, saveHints } from './planner-fixture.ts'

// Keep the old partial-history counterexamples as independent compiler
// checks. They must never become a browser query for every other goal.
const proof = sharedHistorySets()
function admits(menu: string, choice: string, id: string, current: History) {
  const { success, possible } = proof.analyze(menu, choice, id, prerequisites(id).progress)
  return possible(
    Object.entries(current).reduce((set, [key, value]) => proof.and(set, proof.equals(key, value)), success),
  )
}

test('save prerequisites allow omitted menus, alternate calls and later recovery', () => {
  const hints = saveHints()
  for (const menu of ['apr18_0580', 'apr24_0380']) {
    const yukine = hints
      .get(menu)!
      .arms.flatMap((a) => a.destinations)
      .find((d) => d.label === 'yukine')!
    assert.doesNotMatch(JSON.stringify(yukine.prior), /apr15_0270/)
  }
  const menu = 'apr24_0780'
  const hug = (points: typeof hints) => points.get(menu)!.arms.find((a) => a.choice === 'apr24_0800')!.destinations
  assert.doesNotMatch(JSON.stringify(hug(hints).find((d) => d.label === 'nagisa')!.prior), /apr23_1120/)
  const fuko = (points: typeof hints) => hug(points).find((d) => d.label === 'fuuko')
  assert.deepEqual(fuko(hints)!.outcome, ['apr23_0010 apr23_0940 / apr24_0010 apr24_0210'])
  const passed = { apr23_0930: 'apr23_0950' }
  assert.ok(admits(menu, 'apr24_0800', 'fuuko_1870', passed))
  assert.ok(admits(menu, 'apr24_0800', 'fuuko_1870', { ...passed, apr24_0200: 'apr24_0210' }))
  const missed = { ...passed, apr24_0200: 'apr24_0220' }
  assert.ok(!admits(menu, 'apr24_0800', 'fuuko_1870', missed))
  assert.ok(admits(menu, 'apr24_0790', 'fuuko_1700', missed))
})

test('resumed save reminders check conditional alternatives against the recorded prefix', () => {
  // Isolate prefix filtering with a single resumed visit and real destination prerequisites.
  function reminder(menu: string, choice: string, target: string, other: string, id: string) {
    const fork = { target, alternatives: [{ choice: other, targets: [id], conditional: [id] }] }
    const step: ChoiceStep = {
      menu,
      choice,
      fork,
      visit: 0,
      kind: 'critical',
      conditional: false,
      free: [],
      traps: [other],
      unresolvedAlternatives: false,
    }
    return (current: History) => saveHints({ current }, { choices: [step] }).has(menu)
  }
  const fuko = reminder('apr18_0290', 'apr18_0300', 'kotomi_0950', 'apr18_0310', 'fuuko_1700')
  const prior = {
    apr15_0110: 'apr15_0120',
    apr15_0140: 'apr15_0160',
    apr16_0410: 'apr16_0420',
    apr17_0360: 'apr17_0370',
    apr17_0390: 'apr17_0400',
    apr17_0420: 'apr17_0440',
  }
  assert.ok(fuko({ ...prior, apr15_0260: 'apr15_0270' }))
  assert.ok(!fuko({ ...prior, apr15_0260: null }))

  const sunohara = reminder('apr24_0380', 'apr24_0390', 'fujibayashi_0490', 'apr24_0400', 'sunohara_0550')
  assert.ok(sunohara({ apr23_1100: 'apr23_1110' }))
  assert.ok(!sunohara({ apr23_1100: 'apr23_1120' }))
})

test('the 64-hit save needs one prior Yukine encounter, even before entering Tomoyo’s route', () => {
  const combo = saveHints()
    .get('apr21_0080')!
    .arms.flatMap((a) => a.destinations)
    .find((d) => d.id === 'tomoyo_0520')
  assert.ok(combo!.outcome.includes('apr18_0010 apr18_0560 / apr19_0010 apr19_0260'))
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
  assert.deepEqual(visit.choices[0].fork?.alternatives, [
    { choice: 'apr18_0300', targets: ['kotomi_0880', 'kotomi_0950'] },
  ])
  assert.equal(planner.plan('kotomi_0950', [], { start, current }).path.at(-1), 'kotomi_0950')
  const combo = planner.plan('tomoyo_0520', [plannerClearKey(15)])
  const step = combo.choices.find((s) => s.menu === start)!
  assert.ok(!step.traps.includes('apr18_0300'))
  assert.deepEqual(step.fork?.alternatives, [])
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
  const onlyNo: Gate = { kind: 'history', key: 'start', accepts: ['no'] }
  graph.nodes.find((n) => n.id === 'a')!.gates = [onlyNo]
  const disjoint = verifyForks(graph, points)
  assert.deepEqual(disjoint.a.end, [])
  assert.deepEqual(disjoint.b.other, [])
  graph.nodes.find((n) => n.id === 'a')!.gates = []
  graph.nodes.find((n) => n.id === 'b')!.edges.push({ to: 'menu' })
  assert.deepEqual(verifyForks(graph, points), {})
})
