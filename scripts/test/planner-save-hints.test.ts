import {
  activeSavePoints,
  activeSavePointsBySection,
  alternativeRecoveryForStep,
} from '../../packages/web/src/save-points.ts'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { syntheticGlobal } from './save-fixture.ts'
import { createPathPlanner, type RunHistory } from '@clannad/core/path-planner'
import { MAX_ORBS, parseSaveBuffer, plannerClearKey, setOrbCount } from '@clannad/core/save'
import { describeSave } from '../../packages/web/src/steam-achievements.ts'
import { guide } from './guide-fixture.ts'
import { data } from './planner-snapshot.ts'
import { planner, unlocked, saveHints } from './planner-fixture.ts'

test('save points keep the first positive split and reject gag, bad and duplicate forks', () => {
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
    (id) => id,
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
