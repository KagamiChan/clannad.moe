import { getSteamAchievement } from '../../packages/web/src/steam-achievements.ts'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { syntheticGlobal } from './save-fixture.ts'
import { createPathPlanner, isKeyChoice, type RunHistory } from '@clannad/core/path-planner'
import { describeSave, parseSaveBuffer, plannerClearKey } from '@clannad/core/save'
import { data } from './planner-snapshot.ts'
import { planner, fragment, withTarget } from './planner-fixture.ts'

test('a required branch does not turn one optional teammate into a required event', () => {
  const koumura = planner.plan('nagisa_1690', [])
  assert.ok(koumura.path.includes('nagisa_1670'))
  assert.deepEqual(planner.routeLandmarks(koumura).observations, [])
  const misae = planner.plan('tomoyo_0930', [plannerClearKey(13)])
  assert.deepEqual(planner.routeLandmarks(misae).observations, [{ event: 'apr20_0810', condition: 'tomoyo_0840' }])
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
    assert.ok(plan.conditions.some((c) => c.date === 'apr' + day + '_0010' && c.basis === 'aggregate' && !c.prior))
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

test('skipping the empty classroom leaves F128 clear and mixed menus keep free alternatives', () => {
  const run = { start: 'apr21_0270', current: { apr18_0330: null } }
  assert.equal(withTarget('apr21_0290').plan('apr21_0290', [], run).status, 'reachable')
  assert.equal(withTarget('apr21_0280').plan('apr21_0280', [], run).status, 'unavailable')
  const { overlay } = planner.plan('misae_0150', [], { start: 'misae_0060' })
  assert.deepEqual(overlay?.critical, new Set(['misae_0070', 'misae_0130']))
  assert.deepEqual(overlay?.traps, new Set(['misae_0110']))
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

test('repeated script menus, choiceRef, and unlessChoice preserve earlier history constraints', () => {
  const pick = (id: string) => data.nodes.find((node) => node.id === id)?.pick
  assert.deepEqual(pick('apr18_0590'), ['apr18_0580', 'apr18_0590'])
  assert.deepEqual(pick('apr19_0320'), ['apr19_0300', 'apr19_0320'])
  assert.deepEqual(pick('fuuko_1080'), ['fuuko_1070', 'fuuko_1080'])
  assert.deepEqual(pick('fuuko_1120'), ['fuuko_1110', 'fuuko_1120'])

  const positive = withTarget('apr17_0030')
  assert.equal(
    positive.plan('apr17_0030', [], { start: 'apr17_0020', current: { apr16_0200: 'apr16_0210' } }).status,
    'reachable',
  )
  const wrong = positive.plan('apr17_0030', [], { start: 'apr17_0020', current: { apr16_0200: 'apr16_0220' } })
  assert.equal(wrong.status, 'unavailable')
  assert.deepEqual(wrong.path, [])

  const start = 'tomoyo_0680'
  const current = { apr19_0230: 'apr19_0240', apr18_0550: 'apr18_0570' }
  const target = 'tomoyo_0690'
  const engine = withTarget(target)
  assert.equal(engine.plan(target, [], { start, current }).status, 'reachable')
  assert.equal(
    engine.plan(target, [], { start, current: { ...current, apr18_0550: 'apr18_0560' } }).status,
    'unavailable',
  )
  assert.equal(engine.plan(target, [], { start, current: { apr19_0230: 'apr19_0240' } }).status, 'blocked')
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
