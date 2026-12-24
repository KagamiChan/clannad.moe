import { getSteamAchievement } from '../../packages/web/src/steam-achievements.ts'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { syntheticGlobal, syntheticSlot } from './save-fixture.ts'
import { createPathPlanner, isKeyChoice, type RunHistory } from '@clannad/core/path-planner'
import type { PersistentGate } from '@clannad/core/planner-types'
import type { NeutralSection } from '@clannad/core/types'
import {
  AFTER_STORY_CLEAR_FLAGS,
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
import { guide } from './guide-fixture.ts'
import { data } from './planner-snapshot.ts'
import { planner, unlocked, prerequisites, checklist, fragment, withTarget } from './planner-fixture.ts'

test('planner catalog distinguishes ending, award, and spend cards', () => {
  assert.equal(data.sections.length, 24)
  assert.equal(data.nodes.length, 1933)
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

test('a required branch does not turn one optional teammate into a required event', () => {
  const koumura = planner.plan('nagisa_1690', [])
  assert.ok(koumura.path.includes('nagisa_1670'))
  assert.deepEqual(planner.routeLandmarks(koumura).observations, [])
  const misae = planner.plan('tomoyo_0930', [plannerClearKey(13)])
  assert.deepEqual(planner.routeLandmarks(misae).observations, [{ event: 'apr20_0810', condition: 'tomoyo_0840' }])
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
  assert.deepEqual(data.clearTargets, { 2: ['fuuko_1700', 'fuuko_1860', 'fuuko_1870'] })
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

  // Explicit clears survive undoing the last ending mark. Removing the clear removes all three ending marks.
  const checked = toggle(initial, 'clear:2')
  assert.deepEqual(toggle(toggle(checked, 'fuuko_1860'), 'fuuko_1860'), checked)
  assert.ok(toggle(setSchoolClears(first, true, sources), 'fuuko_1860').includes('clear:2'))
  const syncedCleared = applySaveImport(first, { inspectOnly: false, events: [], clears: [{ flag: 2, cleared: true }] })
  assert.ok(syncedCleared.includes('fuuko_1860') && syncedCleared.includes('clear:2'))
  assert.equal(syncedCleared.includes('derived:clear:2'), false)
  assert.ok(toggle(syncedCleared, 'fuuko_1860').includes('clear:2'))

  const syncedUncleared = applySaveImport(first, {
    inspectOnly: false,
    events: [],
    clears: [{ flag: 2, cleared: false }],
  })
  assert.deepEqual(syncedUncleared, initial)
  assert.ok(toggle(syncedUncleared, 'fuuko_1860').includes('clear:2'))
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
  const full = planner.plan(id, [])
  const nagisaChoice = full.choices.find((step) => step.menu === 'apr23_0180')
  assert.ok(nagisaChoice)
  assert.notEqual(nagisaChoice.kind, 'critical')
  const beforeApr23 = Object.fromEntries(
    full.choices.filter((step) => step.visit < nagisaChoice.visit).map((step) => [step.menu, step.choice]),
  )
  const fromSkip = planner.plan(id, [], { start: 'apr23_0190', current: beforeApr23 })
  assert.equal(fromSkip.status, 'conditional')
  assert.equal(fromSkip.path.at(-1), id)
  assert.ok(!fromSkip.choices.some((step) => step.menu === 'apr24_0780'))
  const at780 = full.path.indexOf('fuuko_0780')
  const before780 = Object.fromEntries(
    full.choices.filter((step) => step.visit < at780).map((step) => [step.menu, step.choice]),
  )
  const { apr24_0780: _skipped, ...withoutApr24 } = before780
  for (const current of [
    { ...withoutApr24, apr23_0180: 'apr23_0190' },
    { ...withoutApr24, apr23_0180: 'apr23_0190', apr24_0780: null },
  ]) {
    const resumed = planner.plan(id, [], { start: 'fuuko_0780', current })
    assert.equal(resumed.status, 'conditional')
    assert.equal(resumed.path.at(-1), id)
  }
  const rejected = { start: 'fuuko_0780', current: { ...before780, apr24_0780: 'apr24_0800' } }
  assert.equal(planner.plan(id, [], rejected).status, 'unavailable')
  assert.equal(planner.rewind(id, [], rejected)?.key, 'apr24_0780')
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
