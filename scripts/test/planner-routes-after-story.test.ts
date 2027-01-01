import assert from 'node:assert/strict'
import { test } from 'vitest'
import { syntheticGlobal, syntheticSlot } from './save-fixture.ts'
import { createPathPlanner } from '@clannad/core/path-planner'
import type { PersistentGate } from '@clannad/core/planner-types'
import type { NeutralSection } from '@clannad/core/types'
import {
  AFTER_STORY_CLEAR_FLAGS,
  PLANNER_CLEAR_FLAGS,
  applySaveImport,
  parseSaveBuffer,
  plannerClearKey,
  setOrbCount,
} from '@clannad/core/save'
import { createRecommendations } from '../../packages/web/src/planner-recommendations.ts'
import { describeSave } from '../../packages/web/src/steam-achievements.ts'
import { guide } from './guide-fixture.ts'
import { data } from './planner-snapshot.ts'
import { planner, unlocked, prerequisites, withTarget } from './planner-fixture.ts'

test('planner catalog distinguishes ending, award, and spend cards', () => {
  assert.deepEqual(Object.keys(data.clears).map(Number), PLANNER_CLEAR_FLAGS)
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
      assert.deepEqual(
        targets,
        kind === 'event' ? [{ id, kind, eventMark: 'FakeGF' }] : kind ? [{ id, kind, flag: 120 }] : [],
        id,
      )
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
  for (const id of ['after_story_1250', 'nagisa_1330', 'nagisa_1360']) {
    assert.equal(planner.plan(id, []).status, 'blocked', id)
  }
  assert.equal(planner.plan('after_story_1250', setOrbCount(unlocked, 13)).status, 'reachable')
  const basketball = planner.plan('nagisa_1630', [])
  assert.equal(basketball.status, 'conditional')
  assert.ok(basketball.path.includes('nagisa_1410'))
  assert.deepEqual(basketball.path.slice(-3), ['nagisa_1600', 'nagisa_1610', 'nagisa_1630'])
  assert.ok(
    basketball.conditions.some(
      (check) => check.node === 'nagisa_1600' && check.branch === 'nagisa_1610' && check.modeled,
    ),
  )
})

test('a current After Story card can resolve unknown school history but never bypass unlocks', () => {
  const progress = setOrbCount(unlocked, 8)
  const history = { start: 'after_story_0620' }
  assert.equal(planner.plan('after_story_0630', progress).status, 'blocked')
  assert.equal(planner.plan('after_story_0630', progress, history).status, 'reachable')
  assert.equal(planner.plan('after_story_0630', setOrbCount([], 8), history).status, 'blocked')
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

test('orbPreview resolves on-route choices across all Light Orbs and After Story gate states', () => {
  const { orbPreview, orbTargets } = createRecommendations(data, planner)
  assert.equal(orbTargets.length, 14)

  const expectedChoices: Record<string, { menu: string; choice: string } | undefined> = {
    tomoyo_0930: { menu: 'tomoyo_0870', choice: 'tomoyo_0880' },
    tomoyo_0940: { menu: 'tomoyo_0440', choice: 'tomoyo_0460' },
    yukine_0590: { menu: 'yukine_0560', choice: 'yukine_0580' },
    fujibayashi_0660: { menu: 'fujibayashi_0510', choice: 'fujibayashi_0520' },
    kappei_0240: { menu: 'kappei_0180', choice: 'kappei_0200' },
    sunohara_0550: undefined,
    kotomi_0880: { menu: 'kotomi_0850', choice: 'kotomi_0870' },
    nagisa_1690: undefined,
    after_story_0560: { menu: 'after_story_0430', choice: 'after_story_0450' },
    after_story_0630: undefined,
    after_story_0970: undefined,
    after_story_1760: undefined,
    after_story_1830: { menu: 'after_story_1800', choice: 'after_story_1810' },
    after_story_1840: { menu: 'after_story_1800', choice: 'after_story_1810' },
  }

  const states: Array<{ name: string; progress: string[]; expectedUnlock: number | undefined }> = [
    { name: 'fresh', progress: [], expectedUnlock: 0 },
    {
      name: 'mid-school',
      progress: setOrbCount([plannerClearKey(13), plannerClearKey(3), plannerClearKey(4)], 4),
      expectedUnlock: 3,
    },
    { name: 'after-8', progress: setOrbCount(unlocked, 8), expectedUnlock: undefined },
    { name: 'after-11', progress: setOrbCount(unlocked, 11), expectedUnlock: undefined },
    { name: 'after-12', progress: setOrbCount(unlocked, 12), expectedUnlock: undefined },
    { name: 'after-13', progress: setOrbCount(unlocked, 13), expectedUnlock: undefined },
  ]

  for (const { name, progress, expectedUnlock } of states) {
    const beforeProgress = [...progress]
    for (const orb of orbTargets) {
      const preview = orbPreview(orb, progress, undefined)
      const label = `${name}:${orb.id}`
      const expected = expectedChoices[orb.id]
      assert.deepEqual(
        preview.choice ? { menu: preview.choice.menu, choice: preview.choice.choice } : undefined,
        expected,
        label,
      )
      if (orb.id === 'tomoyo_0930') {
        assert.deepEqual(
          preview.observations.map((o) => o.event),
          ['apr20_0810'],
          label,
        )
      }
      const isAfter = planner.sectionOf(orb.id) === planner.sectionOf(data.roots.after)
      assert.equal(preview.unlock, isAfter ? expectedUnlock : undefined, label)
      const expectedGates = planner.requirements(progress).required?.[orb.id] ?? []
      assert.deepEqual(preview.gates, expectedGates, label)
      assert.deepEqual(
        preview.earlier,
        expectedGates.flatMap((g) => (g.kind === 'clear' && g.matches ? [g.flag] : [])),
        label,
      )
    }
    assert.deepEqual(progress, beforeProgress, `${name} progress must not be mutated`)
  }

  // A blocked active plan must not suppress synthetic landmark lookup.
  for (const id of ['after_story_0560', 'after_story_1830', 'after_story_1840'] as const) {
    const orb = orbTargets.find((t) => t.id === id)!
    const blockedActive = planner.plan(id, setOrbCount(unlocked, 8))
    assert.equal(blockedActive.status, 'blocked')
    assert.deepEqual(blockedActive.path, [])
    const preview = orbPreview(orb, setOrbCount(unlocked, 8), undefined, blockedActive)
    assert.deepEqual(
      preview.choice ? { menu: preview.choice.menu, choice: preview.choice.choice } : undefined,
      expectedChoices[id],
      `blocked active:${id}`,
    )
  }

  // Already-collected After Story orbs still preview their landmark choice.
  const collected = setOrbCount(
    [
      ...unlocked,
      plannerClearKey(7),
      plannerClearKey(8),
      plannerClearKey(11),
      plannerClearKey(14),
      plannerClearKey(32),
      plannerClearKey(33),
      plannerClearKey(10),
      plannerClearKey(43),
    ],
    13,
  )
  for (const id of ['after_story_0560', 'after_story_1830', 'after_story_1840'] as const) {
    const orb = orbTargets.find((t) => t.id === id)!
    const preview = orbPreview(orb, collected, undefined)
    assert.deepEqual(
      preview.choice ? { menu: preview.choice.menu, choice: preview.choice.choice } : undefined,
      expectedChoices[id],
      `collected:${id}`,
    )
  }

  // Fallback pass must not mutate caller school history or overwrite explicit player answers.
  const explicitSchool = { nagisa_1780: 'nagisa_1800' }
  const after1830 = orbTargets.find((t) => t.id === 'after_story_1830')!
  const withExplicit = orbPreview(after1830, setOrbCount(unlocked, 11), explicitSchool)
  assert.deepEqual(explicitSchool, { nagisa_1780: 'nagisa_1800' })
  assert.deepEqual(
    withExplicit.choice ? { menu: withExplicit.choice.menu, choice: withExplicit.choice.choice } : undefined,
    expectedChoices.after_story_1830,
  )
})
