import assert from 'node:assert/strict'
import { test } from 'vitest'
import { isKeyChoice, type RunHistory } from '@clannad/core/path-planner'
import { plannerClearKey, setOrbCount, setSchoolClears, countOrbs } from '@clannad/core/save'
import { data } from './planner-snapshot.ts'
import {
  planner,
  unlocked,
  prerequisites,
  planWithPrerequisites,
  checklist,
  fragment,
  withTarget,
} from './planner-fixture.ts'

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

test('choices affecting only a different route or orb are optional for the ending', () => {
  for (const [target, start, menu, other] of [
    ['fujibayashi_0490', 'fujibayashi_0010', 'fujibayashi_0280', 'fujibayashi_0300'],
    ['tomoyo_0950', 'tomoyo_0870', 'tomoyo_0870', 'tomoyo_0890'],
  ]) {
    const step = planner.plan(target, [], { start }).choices.find((c) => c.menu === menu)!
    assert.ok(!isKeyChoice(step))
    assert.deepEqual(step.free, [other])
  }
  assert.ok(checklist('tomoyo_0930').has('tomoyo_0880'))
})
