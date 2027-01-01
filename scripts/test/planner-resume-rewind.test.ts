import type { History } from '@clannad/core/planner-transition'
import { createRecommendations } from '../../packages/web/src/planner-recommendations.ts'
import { activeSavePoints } from '../../packages/web/src/save-points.ts'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import type { RunHistory } from '@clannad/core/path-planner'
import type { Gate } from '@clannad/core/planner-types'
import { setOrbCount } from '@clannad/core/save'
import { data } from './planner-snapshot.ts'
import { planner, prerequisites, unlocked, sharedHistorySets, saveHints } from './planner-fixture.ts'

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
  const sets = sharedHistorySets()
  assert.ok(sets.reachable('fuuko_0220', sets.equals(menu.key, menu.key)))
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

test('normalizeStart clears planner roots and preserves save-point returns on AFTER STORY goals', () => {
  const { normalizeStart } = createRecommendations(data, planner)
  assert.equal(data.roots.after, 'after_story_0010')
  assert.equal(normalizeStart('after_story_0560', 'after_story_0010'), undefined)
  assert.equal(normalizeStart('after_story_0560', ''), undefined)
  assert.equal(normalizeStart('after_story_0560', undefined), undefined)
  assert.equal(normalizeStart('tomoyo_0950', data.roots.school), undefined)
  assert.equal(normalizeStart('after_story_0560', 'after_story_0430'), 'after_story_0430')
  assert.equal(normalizeStart('tomoyo_0950', 'tomoyo_0010'), 'tomoyo_0010')

  for (const id of ['after_story_0560', 'after_story_0590', 'after_story_1740']) {
    const { progress, school } = prerequisites(id)
    const start = normalizeStart(id, 'after_story_0010')
    assert.equal(start, undefined, id)
    const plan = planner.plan(id, progress, { school, start })
    const normalized = activeSavePoints(
      data,
      () => false,
      (nodeId) => nodeId,
      JSON.stringify,
      String,
      { choices: plan.choices },
      !start,
    )
    assert.ok(normalized.returns.length > 0, id)
    const unnormalized = activeSavePoints(
      data,
      () => false,
      (nodeId) => nodeId,
      JSON.stringify,
      String,
      { choices: plan.choices },
      false,
    )
    assert.equal(unnormalized.returns.length, 0, id)
  }
})

test('canStartChapterGoal guards root, self, unreachable, and locked starts while allowing reachable mid-route starts', () => {
  const { canStartChapterGoal } = createRecommendations(data, planner)
  const target = (id: string) => data.targets.find((item) => item.id === id)!

  // Root starts are excluded because entry already starts from the root.
  const after560 = prerequisites('after_story_0560')
  assert.equal(
    canStartChapterGoal('after_story_0010', target('after_story_0560'), after560.progress, after560.school),
    false,
  )
  assert.equal(canStartChapterGoal(data.roots.school, target('tomoyo_0950'), []), false)

  // Self-targets are excluded.
  const tomoyoOrb = prerequisites('tomoyo_0930')
  assert.equal(canStartChapterGoal('tomoyo_0930', target('tomoyo_0930'), tomoyoOrb.progress), false)

  // Unreachable later/divergent nodes are excluded.
  assert.equal(canStartChapterGoal('tomoyo_0940', target('tomoyo_0930'), tomoyoOrb.progress), false)
  assert.equal(canStartChapterGoal('tomoyo_0950', target('tomoyo_0940'), []), false)
  assert.equal(
    canStartChapterGoal('after_story_0440', target('after_story_0560'), after560.progress, after560.school),
    false,
  )

  // Locked persistent goals (un-unlocked AFTER STORY) are excluded.
  assert.equal(canStartChapterGoal('after_story_0430', target('after_story_0560'), []), false)

  // Reachable mid-route starts that require history questions remain allowed.
  const midRoutePlan = planner.plan('tomoyo_0940', [], { start: 'tomoyo_0010' })
  assert.equal(midRoutePlan.status, 'blocked')
  assert.ok(midRoutePlan.missing.length > 0 && midRoutePlan.missing.every((gate) => gate.kind === 'history'))
  assert.equal(canStartChapterGoal('tomoyo_0010', target('tomoyo_0940'), []), true)
})
