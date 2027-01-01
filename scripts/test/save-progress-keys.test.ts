import { test } from 'vitest'
import assert from 'node:assert/strict'
import {
  applySaveImport,
  applySchoolHistoryImport,
  migrateProgress,
  countOrbs,
  FUKO_ENDINGS,
  PLANNER_CLEAR_FLAGS,
  plannerClearKey,
  isSaveFileName,
  parseSaveBuffer,
  reviewedSaveImport,
  saveChanges,
  setOrbCount,
  summarizeSaveSync,
  toggleProgressMark,
} from '@clannad/core/save'
import { describeSave } from '../../packages/web/src/steam-achievements.ts'
import { fullOrbs, makeRealLiveGlobalSave, positive, syntheticGlobal, syntheticSlot } from './save-fixture.ts'

const existing = migrateProgress(['apr26_0010', '光玉 5', '光玉 13', 'Master', 'FakeGF'])
const steamGlobal = () => {
  const fields = new Array<number>(123).fill(0)
  return { fields, decode: () => describeSave(parseSaveBuffer(syntheticGlobal(fields))).import }
}
const populatedGlobal = () => {
  const syntheticG = new Array(120).fill(0)
  syntheticG[0] = 3
  syntheticG[22] = 1
  syntheticG[118] = 1
  syntheticG[13] = 1
  return { syntheticReport: describeSave(parseSaveBuffer(syntheticGlobal(syntheticG))) }
}
const blankGlobal = () => describeSave(parseSaveBuffer(syntheticGlobal(new Array(120).fill(0))))
const realImport = (g: Record<number, number>) => describeSave(parseSaveBuffer(makeRealLiveGlobalSave(g))).import
const realBytes = makeRealLiveGlobalSave({
  ...Object.fromEntries(
    [...PLANNER_CLEAR_FLAGS, 16, 17, 22, 23, 35, 51, 52, 55, 56, 57, 58, 59, 60, 63].map((flag) => [flag, 1]),
  ),
  0: 11,
  1999: -42,
})

test('legacy orb slots migrate once, including mixed-version records', () => {
  const keys = ['orb:1', 'Master', 'orb:13']
  assert.deepEqual(migrateProgress(['光玉 1', 'Master', 'orb:1', '光玉 13']), keys)
  assert.deepEqual(migrateProgress(keys), keys)
})

test('runtime orb operations only recognize canonical slots', () => {
  assert.equal(countOrbs(['光玉 5', 'orb:2']), 1)
  assert.deepEqual(setOrbCount(['光玉 5', 'orb:2'], 1), ['光玉 5', 'orb:1'])
})

test('recognizes save extensions without accepting disguised files', () => {
  assert.equal(isSaveFileName('global.sav'), true)
  assert.equal(isSaveFileName('0000.SAV'), true)
  assert.equal(isSaveFileName('global.sav.txt'), false)
  assert.equal(isSaveFileName('global'), false)
})

test('verified counts replace held orbs while manual events and visits survive', () => {
  assert.equal(countOrbs(existing), 2, 'orb keys represent the current count')
  assert.deepEqual(
    applySaveImport(existing, { inspectOnly: false, orbs: 2, events: ['64HIT'] }),
    ['apr26_0010', 'Master', 'FakeGF', 'orb:1', 'orb:2', '64HIT'],
    'a confirmed count is normalized to the same total and events are added',
  )
  assert.deepEqual(
    applySaveImport(existing, { inspectOnly: false, orbs: 3, events: [] }),
    ['apr26_0010', 'Master', 'FakeGF', 'orb:1', 'orb:2', 'orb:3'],
    'a confirmed count replaces the current total',
  )
  assert.deepEqual(
    applySaveImport(fullOrbs, { inspectOnly: false, orbs: 4, events: [] }),
    fullOrbs.slice(0, 4),
    'a lower confirmed count removes spent orbs',
  )
  assert.deepEqual(
    applySaveImport(fullOrbs, { inspectOnly: false, orbs: 0, events: [] }),
    [],
    'a confirmed zero count clears the orb control',
  )
  assert.deepEqual(
    setOrbCount(existing, 13),
    ['apr26_0010', 'Master', 'FakeGF', ...fullOrbs],
    'manual adjustment keeps visited and event keys',
  )
  assert.deepEqual(
    applySaveImport(existing, { inspectOnly: false, events: [] }),
    existing,
    'an unknown orb count leaves orbs untouched',
  )
})

test('spending and retrospective awards respect manual counts and the orb cap', () => {
  const sources = new Set([3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 30, 31, 33].map(plannerClearKey))
  const toggle = (progress: string[], flag: number) => toggleProgressMark(progress, plannerClearKey(flag))
  const spentAtZero = toggle([], 32)
  assert.equal(countOrbs(spentAtZero), 0)
  assert.deepEqual(toggle(spentAtZero, 32), [], 'undoing a spend at zero cannot grant an orb')
  const thirteen = setOrbCount([...sources].slice(0, 13), 13)
  const fourteen = toggle(thirteen, 33)
  assert.ok(fourteen.includes('clear:33'))
  assert.equal(countOrbs(fourteen), 13)
  assert.deepEqual(toggle(fourteen, 33), thirteen, 'undoing the fourteenth source keeps all thirteen held orbs')
  assert.equal(countOrbs(toggle(fourteen, 32)), 13, 'fourteen sources minus one spend still yields thirteen')
  const adjusted = setOrbCount(['Master'], 5)
  const retrospective = toggle(adjusted, 3)
  assert.equal(countOrbs(retrospective), 5, 'recording an earlier award preserves a manually entered count')
  assert.ok(retrospective.includes('clear:3'))
  assert.deepEqual(toggle(retrospective, 3), adjusted)
  assert.equal(countOrbs([...Array(13).fill('光玉 1'), 'orb:1', 'orb:2', '光玉 01', '光玉 14', 'orb:0', '光玉 x']), 2)
})

test('applySchoolHistoryImport clears stale answers only on verified uncleared global saves', () => {
  const { fields, decode } = steamGlobal()
  const uncleared = decode()
  assert.equal(applySchoolHistoryImport(positive, uncleared), undefined)
  assert.equal(applySchoolHistoryImport(undefined, uncleared), undefined)
  assert.equal(summarizeSaveSync([], [], uncleared, positive).anyChange, true)
  assert.equal(summarizeSaveSync([], [], uncleared, undefined).anyChange, false)
  assert.equal(summarizeSaveSync([], [], uncleared, {}).anyChange, false)

  const slot = describeSave(parseSaveBuffer(syntheticSlot())).import
  assert.equal(applySchoolHistoryImport(positive, slot), positive)
  assert.equal(summarizeSaveSync([], [], slot, positive).anyChange, false)

  const partial = describeSave(parseSaveBuffer(syntheticGlobal([0]))).import
  assert.equal(applySchoolHistoryImport(positive, partial), positive)
  assert.equal(summarizeSaveSync([], [], partial, positive).anyChange, false)

  fields[1] = 1
  fields[56] = 2
  const invalidCarryover = decode()
  assert.equal(invalidCarryover.schoolHistory, undefined)
  assert.equal(applySchoolHistoryImport(positive, invalidCarryover), positive)
  const same = applySaveImport([], invalidCarryover)
  assert.equal(summarizeSaveSync(same, same, invalidCarryover, positive).anyChange, false)
})

test('sync summaries distinguish blank saves from resets and new clears', () => {
  const { syntheticReport } = populatedGlobal()
  const zeroReport = blankGlobal()
  const blankSync = summarizeSaveSync([], applySaveImport([], zeroReport.import), zeroReport.import)
  assert.equal(blankSync.anyChange, false, 'blank global.sav onto empty progress reports no changes')
  assert.equal(blankSync.clearedTotal, 0, 'blank global.sav has zero cleared flags')
  assert.equal(blankSync.clearsChanged, false, 'blank global.sav does not claim clears changed')
  const populatedAfter = applySaveImport([], syntheticReport.import)
  const populatedSync = summarizeSaveSync([], populatedAfter, syntheticReport.import)
  assert.equal(populatedSync.anyChange, true, 'populated global.sav reports changes')
  assert.equal(populatedSync.clearedTotal, 1, 'populated global.sav counts verified clears')
  assert.equal(populatedSync.clearsChanged, true, 'populated global.sav marks clears changed')
  assert.equal(populatedSync.orbsChanged, true, 'populated global.sav marks orbs changed')
  const resetSync = summarizeSaveSync(
    populatedAfter,
    applySaveImport(populatedAfter, zeroReport.import),
    zeroReport.import,
  )
  assert.equal(resetSync.clearsChanged, true, 'zeroing prior clears marks clears changed')
  assert.equal(resetSync.clearedTotal, 0)
})

test('verified false event states clear stale marks in Siglus and RealLive while unknown flags preserve them', () => {
  const { syntheticReport } = populatedGlobal()
  const zeroReport = blankGlobal()
  const populatedAfter = applySaveImport([], syntheticReport.import)
  assert.ok(populatedAfter.includes('Master') && populatedAfter.includes('64HIT'))
  assert.deepEqual(
    applySaveImport(populatedAfter, zeroReport.import),
    [],
    'fresh Siglus save clears stale Master and 64HIT marks',
  )

  const onlyEventsBefore = ['Master', '64HIT']
  const onlyEventsAfter = applySaveImport(onlyEventsBefore, zeroReport.import)
  assert.deepEqual(onlyEventsAfter, [])
  const onlyEventsSync = summarizeSaveSync(onlyEventsBefore, onlyEventsAfter, zeroReport.import)
  assert.equal(onlyEventsSync.orbsChanged, false)
  assert.equal(onlyEventsSync.clearsChanged, false)
  assert.equal(onlyEventsSync.targetsChanged, false)
  assert.deepEqual(onlyEventsSync.addedEvents, [])
  assert.equal(onlyEventsSync.anyChange, true, 'clearing only stale event marks reports a change')

  const realPopulated = applySaveImport([], describeSave(parseSaveBuffer(realBytes)).import)
  assert.ok(realPopulated.includes('Master') && realPopulated.includes('64HIT'))
  const realFresh = realImport({})
  assert.deepEqual(realFresh.eventStates, [
    { key: 'Master', unlocked: false },
    { key: '64HIT', unlocked: false },
  ])
  const realAfterFresh = applySaveImport([...realPopulated, 'FakeGF'], realFresh)
  assert.deepEqual(
    realAfterFresh,
    ['fujibayashi_0490', 'FakeGF'],
    'fresh RealLive save clears stale event marks while keeping add-only targets and manual marks',
  )

  for (const values of [[], [0]]) {
    const partial = describeSave(parseSaveBuffer(syntheticGlobal(values))).import
    assert.deepEqual(partial.eventStates, [])
    assert.deepEqual(
      applySaveImport(['Master', '64HIT'], partial),
      ['Master', '64HIT'],
      'partial Siglus save leaves existing event marks intact',
    )
  }

  const { fields, decode } = steamGlobal()
  fields[22] = 2
  fields[118] = 2
  const invalidSiglus = decode()
  assert.deepEqual(invalidSiglus.eventStates, [])
  assert.deepEqual(
    applySaveImport(['Master', '64HIT'], invalidSiglus),
    ['Master', '64HIT'],
    'out-of-range Siglus event flags leave existing event marks intact',
  )

  const invalidRealLive = realImport({ 22: 2, 23: 2 })
  assert.deepEqual(invalidRealLive.eventStates, [])
  assert.deepEqual(
    applySaveImport(['Master', '64HIT'], invalidRealLive),
    ['Master', '64HIT'],
    'out-of-range RealLive event flags leave existing event marks intact',
  )
})

test('save review keeps a shared clear, its endings and its provenance together', () => {
  const local = ['clear:2', 'derived:clear:2', 'fuuko_1700', 'fuuko_1860', 'Master', 'orb:1', 'orb:2']
  const imported = blankGlobal().import
  const changes = saveChanges(local, undefined, imported)
  assert.deepEqual(
    changes.map((c) => [c.key, c.conflict]),
    [
      ['orbs', false],
      ['clear:2', true],
      ['Master', true],
    ],
  )
  assert.ok(changes[1].kind === 'clear')
  assert.deepEqual(changes[1].endings, ['fuuko_1700', 'fuuko_1860'])
  assert.deepEqual(applySaveImport(local, reviewedSaveImport(imported, new Set(['clear:2']))), local.slice(0, 4))
  assert.deepEqual(applySaveImport(local, reviewedSaveImport(imported, new Set(['Master']))), ['Master'])
})

test('a school clear and its transferred choices share a review decision', () => {
  const saved = blankGlobal().import
  const local = ['clear:1']
  const changes = saveChanges(local, positive, saved)
  assert.equal(changes.length, 1)
  const [clear] = changes
  assert.ok(clear.kind === 'clear' && clear.conflict)
  assert.equal(clear.answers.length, Object.keys(positive).length)
  const keep = reviewedSaveImport(saved, new Set([clear.key]))
  assert.deepEqual(applySaveImport(local, keep), local)
  assert.equal(applySchoolHistoryImport(positive, keep), positive)
  assert.equal(applySchoolHistoryImport(positive, saved), undefined)
  const replace = describeSave(parseSaveBuffer(makeRealLiveGlobalSave({ 1: 1 }))).import
  const [transfer] = saveChanges(local, positive, replace)
  assert.ok(transfer.kind === 'clear' && transfer.conflict && transfer.before === transfer.after)
  assert.equal(applySchoolHistoryImport(positive, reviewedSaveImport(replace, new Set([transfer.key]))), positive)
})

test('saveChanges marks boolean observations separately from choice questions', () => {
  const observationIds = new Set(['nagisa_0520', 'nagisa_0930', 'nagisa_1250', 'nagisa_1280'])

  // Fresh Nagisa-cleared import with all optional flags unset (before: undefined, after: null for observations and null-fallback choices).
  const freshImport = realImport({ 1: 1 })
  const [freshClear] = saveChanges([], undefined, freshImport)
  assert.ok(freshClear.kind === 'clear')
  const freshByQuestion = new Map(freshClear.answers.map((a) => [a.question, a]))
  for (const id of observationIds) {
    assert.deepEqual(freshByQuestion.get(id), { question: id, before: undefined, after: null, observation: true })
  }
  for (const id of ['apr20_0210', 'nagisa_0110']) {
    assert.deepEqual(freshByQuestion.get(id), { question: id, before: undefined, after: null, observation: false })
  }
  for (const a of freshClear.answers) {
    assert.equal(a.observation, observationIds.has(a.question), `fresh import observation flag for ${a.question}`)
  }

  // Overwrite diff from positive local history to unset Nagisa-cleared import (before: question, after: null).
  const [overwriteClear] = saveChanges(['clear:1'], { ...positive, unbound_obs: 'unbound_obs' }, freshImport)
  assert.ok(overwriteClear.kind === 'clear')
  const overwriteByQuestion = new Map(overwriteClear.answers.map((a) => [a.question, a]))
  for (const id of ['nagisa_0520', 'nagisa_0930', 'nagisa_1280']) {
    assert.deepEqual(overwriteByQuestion.get(id), { question: id, before: id, after: null, observation: true })
  }
  for (const id of ['apr20_0210', 'nagisa_0110']) {
    assert.equal(overwriteByQuestion.get(id)?.observation, false)
    assert.equal(overwriteByQuestion.get(id)?.after, null)
  }
  assert.deepEqual(overwriteByQuestion.get('unbound_obs'), {
    question: 'unbound_obs',
    before: 'unbound_obs',
    after: undefined,
    observation: true,
  })
})

test('removing clear:2 strips Fuko ending keys across toggle and save import', () => {
  const withDerived = toggleProgressMark([], 'fuuko_1700')
  assert.ok(
    withDerived.includes('fuuko_1700') && withDerived.includes('clear:2') && withDerived.includes('derived:clear:2'),
  )

  // Unchecking clear:2 strips all Fuko ending keys and derived:clear:2.
  const withMultiple = toggleProgressMark(withDerived, 'fuuko_1860')
  assert.deepEqual(toggleProgressMark(withMultiple, 'clear:2'), [])

  // Checking clear:2 preserves existing Fuko ending keys and promotes to explicit clear.
  const promoted = toggleProgressMark(['fuuko_1700'], 'clear:2')
  assert.deepEqual(promoted, ['fuuko_1700', 'clear:2'])

  // Importing a fresh save (G[2] === 0) strips Fuko endings along with clear:2.
  const zeroReport = blankGlobal()
  assert.deepEqual(applySaveImport(withMultiple, zeroReport.import), [])

  // Importing a save with G[2] === 1 preserves manual Fuko endings and promotes clear:2.
  const { fields, decode } = steamGlobal()
  fields[2] = 1
  const clearedFukoImport = decode()
  const afterClearedImport = applySaveImport(withMultiple, clearedFukoImport)
  assert.ok(
    afterClearedImport.includes('fuuko_1700') &&
      afterClearedImport.includes('fuuko_1860') &&
      afterClearedImport.includes('clear:2'),
  )
  assert.equal(afterClearedImport.includes('derived:clear:2'), false)

  // Partial saves omitting flag 2 preserve existing Fuko endings.
  const partialImport = describeSave(parseSaveBuffer(syntheticGlobal([0]))).import
  assert.deepEqual(applySaveImport(withMultiple, partialImport), withMultiple)

  // summarizeSaveSync reports anyChange: true when only a stale Fuko ending key is removed.
  for (const ending of FUKO_ENDINGS) {
    const staleBefore = [ending]
    const staleAfter = applySaveImport(staleBefore, zeroReport.import)
    assert.deepEqual(staleAfter, [])
    const staleSync = summarizeSaveSync(staleBefore, staleAfter, zeroReport.import)
    assert.equal(staleSync.orbsChanged, false)
    assert.equal(staleSync.clearsChanged, false)
    assert.equal(staleSync.targetsChanged, false)
    assert.deepEqual(staleSync.addedEvents, [])
    assert.equal(staleSync.anyChange, true, `removing stale ${ending} reports a change`)
  }
})
