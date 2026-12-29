import { test } from 'vitest'
import assert from 'node:assert/strict'
import {
  applySaveImport,
  migrateProgress,
  parseSaveBuffer,
  PLANNER_CLEAR_FLAGS,
  plannerClearKey,
  SaveFormatError,
  summarizeSaveSync,
} from '@clannad/core/save'
import { describeSave, isFreshSave, parseSaveFolder } from '../../packages/web/src/steam-achievements.ts'
import {
  fullOrbs,
  ids,
  locked,
  negative,
  off,
  positive,
  steamFlags,
  steamKeys,
  syntheticGlobal,
  syntheticSlot,
} from './save-fixture.ts'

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
  const syntheticSave = parseSaveBuffer(syntheticGlobal(syntheticG))
  return { syntheticG, syntheticSave, syntheticReport: describeSave(syntheticSave) }
}
const blankGlobal = () => describeSave(parseSaveBuffer(syntheticGlobal(new Array(120).fill(0))))

test('rejects truncated or unsupported saves', () => {
  assert.throws(() => parseSaveBuffer(new Uint8Array([1, 2, 3])), SaveFormatError, 'invalid input')
  assert.throws(
    () => parseSaveBuffer(new TextEncoder().encode('not a CLANNAD save')),
    SaveFormatError,
    'unsupported input',
  )
})

test('school history requires a complete set of valid carryover flags', () => {
  const { fields, decode } = steamGlobal()
  assert.equal(decode().schoolHistory, undefined)
  fields[1] = 1
  assert.deepEqual(decode().schoolHistory, negative)
  fields[62] = fields[57] = 1
  assert.equal(decode().schoolHistory?.apr20_0210, 'apr20_0230')
  assert.equal(decode().schoolHistory?.nagisa_0110, 'nagisa_0130')
  fields[57] = 0
  fields[61] = 1
  assert.equal(decode().schoolHistory?.nagisa_0110, 'nagisa_0130')
  fields[51] = 1
  assert.equal(decode().schoolHistory?.nagisa_1250, 'nagisa_1250')
  assert.equal(decode().schoolHistory?.nagisa_1280, null)
  fields.fill(1, 50, 64)
  assert.deepEqual(decode().schoolHistory, positive)
  const same = applySaveImport([], decode())
  assert.equal(summarizeSaveSync(same, same, decode(), negative).anyChange, true)
  assert.equal(summarizeSaveSync(same, same, decode(), positive).anyChange, false)
  for (const i of [1, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63]) {
    fields[i] = 2
    assert.equal(decode().schoolHistory, undefined)
    fields[i] = 1
  }
  fields[1] = 0
  assert.equal(decode().schoolHistory, undefined)
})

test('verified target flags replace stale clears without erasing manual visits', () => {
  const { fields, decode } = steamGlobal()
  assert.deepEqual(decode().targets, off)
  for (const [flag, id] of [
    [35, ids[0]],
    [42, ids[1]],
    [119, ids[1]],
    [113, ids[2]],
    [122, ids[3]],
  ] as const) {
    fields[flag] = 1
    const imported = decode()
    assert.deepEqual(applySaveImport([], imported), [id])
    assert.deepEqual(summarizeSaveSync([], [id], imported).clearedTargetIds, [id])
    fields[flag] = 2
    assert.deepEqual(applySaveImport([id], decode()), [id])
    fields[flag] = 0
  }
  const retained = ['FakeGF', 'apr26_0010', 'tomoyo_0010']
  const stale = [...retained, ...ids]
  assert.deepEqual(applySaveImport(stale, decode()), retained)
  const targetSync = summarizeSaveSync(stale, retained, decode())
  assert.ok(targetSync.targetsChanged && targetSync.anyChange)
  assert.equal(targetSync.verifiedTargets, 4)
  assert.deepEqual(targetSync.clearedTargetIds, [])
})

test('Steam achievement flags unlock, preserve unknown values and clear independently', () => {
  const { fields, decode } = steamGlobal()
  assert.deepEqual(decode().achievements, locked)
  for (const [i, flag] of steamFlags.entries()) {
    const key = steamKeys[i]
    fields[flag] = 1
    assert.equal(isFreshSave(describeSave(parseSaveBuffer(syntheticGlobal(fields)))), false)
    assert.deepEqual(applySaveImport([], decode()), [key])
    assert.ok(summarizeSaveSync([], [key], decode()).anyChange)
    fields[flag] = 2
    assert.deepEqual(applySaveImport([key], decode()), [key])
    fields[flag] = 0
    assert.deepEqual(applySaveImport([key], decode()), [])
  }
})

test('Gamebook and Jet Saito achievements remain distinct from visits', () => {
  const { fields, decode } = steamGlobal()
  const bookVisits = ['apr20_0360', 'apr20_0780']
  fields[120] = 1
  assert.deepEqual(applySaveImport(bookVisits, decode()), [...bookVisits, 'ach:ACH_GAMEBOOK'])
  fields[120] = 0
  assert.deepEqual(applySaveImport([...bookVisits, 'ach:ACH_GAMEBOOK'], decode()), bookVisits)
  // Refusing to help can occur without meeting the earlier Jet Saito conditions.
  const jet = 'ach:ACH_JET_SAITOU'
  const visited = 'apr22_0870'
  assert.deepEqual(applySaveImport([visited, jet], decode()), [visited])
  fields[121] = 1
  assert.deepEqual(applySaveImport([], decode()), [jet])
})

test('Siglus folders order slots and distinguish global saves from unrelated files', () => {
  const { fields, decode } = steamGlobal()
  const older = syntheticSlot(0, 0, 'seen0419')
  const newer = syntheticSlot(0, 0, 'seen0420')
  new DataView(newer.buffer).setInt32(32, 10, true)
  const read = { name: 'READ.SAV', bytes: new Uint8Array() }
  const ignored = { name: 'extra.txt', bytes: newer }
  const folder = parseSaveFolder([
    { name: 'backup.sav', bytes: syntheticGlobal([12]) },
    { name: 'a.sav', bytes: older },
    { name: 'b.SAV', bytes: newer },
    { name: 'GLOBAL.sav', bytes: syntheticGlobal(fields) },
    read,
    ignored,
  ])
  assert.equal(folder.count, 5)
  assert.equal(folder.hasReadSav, true)
  assert.deepEqual(folder.global?.import, decode())
  assert.deepEqual(
    folder.slots.map((slot) => slot.fileName),
    ['b.SAV', 'a.sav'],
  )
  assert.equal(folder.slots[0].slotSectionId, 'public/apr-20')
  assert.equal(parseSaveFolder([{ name: 'slot.sav', bytes: older }]).global, undefined)
  assert.throws(() => parseSaveFolder([]), SaveFormatError)
  assert.throws(() => parseSaveFolder([read, ignored, { ...read, name: 'bad.sav' }]), SaveFormatError)
})

test('Siglus reports derive orb, clear and event facts from decoded fields', () => {
  const { syntheticG, syntheticSave, syntheticReport } = populatedGlobal()
  assert.equal(syntheticSave.kind, 'global')
  assert.deepEqual(
    syntheticSave.G.slice(0, syntheticG.length),
    syntheticG,
    'synthetic global bytes decode to exact G values',
  )
  assert.deepEqual(
    syntheticReport.import,
    {
      schoolHistory: undefined,
      achievements: locked.slice(0, 5),
      targets: off.slice(0, 3),
      inspectOnly: false,
      orbs: 3,
      events: ['Master', '64HIT'],
      eventStates: [
        { key: 'Master', unlocked: true },
        { key: '64HIT', unlocked: true },
      ],
      clears: PLANNER_CLEAR_FLAGS.map((flag) => ({ flag, cleared: flag === 13 })),
    },
    'positive flags are extracted from decoded G data',
  )
  assert.deepEqual(
    syntheticReport.facts,
    [
      { key: 'orbs', value: '3' },
      { key: 'master', value: 'true' },
      { key: 'hit64', value: 'true' },
    ],
    'decoded G values are reported as facts',
  )
})

test('verified zero clears held orbs and prior route marks', () => {
  const zeroReport = blankGlobal()
  assert.deepEqual(
    zeroReport.import,
    {
      schoolHistory: undefined,
      achievements: locked.slice(0, 5),
      targets: off.slice(0, 3),
      inspectOnly: false,
      orbs: 0,
      events: [],
      eventStates: [
        { key: 'Master', unlocked: false },
        { key: '64HIT', unlocked: false },
      ],
      clears: PLANNER_CLEAR_FLAGS.map((flag) => ({ flag, cleared: false })),
    },
    'a verified zero is reported as a count, not as unknown',
  )
  assert.deepEqual(
    applySaveImport([...fullOrbs, plannerClearKey(13)], zeroReport.import),
    [],
    'a verified zero import clears the current count',
  )
  assert.equal(isFreshSave(zeroReport), false, 'flags at and above G[120] are absent')
})

test('rejects overlapping Siglus payloads', () => {
  const overlapping = syntheticGlobal([9])
  overlapping[66] ^= 1
  assert.throws(() => parseSaveBuffer(overlapping), SaveFormatError)
})

test('both global save formats accept only integer Light Orb counts from 0 through 13', () => {
  for (const engine of ['siglus', 'reallive'] as const) {
    for (const n of [-1, 0, 1.5, 13, 14]) {
      const report = describeSave({ engine, kind: 'global', G: [n] })
      assert.equal(report.import.orbs, n === 0 || n === 13 ? n : undefined)
    }
  }
})

test('partial global data leaves unverified flags unknown', () => {
  for (const values of [[], [99], [0]]) {
    const report = describeSave(parseSaveBuffer(syntheticGlobal(values)))
    assert.equal(isFreshSave(report), false)
    assert.deepEqual(
      report.facts.map((fact) => fact.value),
      [values[0] === 0 ? '0' : '—', '—', '—'],
    )
    const before = [...existing, 'clear:13']
    const sync = summarizeSaveSync(before, applySaveImport(before, report.import), report.import)
    assert.equal(sync.orbsAfter, values[0] === 0 ? 0 : undefined)
    assert.equal(sync.schoolClearsCount, undefined)
    assert.equal(sync.clearedTotal, undefined)
    assert.equal(sync.clearsChanged, false)
  }
})

test('global saves leave achievements from save999 intact', () => {
  const { syntheticReport } = populatedGlobal()
  const jet = 'ach:ACH_JET_SAITOU'
  assert.deepEqual(
    applySaveImport([jet], syntheticReport.import).filter((key) => key.startsWith('ach:')),
    [jet],
  )
})
