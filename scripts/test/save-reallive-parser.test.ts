import { test } from 'vitest'
import assert from 'node:assert/strict'
import { applySaveImport, parseSaveBuffer, PLANNER_CLEAR_FLAGS, SaveFormatError } from '@clannad/core/save'
import { describeSave, parseSaveFolder } from '../../packages/web/src/steam-achievements.ts'
import {
  ids,
  makeRealLiveGlobalSave,
  makeRealLiveSlotSave,
  makeRealLiveSystemSave,
  negative,
  off,
  positive,
  steamKeys,
} from './save-fixture.ts'

const realImport = (g: Record<number, number>) => describeSave(parseSaveBuffer(makeRealLiveGlobalSave(g))).import
const realBytes = makeRealLiveGlobalSave({
  ...Object.fromEntries(
    [...PLANNER_CLEAR_FLAGS, 16, 17, 22, 23, 35, 51, 52, 55, 56, 57, 58, 59, 60, 63].map((flag) => [flag, 1]),
  ),
  0: 11,
  1999: -42,
})

const english = makeRealLiveSlotSave()
const japanese = makeRealLiveSlotSave(Buffer.from('82538c8e8250825593fa81699085816a', 'hex'), 11)
const config = makeRealLiveSystemSave()
const readBytes = english.slice(0, 160)
new DataView(readBytes.buffer).setUint32(0, 152, true)

test('RealLive masks do not grant Steam achievements or unverified progress', () => {
  const masks = {
    ...Object.fromEntries(Array.from({ length: 22 }, (_, i) => [101 + i, 1])),
    100: 0x481,
    102: 0x21000404,
  }
  const masked = realImport({ ...masks, 56: 1, 1010: 63 })
  assert.deepEqual(masked.events, [])
  assert.equal(masked.achievements, undefined)
  assert.deepEqual(applySaveImport([], masked), [])
  assert.deepEqual(applySaveImport(steamKeys, masked), steamKeys)
  assert.deepEqual(masked.targets, off.slice(0, 2))
  assert.equal(masked.schoolHistory, undefined)
  assert.deepEqual(applySaveImport(ids, masked), ids.slice(2), 'preserve manual Ryou and the April mark')
  assert.deepEqual(applySaveImport(ids, realImport({ 35: 2, 17: 2 })), ids)
  assert.deepEqual(realImport({ 1: 1 }).schoolHistory, negative)
  assert.deepEqual(realImport({ 1: 1, 56: 2 }).schoolHistory, undefined)
})

test('RealLive global saves decode signed fields, awards and target flags', () => {
  const realGlobal = parseSaveBuffer(realBytes)
  assert.equal(realGlobal.engine, 'reallive')
  assert.equal(realGlobal.kind, 'global')
  assert.equal(realGlobal.G.length, 2000)
  assert.equal(realGlobal.G[1999], -42)
  const synced = describeSave(realGlobal).import
  assert.equal(synced.orbs, 11)
  assert.deepEqual(
    synced.clears,
    PLANNER_CLEAR_FLAGS.map((flag) => ({ flag, cleared: true })),
  )
  assert.deepEqual(synced.schoolHistory, positive)
  assert.deepEqual(synced.events, ['Master', '64HIT'])
  assert.deepEqual(
    synced.targets,
    ids.slice(0, 3).map((id) => ({ id, cleared: true })),
  )
  assert.deepEqual(realImport({ 1010: 64 }).events, ['64HIT'])
  assert.deepEqual(realImport({ 1010: 65 }).events, ['64HIT'])
  assert.deepEqual(applySaveImport([], realImport({ 42: 1 })), ['gunfight_0760'])
  assert.equal(realImport({ 0: 14 }).orbs, undefined)
})

test('RealLive slots decode English and Japanese titles and timestamps', () => {
  for (const [bytes, title, minute] of [
    [english, 'April 16 (Wed.)', 10],
    [japanese, '４月１６日（水）', 11],
  ] as const) {
    const slot = parseSaveBuffer(bytes)
    assert.deepEqual(slot, {
      kind: 'slot',
      engine: 'reallive',
      scene: '',
      title,
      savedAt: { year: 2026, month: 12, day: 13, hour: 10, minute, second: 56, millisecond: 354 },
    })
    assert.equal(describeSave(slot).import.inspectOnly, true)
    assert.equal(describeSave(slot).slotSectionId, 'public/apr-16')
  }
  assert.equal(
    describeSave(parseSaveBuffer(makeRealLiveSlotSave(Buffer.alloc(0)))).facts[1].value,
    'CLANNAD [English HD Edition]',
  )
})

test('rejects invalid RealLive payload sizes, signatures and truncated headers', () => {
  for (const [bytes, header, size] of [
    [realBytes, 164, 15999],
    [english, 2024, 0],
  ] as const) {
    const invalid = bytes.slice()
    const view = new DataView(invalid.buffer)
    view.setUint32(header - 8, size, true)
    view.setUint32(header + 4, size, true)
    assert.throws(() => parseSaveBuffer(invalid), SaveFormatError)
  }
  const badMagic = realBytes.slice()
  badMagic[39] = 1
  assert.throws(() => parseSaveBuffer(badMagic), SaveFormatError)
  for (const [bytes, header] of [
    [realBytes, 164],
    [english, 2024],
  ] as const) {
    for (const pos of [0, 4, header - 12, header - 8, header - 4, header, header + 4]) {
      const invalid = bytes.slice()
      invalid[pos] ^= 1
      assert.throws(() => parseSaveBuffer(invalid), SaveFormatError)
    }
    assert.throws(() => parseSaveBuffer(bytes.subarray(0, header + 7)), SaveFormatError)
  }
})

test('system settings and read markers are not progress', () => {
  for (const bytes of [config, readBytes]) {
    assert.throws(() => parseSaveBuffer(bytes), { name: 'SaveFormatError', message: 'Unsupported save file.' })
  }
})

test('rejects invalid RealLive timestamp components', () => {
  for (const [pos, value] of [
    [8, 1989],
    [8, 2201],
    [10, 13],
    [14, 0],
    [16, 24],
    [18, 60],
    [20, 60],
    [22, 1000],
  ]) {
    const invalid = english.slice()
    new DataView(invalid.buffer).setUint16(pos, value, true)
    assert.throws(() => parseSaveBuffer(invalid), SaveFormatError)
  }
})

test('RealLive folders separate global progress, slots and system files', () => {
  const synced = describeSave(parseSaveBuffer(realBytes)).import
  const realFolder = parseSaveFolder([
    { name: 'save999.sav', bytes: realBytes },
    { name: 'save000.sav', bytes: english },
    { name: 'save001.sav', bytes: japanese },
    { name: 'SIGLUSENGINE_STEAM.sav', bytes: config },
    { name: 'REALLIVEEN.sav', bytes: config },
    { name: 'read.sav', bytes: readBytes },
    { name: 'steam_autocloud.vdf', bytes: english },
  ])
  assert.equal(realFolder.globalName, 'save999.sav')
  assert.deepEqual(realFolder.global?.import, synced)
  assert.equal(realFolder.hasReadSav, true)
  assert.equal(realFolder.count, 6)
  assert.deepEqual(
    realFolder.slots.map((s) => [s.fileName, s.slotSectionId]),
    [
      ['save001.sav', 'public/apr-16'],
      ['save000.sav', 'public/apr-16'],
    ],
  )
})
