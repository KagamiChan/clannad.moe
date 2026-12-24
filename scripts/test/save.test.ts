import { test } from 'vitest'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import {
  applySaveImport,
  applySchoolHistoryImport,
  migrateProgress,
  countOrbs,
  describeSave,
  FUKO_ENDINGS,
  PLANNER_CLEAR_FLAGS,
  plannerClearKey,
  isSaveFileName,
  isFreshSave,
  parseSaveBuffer,
  parseSaveFolder,
  SaveFormatError,
  setSchoolClears,
  slotSectionId,
  setOrbCount,
  summarizeSaveSync,
  saveChanges,
  reviewedSaveImport,
  toggleProgressMark,
} from '@clannad/core/save'
import { loadGuide } from '../planner/guide-loader.ts'
import {
  makeRealLiveGlobalSave,
  makeRealLiveSlotSave,
  makeRealLiveSystemSave,
  syntheticGlobal,
  syntheticSlot,
} from './save-fixture.ts'

test('legacy orb slots migrate once, including mixed-version records', () => {
  const keys = ['orb:1', 'Master', 'orb:13']
  assert.deepEqual(migrateProgress(['光玉 1', 'Master', 'orb:1', '光玉 13']), keys)
  assert.deepEqual(migrateProgress(keys), keys)
})

test('runtime orb operations only recognize canonical slots', () => {
  assert.equal(countOrbs(['光玉 5', 'orb:2']), 1)
  assert.deepEqual(setOrbCount(['光玉 5', 'orb:2'], 1), ['光玉 5', 'orb:1'])
})

const existing = migrateProgress(['apr26_0010', '光玉 5', '光玉 13', 'Master', 'FakeGF'])
const fullOrbs = Array.from({ length: 13 }, (_, index) => 'orb:' + (index + 1))
const ids = ['after_story_1860', 'gunfight_0760', 'fujibayashi_0490', 'apr23_0560']
const off = ids.map((id) => ({ id, cleared: false }))
const negative = {
  nagisa_1780: 'nagisa_1800',
  apr20_0210: null,
  apr22_0180: 'apr22_0200',
  nagisa_0520: null,
  apr22_0310: 'apr22_0330',
  apr23_1100: 'apr23_1120',
  nagisa_0110: null,
  nagisa_0930: null,
  nagisa_1250: null,
  nagisa_1280: null,
}
const positive = {
  nagisa_1780: 'nagisa_1790',
  apr20_0210: 'apr20_0220',
  apr22_0180: 'apr22_0190',
  nagisa_0520: 'nagisa_0520',
  apr22_0310: 'apr22_0320',
  apr23_1100: 'apr23_1110',
  nagisa_0110: 'nagisa_0120',
  nagisa_0930: 'nagisa_0930',
  nagisa_1250: null,
  nagisa_1280: 'nagisa_1280',
}
const steamFlags = [101, 102, 114, 115, 120, 121]
const steamKeys = [
  'ach:ACH_PROLOGUE',
  'ach:ACH_SCENARIO_CLEAR',
  'ach:ACH_FIRST_LIGHT',
  'ach:ACH_ALL_LIGHTS',
  'ach:ACH_GAMEBOOK',
  'ach:ACH_JET_SAITOU',
]
const locked = steamKeys.map((key) => ({ key, unlocked: false }))

test('rejects truncated or unsupported saves', () => {
  assert.throws(() => parseSaveBuffer(new Uint8Array([1, 2, 3])), SaveFormatError, 'invalid input')
  assert.throws(
    () => parseSaveBuffer(new TextEncoder().encode('not a CLANNAD save')),
    SaveFormatError,
    'unsupported input',
  )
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
  const toggle = (progress: string[], flag: number) => toggleProgressMark(progress, plannerClearKey(flag), sources)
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

function steamGlobal() {
  const fields = new Array<number>(123).fill(0)
  return { fields, decode: () => describeSave(parseSaveBuffer(syntheticGlobal(fields))).import }
}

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

const realImport = (g: Record<number, number>) => describeSave(parseSaveBuffer(makeRealLiveGlobalSave(g))).import
const allFlags = Object.fromEntries(
  [...PLANNER_CLEAR_FLAGS, 16, 17, 22, 23, 35, 51, 52, 55, 56, 57, 58, 59, 60, 63].map((flag) => [flag, 1]),
)
const realBytes = makeRealLiveGlobalSave({ ...allFlags, 0: 11, 1999: -42 })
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

test('slot titles must identify a supported day or AFTER STORY', () => {
  for (let day = 14; day <= 26; day++) {
    for (const title of ['April ' + day, '4月' + day + '日']) assert.equal(slotSectionId(title), 'public/apr-' + day)
  }
  for (const title of ['After', 'AFTER STORY']) assert.equal(slotSectionId(title), 'after-story')
  for (const title of ['April 13', '4月27日', 'April 160', 'Afterwards']) assert.equal(slotSectionId(title), undefined)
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

const guide = loadGuide()

test('scene aliases map to chapters and unknown scenes stay unresolved', () => {
  for (const scene of ['seen0415', 'seen2415', 'seen3415', 'seen4415', 'SEEN3415.ss']) {
    assert.equal(slotSectionId(scene), 'public/apr-15')
  }
  const owners = new Map<string, Set<string>>()
  for (const section of guide.sections.values()) {
    for (const node of section.nodes) {
      for (const { scene } of node.scriptPoints ?? []) {
        const chapters = owners.get(scene) ?? new Set<string>()
        chapters.add(section.sectionId)
        owners.set(scene, chapters)
      }
    }
  }
  // A transition can also appear at the end of the preceding chapter.
  const unmapped = []
  for (const [scene, chapters] of owners) {
    const section = slotSectionId(scene)
    if (section) assert.ok(chapters.has(section), scene + ' mapped to ' + section)
    else unmapped.push(scene)
  }
  assert.deepEqual(unmapped.sort(), ['seen0444.ss', 'seen9999.ss'])
  for (const scene of unmapped) assert.equal(slotSectionId(scene.slice(0, -3)), undefined)
  assert.equal(slotSectionId('seen34150'), undefined)

  // Every active player-menu scene must resolve to an owning section.
  for (const binding of guide.menuTable.bindings) {
    const menu = guide.menuTable.menus[binding.scriptMenuId]
    const sectionId = guide.owners.get(binding.parentId)
    if (menu && sectionId) {
      const chapters = owners.get(menu.scene) ?? new Set<string>()
      chapters.add(sectionId)
      owners.set(menu.scene, chapters)
    }
  }
  const menuScenes = new Set(Object.values(guide.menuTable.menus).map((menu) => menu.scene))
  for (const scene of menuScenes) {
    const section = slotSectionId(scene)
    assert.ok(section, 'active menu scene ' + scene + ' did not resolve')
    assert.ok(owners.get(scene)?.has(section), scene + ' mapped to non-owning section ' + section)
  }
})

test('slot dates disambiguate scene aliases in reports and folder imports', () => {
  for (const [scene, title] of [
    ['seen3415', '４月１５日（周二）'],
    ['seen3415', 'April 16'],
    ['unknown', '４月１５日（周二）'],
    ['seen0001', 'April 15'],
    ['unknown', '4月15日'],
  ]) {
    const bytes = syntheticSlot(0, 0, scene, title)
    assert.equal(describeSave(parseSaveBuffer(bytes)).slotSectionId, 'public/apr-15')
    const [slot] = parseSaveFolder([{ name: '0000.sav', bytes }]).slots
    assert.equal(slot.slotSectionId, 'public/apr-15')
  }

  for (const [scene, title, expected] of [
    ['seen1005', 'Kappei route', 'kappei'],
    ['seen1005', 'April 24', 'kappei'],
    ['seen4420', 'Kotomi route', 'kotomi'],
    ['seen6426', 'Nagisa route', 'nagisa'],
    ['seen6444', 'Nagisa route', 'nagisa'],
    ['seen7100', 'Town', 'after-story'],
    ['seen7500', 'Misae route', 'misae'],
    ['seen7600', 'Kappei route', 'kappei'],
  ] as const) {
    const bytes = syntheticSlot(0, 0, scene, title)
    assert.equal(describeSave(parseSaveBuffer(bytes)).slotSectionId, expected)
    const [slot] = parseSaveFolder([{ name: '0000.sav', bytes }]).slots
    assert.equal(slot.slotSectionId, expected)
  }

  for (const [scene, day] of [
    ['seen1005', 25],
    ['seen4415', 16],
    ['seen4420', 20],
    ['seen5418', 19],
    ['seen5421', 22],
    ['seen6426', 25],
    ['seen6426', 26],
    ['seen6444', 26],
    ['seen7100', 20],
    ['seen7100', 21],
    ['seen7500', 20],
    ['seen7600', 21],
    ['seen7600', 22],
    ['seen7600', 23],
    ['seen7600', 24],
  ] as const) {
    const bytes = syntheticSlot(0, 0, scene, 'April ' + day)
    assert.equal(describeSave(parseSaveBuffer(bytes)).slotSectionId, 'public/apr-' + day)
    const [slot] = parseSaveFolder([{ name: '0000.sav', bytes }]).slots
    assert.equal(slot.slotSectionId, 'public/apr-' + day)
  }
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

function populatedGlobal() {
  const syntheticG = new Array(120).fill(0)
  syntheticG[0] = 3
  syntheticG[22] = 1
  syntheticG[118] = 1
  syntheticG[13] = 1
  const syntheticSave = parseSaveBuffer(syntheticGlobal(syntheticG))
  return { syntheticG, syntheticSave, syntheticReport: describeSave(syntheticSave) }
}

function blankGlobal() {
  return describeSave(parseSaveBuffer(syntheticGlobal(new Array(120).fill(0))))
}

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
      achievements: locked.slice(0, 4),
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
      achievements: locked.slice(0, 4),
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
  assert.ok(isFreshSave(zeroReport))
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

test('removing clear:2 strips Fuko ending keys across toggle, school reset, and save import', () => {
  const sources = new Set([plannerClearKey(3)])
  const withDerived = toggleProgressMark([], 'fuuko_1700', sources)
  assert.ok(
    withDerived.includes('fuuko_1700') && withDerived.includes('clear:2') && withDerived.includes('derived:clear:2'),
  )

  // Unchecking clear:2 strips all Fuko ending keys and derived:clear:2.
  const withMultiple = toggleProgressMark(withDerived, 'fuuko_1860', sources)
  assert.deepEqual(toggleProgressMark(withMultiple, 'clear:2', sources), [])

  // Checking clear:2 preserves existing Fuko ending keys and promotes to explicit clear.
  const promoted = toggleProgressMark(['fuuko_1700'], 'clear:2', sources)
  assert.deepEqual(promoted, ['fuuko_1700', 'clear:2'])

  // setSchoolClears(false) strips Fuko endings; setSchoolClears(true) preserves them.
  assert.deepEqual(setSchoolClears(withMultiple, false, sources), [])
  const markedAll = setSchoolClears(withDerived, true, sources)
  assert.ok(markedAll.includes('fuuko_1700') && markedAll.includes('clear:2'))
  assert.equal(markedAll.includes('derived:clear:2'), false)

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

test('slot inspection cannot infer progress from opaque bytes', () => {
  assert.deepEqual(
    applySaveImport(existing, { inspectOnly: true, events: [] }),
    existing,
    'inspection-only saves leave progress untouched',
  )
  const slotBytes = syntheticSlot()
  const otherSlotBytes = syntheticSlot(37, 204)
  assert.notDeepEqual(slotBytes, otherSlotBytes, 'the opaque slot and stream bytes differ')
  const slotInspection = {
    slotSectionId: 'public/apr-24',
    kind: 'slot',
    facts: [
      { key: 'savedAt', value: '2026-12-11 16:15' },
      { key: 'title', value: 'Synthetic checkpoint' },
      { key: 'scene', value: 'seen2424' },
    ],
    import: { inspectOnly: true, events: [] },
  }
  for (const bytes of [slotBytes, otherSlotBytes]) {
    const report = describeSave(parseSaveBuffer(bytes))
    assert.deepEqual(report, slotInspection, 'reported metadata does not recover route state')
    assert.deepEqual(applySaveImport(existing, report.import), existing, 'slot inspection changes no progress')
  }
})

test('imported event keys match chart progress requirements', () => {
  const { syntheticReport } = populatedGlobal()
  const rewardNodes = ['tomoyo', 'fuuko'].flatMap((section) => {
    const data = guide.sections.get(section)!
    return data.nodes
  })
  const eventKeys = rewardNodes.flatMap(({ progressRequirement }) =>
    progressRequirement?.kind === 'event' ? [progressRequirement.key] : [],
  )
  assert.deepEqual(eventKeys.sort(), [...syntheticReport.import.events].sort())
})

test(
  'copied Siglus global and slot files match decoded facts and reject read markers',
  { skip: !process.env.CLANNAD_SAVE_SAMPLES },
  () => {
    const samples = process.env.CLANNAD_SAVE_SAMPLES!
    const globalPath = path.join(samples, 'global.sav')
    const global = parseSaveBuffer(new Uint8Array(fs.readFileSync(globalPath)))
    assert.equal(global.kind, 'global')
    const globalReport = describeSave(global)
    assert.equal(globalReport.kind, 'global')
    const progress = globalReport.import
    assert.equal(progress.inspectOnly, false)
    assert.ok(
      progress.orbs !== undefined && Number.isInteger(progress.orbs) && progress.orbs >= 0 && progress.orbs <= 13,
    )
    assert.ok(progress.clears?.length)
    for (const { flag } of progress.clears) {
      assert.ok(PLANNER_CLEAR_FLAGS.includes(flag))
      assert.ok(Number.isInteger(global.G[flag]) && global.G[flag] >= 0 && global.G[flag] <= (flag === 20 ? 7 : 1))
    }
    const imported = applySaveImport(fullOrbs, progress)
    assert.equal(countOrbs(imported), progress.orbs)
    assert.deepEqual(applySaveImport(imported, progress), imported)

    const slotPath = path.join(samples, '0000.sav')
    const slot = parseSaveBuffer(new Uint8Array(fs.readFileSync(slotPath)))
    assert.equal(slot.kind, 'slot')
    assert.ok(slot.savedAt.year >= 1970)
    assert.equal(typeof slot.title, 'string')
    assert.equal(typeof slot.scene, 'string')
    const slotReport = describeSave(slot)
    assert.equal(slotReport.import.inspectOnly, true)
    assert.deepEqual(
      slotReport.facts.map((fact) => fact.key),
      ['savedAt', 'title', 'scene'],
    )
    assert.match(slotReport.facts[0].value, /^\d{4}-\d{2}-\d{2} \d{2}:\d{2}$/)
    assert.equal(slotReport.facts[1].value, slot.title || '—')
    assert.equal(slotReport.facts[2].value, slot.scene || '—')

    const readPath = path.join(samples, 'read.sav')
    if (fs.existsSync(readPath)) {
      assert.throws(
        () => parseSaveBuffer(new Uint8Array(fs.readFileSync(readPath))),
        SaveFormatError,
        'read.sav is not guide progress',
      )
    }
  },
)
