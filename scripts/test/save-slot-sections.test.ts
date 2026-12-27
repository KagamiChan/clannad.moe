import { test } from 'vitest'
import assert from 'node:assert/strict'
import {
  applySaveImport,
  describeSave,
  migrateProgress,
  parseSaveBuffer,
  parseSaveFolder,
  slotSectionId,
  slotSections,
} from '@clannad/core/save'
import { loadGuide } from '../planner/guide-loader.ts'
import { syntheticGlobal, syntheticSlot } from './save-fixture.ts'

const existing = migrateProgress(['apr26_0010', '光玉 5', '光玉 13', 'Master', 'FakeGF'])
const populatedGlobal = () => {
  const syntheticG = new Array(120).fill(0)
  syntheticG[0] = 3
  syntheticG[22] = 1
  syntheticG[118] = 1
  syntheticG[13] = 1
  return { syntheticReport: describeSave(parseSaveBuffer(syntheticGlobal(syntheticG))) }
}

test('slot titles must identify a supported day or AFTER STORY', () => {
  for (let day = 14; day <= 26; day++) {
    for (const title of ['April ' + day, '4月' + day + '日']) assert.equal(slotSectionId(title), 'public/apr-' + day)
  }
  for (const title of ['After', 'AFTER STORY']) assert.equal(slotSectionId(title), 'after-story')
  for (const title of ['April 13', '4月27日', 'April 160', 'Afterwards']) assert.equal(slotSectionId(title), undefined)
})

const guide = loadGuide()

test('scene aliases map to chapters and unknown scenes stay unresolved', () => {
  for (const scene of ['seen0415', 'seen2415', 'seen3415', 'SEEN3415.ss']) {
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
    const [section] = slotSections(scene)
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
    const [section] = slotSections(scene)
    assert.ok(section, 'active menu scene ' + scene + ' did not resolve')
    assert.ok(owners.get(scene)?.has(section), scene + ' mapped to non-owning section ' + section)
  }
})

test('shared scenes expose all candidates without an unambiguous title', () => {
  const shared = new Map<number, string[]>()
  let mapped = 0
  for (let id = 0; id < 10000; id++) {
    const scene = 'seen' + String(id).padStart(4, '0')
    const candidates = slotSections(scene)
    if (candidates.length) mapped++
    if (candidates.length > 1) {
      shared.set(id, candidates)
      assert.equal(slotSectionId(scene), undefined)
      for (const title of ['', 'Town', id === 1005 ? 'April 24' : 'April 14', 'Tomoyo route']) {
        const bytes = syntheticSlot(0, 0, scene, title)
        const [slot] = parseSaveFolder([{ name: '0000.sav', bytes }]).slots
        for (const report of [describeSave(parseSaveBuffer(bytes)), slot]) {
          assert.equal(report.slotSectionId, undefined)
          assert.deepEqual(report.slotSectionCandidates, candidates)
        }
      }
    }
  }
  assert.equal(mapped, 192)
  assert.deepEqual(
    shared,
    new Map([
      [1005, ['kappei', 'public/apr-25']],
      [4415, ['public/apr-15', 'public/apr-16']],
      [4420, ['kotomi', 'public/apr-20']],
      [5418, ['public/apr-18', 'public/apr-19']],
      [5421, ['public/apr-21', 'public/apr-22']],
      [6426, ['nagisa', 'public/apr-25', 'public/apr-26']],
      [6444, ['nagisa', 'public/apr-26']],
      [7100, ['after-story', 'public/apr-20', 'public/apr-21']],
      [7500, ['misae', 'public/apr-20']],
      [7600, ['kappei', 'public/apr-21', 'public/apr-22', 'public/apr-23', 'public/apr-24']],
    ]),
  )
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
    ['seen4415', 'April 15', 'public/apr-15'],
    ['seen4420', 'Kotomi route', 'kotomi'],
    ['seen6426', 'Nagisa route', 'nagisa'],
    ['seen6444', 'Nagisa route', 'nagisa'],
    ['seen7100', 'AFTER STORY', 'after-story'],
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
