import assert from 'node:assert/strict'
import { test } from 'vitest'
import {
  applySaveImport,
  applySchoolHistoryImport,
  migrateProgress,
  reviewedSaveImport,
  saveChanges,
  summarizeSaveSync,
} from '@clannad/core/save'
import { describeSave, isFreshSave } from '../../packages/web/src/steam-achievements.ts'
import { steamKeys } from './save-fixture.ts'

const engines = ['siglus', 'reallive'] as const
const read = (engine: (typeof engines)[number], G: number[]) => describeSave({ engine, kind: 'global', G }).import

test('blank saves require known edition-specific progress, including add-only flags', () => {
  const G = new Array<number>(1011).fill(0)
  const report = (engine: (typeof engines)[number]) => describeSave({ engine, kind: 'global', G })
  for (const engine of engines) assert.ok(isFreshSave(report(engine)))

  G[101] = 2
  const partial = report('siglus')
  assert.equal(isFreshSave(partial), false)
  const before = ['ach:ACH_PROLOGUE']
  const after = applySaveImport(before, partial.import)
  assert.deepEqual(after, before)
  const sync = summarizeSaveSync(before, after, partial.import)
  assert.equal(sync.orbsAfter, 0)
  assert.equal(sync.schoolClearsCount, 0)
  assert.ok(isFreshSave(report('reallive')))
  G[101] = 0
  for (const engine of engines) {
    for (const flag of [1, 35, engine === 'reallive' ? 16 : 101]) {
      for (const value of [1, 2]) {
        G[flag] = value
        assert.equal(isFreshSave(report(engine)), false, engine + ' G[' + flag + ']=' + value)
      }
      G[flag] = 0
    }
  }
})

test('all binary school snapshots project the restored answers in priority order', () => {
  // SchoolArchive.pairs, restricted to the 11 slots used by the guide.
  // Imported binary snapshots need not be reachable in a fresh game.
  const slots = [51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63]
  const previous = { nagisa_0110: 'nagisa_0120', apr20_0210: 'apr20_0230' }
  for (let mask = 0; mask < 2 ** slots.length; mask++) {
    const G = new Array<number>(64).fill(0)
    G[1] = 1
    slots.forEach((slot, bit) => (G[slot] = (mask >> bit) & 1))
    const expected = {
      nagisa_1780: G[56] ? 'nagisa_1790' : 'nagisa_1800',
      apr20_0210: G[55] ? 'apr20_0220' : G[62] ? 'apr20_0230' : null,
      apr22_0180: G[52] ? 'apr22_0190' : 'apr22_0200',
      nagisa_0520: G[58] ? 'nagisa_0520' : null,
      apr22_0310: G[59] ? 'apr22_0320' : 'apr22_0330',
      apr23_1100: G[57] ? 'apr23_1110' : 'apr23_1120',
      nagisa_0110: G[60] ? 'nagisa_0120' : G[61] || G[57] ? 'nagisa_0130' : null,
      nagisa_0930: G[63] ? 'nagisa_0930' : null,
      nagisa_1250: G[51] && !G[60] ? 'nagisa_1250' : null,
      nagisa_1280: G[51] && G[60] ? 'nagisa_1280' : null,
    }
    for (const engine of engines) {
      const imported = read(engine, G)
      assert.deepEqual(applySchoolHistoryImport(previous, imported), expected)
    }
  }

  const restored = new Array<number>(64).fill(0)
  restored[1] = 1
  for (const flag of [1, ...slots]) {
    for (const bad of [undefined, -1, 0.5, 2]) {
      const G = restored.slice()
      if (bad === undefined) delete G[flag]
      else G[flag] = bad
      const imported = read('siglus', G)
      assert.equal(imported.schoolHistory, undefined)
      if (flag === 1) assert.ok(!imported.clears?.some((entry) => entry.flag === 1))
      assert.equal(applySchoolHistoryImport(previous, imported), previous)
    }
  }
  for (const clear of [0, 1]) {
    restored[1] = clear
    const imported = read('siglus', restored)
    assert.equal(applySchoolHistoryImport(previous, imported)?.apr20_0210, clear ? null : undefined)
    assert.equal(applySchoolHistoryImport(previous, reviewedSaveImport(imported, new Set(['clear:1']))), previous)
    const inspect = { ...imported, inspectOnly: true }
    assert.equal(applySchoolHistoryImport(previous, inspect), previous)
    assert.deepEqual(applySaveImport(['clear:1'], inspect), ['clear:1'])
  }
})

test('normalized imports replace the held balance exactly and preserve unrelated progress', () => {
  const unrelated = ['apr26_0010', 'FakeGF', 'ach:other']
  const orbs = (n: number) => Array.from({ length: n }, (_, i) => 'orb:' + (i + 1))
  for (let old = 0; old <= 13; old++) {
    const legacy = orbs(old).map((key) => key.replace('orb:', '光玉 '))
    const current = migrateProgress([...unrelated, ...legacy, ...orbs(old)])
    assert.deepEqual(current, [...unrelated, ...orbs(old)])
    assert.deepEqual(migrateProgress(current), current)
    for (const engine of engines) {
      for (const balance of [undefined, -1, 14, 1.5, ...Array.from({ length: 14 }, (_, i) => i)]) {
        const G: number[] = []
        if (balance !== undefined) G[0] = balance
        G[3] = 1
        G[32] = 1
        const imported = read(engine, G)
        const next = applySaveImport(current, imported)
        const held = balance === undefined || balance < 0 || balance > 13 || balance === 1.5 ? old : balance
        assert.deepEqual(next, [...unrelated, ...orbs(held), 'clear:3', 'clear:32'])
        assert.deepEqual(applySaveImport(next, imported), next)
      }
    }
  }
})

test('only the tape counter accepts clear values above one', () => {
  for (const value of [-1, 0, 0.5, 1, 2, 3, 4, 5, 6, 7, 8]) {
    const G: number[] = []
    G[20] = G[32] = value
    const imported = read('siglus', G)
    const tape = [1, 2, 3, 4, 5, 6, 7].includes(value)
    const expected = tape ? ['clear:20'] : []
    if (value === 1) expected.push('clear:32')
    assert.deepEqual(applySaveImport([], imported), expected)
    const previous = ['clear:20', 'clear:32']
    assert.deepEqual(applySaveImport(previous, imported).sort(), value === 0 ? [] : previous)
  }
})

test('edition-specific evidence updates shared chart marks only when verified', () => {
  const marks = ['after_story_1860', 'gunfight_0760', 'fujibayashi_0490', 'apr23_0560']
  for (const engine of engines) {
    const steam = engine === 'siglus'
    for (let mask = 0; mask < 128; mask++) {
      const G: number[] = []
      const [ushio, baseball, pcBaseball, pcRyou, steamBaseball, steamRyou, badEnd] = [
        35, 42, 17, 16, 119, 113, 122,
      ].map((flag, bit) => (G[flag] = (mask >> bit) & 1))
      const imported = read(engine, G)
      for (const prior of [[], marks]) {
        const expected = [
          ushio,
          baseball || (steam ? steamBaseball : pcBaseball),
          steam ? steamRyou : pcRyou || prior.length,
          steam ? badEnd : prior.length,
        ]
        const next = applySaveImport(prior, imported)
        assert.deepEqual(applySaveImport(next, imported), next)
        assert.deepEqual(next.sort(), marks.filter((_, i) => expected[i]).sort())
      }
    }
  }
  for (const bad of [undefined, -1, 2]) {
    const G: number[] = []
    if (bad !== undefined) G[35] = G[42] = G[16] = G[113] = G[122] = bad
    G[17] = G[119] = 0
    for (const engine of engines) assert.deepEqual(applySaveImport(marks, read(engine, G)), marks)
  }
  const G: number[] = []
  for (const mask of [0, 1, -1, 0x21000404]) {
    for (let i = 100; i <= 127; i++) G[i] = mask
    const imported = read('reallive', G)
    assert.deepEqual(applySaveImport([], imported), [])
    assert.deepEqual(applySaveImport([...steamKeys, ...marks, 'Master', '64HIT'], imported), [
      ...steamKeys,
      ...marks,
      'Master',
      '64HIT',
    ])
  }
})

test('an unknown RealLive high score cannot refute 64HIT or override a positive flag', () => {
  for (const score of [undefined, -1, NaN, 63.5, Infinity, 0, 63, 64, 65]) {
    const G: number[] = []
    if (score !== undefined) G[1010] = score
    for (const flag of [0, 1, 2]) {
      G[23] = flag
      const imported = read('reallive', G)
      const unlocked = flag === 1 || score === 64 || score === 65
      const locked = flag === 0 && (score === 0 || score === 63)
      assert.deepEqual(applySaveImport([], imported), unlocked ? ['64HIT'] : [])
      assert.deepEqual(applySaveImport(['64HIT'], imported), locked ? [] : ['64HIT'])
    }
  }
})

test('mixed known and unknown save facts update only their own keys', () => {
  const orbs = (n: number) => Array.from({ length: n }, (_, i) => 'orb:' + (i + 1))
  const values = [0, 1, 2] // Non-binary evidence is unknown.
  for (const engine of engines) {
    const steam = engine === 'siglus'
    const keys = ['clear:32', 'after_story_1860', steam ? 'ach:ACH_PROLOGUE' : 'fujibayashi_0490']
    for (const spend of values)
      for (const ending of values)
        for (const mark of values) {
          const G = new Array<number>(1011).fill(0)
          G[32] = spend
          G[35] = ending
          G[steam ? 101 : 16] = mark
          const facts = [spend, ending, mark]
          assert.equal(
            isFreshSave(describeSave({ engine, kind: 'global', G })),
            facts.every((v) => v === 0),
          )
          for (const [old, held] of [
            [13, 11],
            [1, 0],
          ]) {
            G[0] = held
            const imported = read(engine, G)
            for (const prior of [[], keys]) {
              const before = ['apr26_0010', ...orbs(old), ...prior]
              const expected = keys.filter(
                (key, i) => facts[i] === 1 || (prior.includes(key) && (facts[i] === 2 || (!steam && i === 2))),
              )
              const next = applySaveImport(before, imported)
              assert.deepEqual([...next].sort(), ['apr26_0010', ...orbs(held), ...expected].sort())
              assert.deepEqual(applySaveImport(next, imported), next)
            }
          }
        }
  }
})

test('reviewing a school overwrite binds the clear and its answers but leaves other changes independent', () => {
  const previous = { apr20_0210: null, nagisa_0520: 'nagisa_0520' }
  const before = ['clear:1', 'orb:1']
  const G = new Array<number>(64).fill(0)
  G[1] = G[55] = 1
  const imported = read('siglus', G)
  const changes = saveChanges(before, previous, imported)
  const school = changes.find((change) => change.key === 'clear:1')
  assert.ok(school?.kind === 'clear' && school.conflict)
  assert.deepEqual(
    school.answers.filter((a) => a.before !== undefined),
    [
      { question: 'apr20_0210', before: null, after: 'apr20_0220', observation: false },
      { question: 'nagisa_0520', before: 'nagisa_0520', after: null, observation: true },
    ],
  )
  for (const keep of [true, false]) {
    const reviewed = reviewedSaveImport(imported, new Set(keep ? ['clear:1'] : []))
    const answers = applySchoolHistoryImport(previous, reviewed)
    if (keep) assert.deepEqual(answers, previous)
    else {
      assert.equal(answers?.apr20_0210, 'apr20_0220')
      assert.equal(answers?.nagisa_0520, null)
    }
    const next = applySaveImport(before, reviewed)
    assert.deepEqual(next, ['clear:1'])
    assert.deepEqual(saveChanges(next, answers, reviewed), [])
  }
})
