import assert from 'node:assert/strict'
import { test } from 'vitest'
import { describeSave } from '../../packages/web/src/steam-achievements.ts'

test('Steam reports current VM state independently of permanent achievements and imported choices', () => {
  const G = Array.from({ length: 1011 }, (_, i) => i)
  const report = () => describeSave({ kind: 'global', engine: 'siglus', G })
  assert.deepEqual(report().steamState, {
    comboCurrent: 23,
    extra: 34,
    ending: 44,
    finalFlag: 45,
    schoolF23: 50,
    schoolF610: 53,
    schoolF831: 54,
    achievementCount: 123,
    mode: 1007,
    comboBest: 1010,
  })
  assert.equal(describeSave({ kind: 'global', engine: 'reallive', G }).steamState, undefined)
  G[104] = 1
  assert.equal(report().steamAchievements?.ACH_FUKO, true)
  assert.equal(report().steamAchievements?.ACH_NAGISA, undefined)
  assert.ok(!report().import.achievements?.some(({ key }) => key === 'ach:ACH_FUKO'))
  G[23] = 0
  G[1010] = 64
  G[118] = 1
  assert.equal(report().steamState?.comboCurrent, 0)
  assert.ok(report().import.events.includes('64HIT'))
})

test('a cleared Steam save reads the entire walkthrough partition, excluding VM presentation and output', () => {
  const reads = new Set<number>()
  const G = new Proxy(new Array<number>(1602).fill(0), {
    get(values, key) {
      if (typeof key === 'string' && Number.isInteger(Number(key))) reads.add(Number(key))
      return Reflect.get(values, key)
    },
  })
  G[1] = G[57] = G[60] = G[51] = 1
  const answers = describeSave({ kind: 'global', engine: 'siglus', G }).import.schoolHistory
  assert.equal(answers?.nagisa_0110, 'nagisa_0120')
  assert.equal(answers?.nagisa_1250, null)
  assert.equal(answers?.nagisa_1280, 'nagisa_1280')
  const range = (start: number, end: number) => Array.from({ length: end - start + 1 }, (_, i) => start + i)
  assert.deepEqual(
    reads,
    new Set([
      ...range(0, 15),
      20,
      22,
      23,
      ...range(30, 35),
      ...range(42, 45),
      ...range(50, 63),
      ...range(101, 123),
      1007,
      1010,
    ]),
  )
})
