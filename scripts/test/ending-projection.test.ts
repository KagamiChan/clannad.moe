import assert from 'node:assert/strict'
import { test } from 'vitest'
import { data } from './planner-snapshot.ts'

test('an ending may bypass a condition even when only one arm reaches it', () => {
  const ending = data.endingSummaries.find((summary) => summary.id === 'kotomi_0920')!
  assert.deepEqual(ending.conditionCards, [])
  const choice = ending.gates.find((gate) => gate.kind === 'choice' && gate.menuId === 'kotomi_0680')
  assert.deepEqual(choice, { kind: 'choice', menuId: 'kotomi_0680', choiceIds: ['kotomi_0690'] })
})

test('separate replay alternatives and conditional awards from first-clear awards', () => {
  const ending = data.endingSummaries.find((summary) => summary.id === 'after_story_1860')!
  assert.ok(
    ending.gates.every(
      (gate) => gate.kind !== 'orbs' && !(gate.kind === 'choice' && gate.menuId === 'after_story_1680'),
    ),
  )
  assert.deepEqual(ending.alternatives, [
    [{ kind: 'choice', menuId: 'after_story_1680', choiceIds: ['after_story_1700'] }],
    [{ kind: 'orbs', exact: 13, matches: false }],
  ])
  assert.deepEqual(
    ending.awards.filter((award) => award.conditional).map((award) => award.cardId),
    ['after_story_1830', 'after_story_1840'],
  )
  for (const award of ending.awards.filter((a) => a.conditional)) {
    assert.deepEqual(award.via, [
      ['after_story_1770', 'after_story_1780'],
      ['after_story_1800', 'after_story_1810'],
    ])
  }
  assert.equal(ending.awards.find((award) => award.cardId === 'after_story_1760')?.firstClearOnly, true)
})

test('a decisive earlier check survives the later branch into the baseball ending', () => {
  const ending = data.endingSummaries.find((summary) => summary.id === 'gunfight_0760')!
  const answers = ending.gates.flatMap((gate) => (gate.kind === 'choice' ? gate.choiceIds : []))
  assert.ok(answers.includes('gunfight_0580') && answers.includes('gunfight_0640'))
})

test('a hallway call on any available day counts, including the optional third day', () => {
  const calls = data.endingSummaries.find((s) => s.id === 'fuuko_1860')!.alternatives!
  assert.deepEqual(
    calls.map((branch) => branch.map((g) => g.kind === 'choice' && g.choiceIds)),
    [[['apr23_0940']], [['apr24_0210']], [['apr25_0120']]],
  )
  const missed = data.endingSummaries.find((s) => s.id === 'fuuko_1850')!.alternatives!
  assert.deepEqual(
    missed
      .filter((branch) => branch.length > 1)
      .map((branch) => branch.flatMap((g) => (g.kind === 'choice' ? g.choiceIds.filter(Boolean) : []))),
    [
      ['apr23_0950', 'apr24_0220', 'apr24_0800'],
      ['apr23_0950', 'apr24_0220', 'apr25_0130'],
    ],
  )
})

test('a prior ending can unlock an optional orb on another route', () => {
  const ending = data.endingSummaries.find((s) => s.id === 'tomoyo_0950')!
  const award = ending.awards.find((a) => a.cardId === 'tomoyo_0930')
  assert.equal(award?.conditional, true)
  assert.equal(award?.requiredEnding, 'misae_0140')
  assert.deepEqual(award?.via, [
    ['tomoyo_0840', 'tomoyo_0850'],
    ['tomoyo_0870', 'tomoyo_0880'],
  ])
})

test('losing the basketball match does not require seeing the final shot menu', () => {
  const ending = data.endingSummaries.find((s) => s.id === 'nagisa_1710')!
  assert.deepEqual(ending.gates, [{ kind: 'choice', menuId: 'nagisa_1630', choiceIds: [null, 'nagisa_1640'] }])
  assert.deepEqual(ending.conditionCards, [{ cardId: 'nagisa_1660', branchId: 'nagisa_1670' }])
})
