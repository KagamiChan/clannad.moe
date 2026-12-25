import assert from 'node:assert/strict'
import { test } from 'vitest'
import { data } from './planner-snapshot.ts'

test('an ending may bypass a condition even when only one arm reaches it', () => {
  const ending = data.endingSummaries!.find((summary) => summary.id === 'kotomi_0920')!
  assert.deepEqual(ending.conditionCards, [])
  const choice = ending.gates.find((gate) => gate.kind === 'choice' && gate.menuId === 'kotomi_0680')
  assert.deepEqual(choice, { kind: 'choice', menuId: 'kotomi_0680', choiceIds: ['kotomi_0690'] })
})

test('separate replay alternatives and conditional awards from first-clear awards', () => {
  const ending = data.endingSummaries!.find((summary) => summary.id === 'after_story_1860')!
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
  assert.equal(ending.awards.find((award) => award.cardId === 'after_story_1760')?.firstClearOnly, true)
})

test('a decisive earlier check survives the later branch into the baseball ending', () => {
  const ending = data.endingSummaries!.find((summary) => summary.id === 'gunfight_0760')!
  const answers = ending.gates.flatMap((gate) => (gate.kind === 'choice' ? gate.choiceIds : []))
  assert.ok(answers.includes('gunfight_0580') && answers.includes('gunfight_0640'))
})
