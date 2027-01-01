import assert from 'node:assert/strict'
import { test } from 'vitest'
import { formatEndingSummary } from '@clannad/core/ending-projection'
import { formatOrbBound } from '@clannad/core/condition-formula'
import type { EndingSummaryProjection } from '@clannad/core/planner-types'
import { localizedNodeIndexes } from '../planner/guide-index.ts'
import { guide } from './guide-fixture.ts'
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

test('scoped condition cards are deduplicated in ending summaries without stripping planner data', () => {
  const fuuko = data.endingSummaries.find((s) => s.id === 'fuuko_1700')!
  assert.deepEqual(fuuko.conditionCards, [{ cardId: 'fuuko_1660', branchId: 'fuuko_1670', alternative: 2 }])

  const afterStory = data.endingSummaries.find((s) => s.id === 'after_story_1860')!
  assert.deepEqual(afterStory.conditionCards, [
    { cardId: 'after_story_1620', branchId: 'after_story_1630', alternative: 0 },
    { cardId: 'after_story_1620', branchId: 'after_story_1640', alternative: 1 },
  ])

  const indexes = localizedNodeIndexes(guide, data.endingSummaries)
  for (const lang of ['en', 'zh', 'ja'] as const) {
    const core = guide.chunkValues(lang, 'core')

    const fuukoMeta = indexes[lang].fuuko_1700.endingMeta!
    const fuukoRefs = new Set(
      fuukoMeta.guideNoteSegments!.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [])),
    )
    assert.ok(fuukoRefs.has('apr25_0110') && fuukoRefs.has('apr25_0120'), lang)
    assert.ok(!fuukoRefs.has('fuuko_1660') && !fuukoRefs.has('fuuko_1670'), lang)
    assert.ok(!fuukoMeta.guideNote!.includes(core['formula.and']), lang)

    const afterStoryMeta = indexes[lang].after_story_1860.endingMeta!
    const afterStoryRefs = new Set(
      afterStoryMeta.guideNoteSegments!.flatMap((s) =>
        s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [],
      ),
    )
    for (const id of [
      'after_story_1620',
      'after_story_1630',
      'after_story_1640',
      'after_story_1680',
      'after_story_1700',
    ]) {
      assert.ok(afterStoryRefs.has(id), `${lang} missing ${id}`)
    }
    assert.ok(!afterStoryMeta.guideNote!.includes(formatOrbBound(core, 'notExact', 13)), lang)
    const armLines = afterStoryMeta.guideNote!.split('\n').filter((line) => line.startsWith('– '))
    assert.equal(armLines.length, 2, lang)
    assert.ok(!armLines[0].includes(core['formula.and']), `${lang} arm 1 should not repeat orb gate`)
    assert.ok(armLines[1].includes(core['formula.and']), `${lang} arm 0 should keep choice and orb condition`)
  }
})

test('scoped choice deduplication only applies to single-choice gates and scoped orb deduplication handles positive bounds', () => {
  const core = guide.chunkValues('en', 'core')
  const summary: EndingSummaryProjection = {
    id: 'end',
    sectionId: 'test',
    endingKind: 'ending',
    gates: [],
    alternatives: [
      [{ kind: 'choice', menuId: 'menu1', choiceIds: ['c1', 'c2'] }],
      [{ kind: 'choice', menuId: 'menu1', choiceIds: [null, 'c1'] }],
      [{ kind: 'orbs', minimum: 5, matches: true }],
    ],
    conditionCards: [
      { cardId: 'cond1', branchId: 'br1', alternative: 0 },
      { cardId: 'cond1', branchId: 'br1', alternative: 1 },
      { cardId: 'orbCard', branchId: 'orbYes', alternative: 2 },
    ],
    awards: [],
  }
  const index = new Map([
    ['menu1', { text: 'Menu 1', sectionId: 'test', kind: 'selection' }],
    ['c1', { text: 'Choice 1', sectionId: 'test', kind: 'option' }],
    ['c2', { text: 'Choice 2', sectionId: 'test', kind: 'option' }],
    ['cond1', { text: 'Check Menu 1', sectionId: 'test', kind: 'condition', conditionRef: { nodeId: 'menu1' } }],
    ['br1', { text: 'Picked 1', sectionId: 'test', kind: 'selection', choiceRef: { nodeId: 'c1' } }],
    [
      'orbCard',
      {
        text: 'Orb Check',
        sectionId: 'test',
        kind: 'condition',
        conditionFormula: { kind: 'orbs' as const, minimum: 5 },
      },
    ],
    ['orbYes', { text: 'Yes', sectionId: 'test', kind: 'selection' }],
  ])

  const { text, segments } = formatEndingSummary(summary, [summary], 'en', index, core)
  const armLines = text.split('\n').filter((line) => line.startsWith('– '))
  assert.equal(armLines.length, 3)
  assert.ok(armLines[0].includes('Check Menu 1'), 'multi-choice gate should keep scoped condition card')
  assert.ok(armLines[1].includes('Check Menu 1'), 'skip-optional gate should keep scoped condition card')
  assert.ok(!armLines[2].includes(formatOrbBound(core, 'minimum', 5)), 'positive orb gate should be deduplicated')
  const refs = new Set(segments.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [])))
  assert.ok(refs.has('orbCard') && refs.has('orbYes'))
})
