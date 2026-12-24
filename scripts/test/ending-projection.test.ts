import assert from 'node:assert/strict'
import { describe, test } from 'vitest'
import {
  endingSummaryNodeRefs,
  formatEndingSummary,
  projectEndingSummaries,
} from '../../packages/core/src/ending-projection.ts'
import type { LangKey } from '../../packages/core/src/language.ts'
import { generatePlanner } from '../planner/generate-planner.ts'
import { loadGuide } from '../planner/guide-loader.ts'

describe('ending summary projection', () => {
  const guide = loadGuide()
  const planner = generatePlanner(guide)
  const summaries = planner.endingSummaries ?? []
  const byId = new Map(summaries.map((s) => [s.id, s]))

  test('projects all 51 ending targets matching every endingMeta node', () => {
    const endingMetaIds = [...guide.nodeIndex.values()]
      .filter(({ node }) => Boolean(node.endingMeta))
      .map(({ node }) => node.id)
      .sort()
    assert.equal(endingMetaIds.length, 51)
    assert.deepEqual(summaries.map((s) => s.id).sort(), endingMetaIds)
    assert.equal(summaries.filter((s) => s.endingKind === 'wish').length, 2)
    assert.deepEqual(
      summaries
        .filter((s) => s.endingKind === 'wish')
        .map((s) => s.id)
        .sort(),
      ['nagisa_1330', 'nagisa_1360'],
    )
    // Deterministic re-projection produces identical output
    const reprojected = projectEndingSummaries(planner, guide.sections.values())
    assert.deepEqual(reprojected, summaries)
  })

  test('captures awards, spend wishes, repeat-only, replay branch, and condition cards', () => {
    const nagisaGood = byId.get('nagisa_2010')!
    assert.equal(nagisaGood.endingKind, 'good')
    assert.ok(nagisaGood.awards.some((a) => a.cardId === 'nagisa_2010' && a.flag === 1 && a.orbs === 0))

    const tomoyoGood = byId.get('tomoyo_0950')!
    assert.equal(tomoyoGood.endingKind, 'good')
    assert.ok(tomoyoGood.awards.some((a) => a.cardId === 'tomoyo_0940' && a.orbs === 1 && a.firstClearOnly))

    const spendWish = byId.get('nagisa_1330')!
    assert.equal(spendWish.endingKind, 'wish')
    assert.ok(spendWish.awards.some((a) => a.cardId === 'nagisa_1330' && a.orbs === -1 && a.spend))

    const sunoharaRepeat = byId.get('sunohara_0570')!
    assert.equal(sunoharaRepeat.repeatOnlyFlag, 9)

    const afterStoryReplay = byId.get('after_story_1740')!
    assert.equal(afterStoryReplay.replayBranchFlag, planner.replayClear)
    assert.ok(
      !afterStoryReplay.gates.some((g) => g.kind === 'clear' && g.flag !== planner.replayClear),
      'After Story endings must not leak the 12 School Life section-entry unlock gates',
    )

    const kotomiBad = byId.get('kotomi_0920')!
    assert.ok(kotomiBad.conditionCards.includes('kotomi_0650'))

    const afterStoryGood = byId.get('after_story_0590')!
    assert.ok(afterStoryGood.conditionCards.includes('after_story_0460'))
    assert.ok(afterStoryGood.awards.some((a) => a.cardId === 'after_story_0560' && a.flag === 7 && a.firstClearOnly))
  })

  test('formats localized summaries with valid refs and no unresolved placeholders', () => {
    for (const lang of ['zh', 'en', 'ja'] as LangKey[]) {
      const core = guide.chunkValues(lang, 'core')
      const indexMap = new Map(Object.entries(guide.buildNodeIndex(lang)))

      for (const summary of summaries) {
        const formatted = formatEndingSummary(summary, lang, indexMap, core)
        assert.ok(formatted.text.length > 0, `${lang}:${summary.id} empty text`)
        assert.ok(!/\{[a-zA-Z0-9_]+\}/.test(formatted.text), `${lang}:${summary.id} unresolved placeholder`)
        for (const nodeId of endingSummaryNodeRefs(summary)) {
          assert.ok(guide.owners.has(nodeId), `${summary.id} ref ${nodeId} must exist`)
        }
        for (const seg of formatted.segments ?? []) {
          if (seg.kind === 'ref') {
            assert.ok(seg.text.length > 0, `${lang}:${summary.id} empty ref text`)
            if (seg.ref.kind === 'node') {
              assert.ok(guide.owners.has(seg.ref.nodeId), `${lang}:${summary.id} unknown node ${seg.ref.nodeId}`)
            }
          }
        }
      }

      if (lang === 'en') {
        const wishFormatted = formatEndingSummary(byId.get('nagisa_1330')!, lang, indexMap, core)
        assert.ok(!wishFormatted.text.includes('1 Light Orbs'), wishFormatted.text)
      }
    }
  })
})
