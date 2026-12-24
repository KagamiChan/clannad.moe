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
        assert.ok(wishFormatted.text.includes('Fuko’s True Ending'), wishFormatted.text)
        assert.ok(wishFormatted.text.includes('Fuko’s Good Ending 1'), wishFormatted.text)
        assert.ok(wishFormatted.text.includes('Fuko’s Good Ending 2'), wishFormatted.text)
      }
    }
  })

  test('omits non-global boundary orb gate from Ushio Ending and formats orbsNotExact accurately', () => {
    const ushio = byId.get('after_story_1860')!
    assert.ok(
      !ushio.gates.some((g) => g.kind === 'orbs'),
      'after_story_1860 must not claim an unconditional orbs requirement when replay reaches it with 13 orbs',
    )
    assert.equal(ushio.replayBranchFlag, planner.replayClear)

    for (const lang of ['zh', 'en', 'ja'] as LangKey[]) {
      const core = guide.chunkValues(lang, 'core')
      const indexMap = new Map(Object.entries(guide.buildNodeIndex(lang)))
      const formatted = formatEndingSummary(ushio, lang, indexMap, core)
      const requiresPrefix = core['endingSummary.requires'].split('{')[0]
      assert.ok(
        !formatted.text.includes(requiresPrefix),
        `${lang}:after_story_1860 should not have a global Requires clause: ${formatted.text}`,
      )

      const syntheticNotExact = formatEndingSummary(
        {
          id: 'after_story_1860',
          sectionId: 'after-story',
          endingKind: 'ending',
          gates: [{ kind: 'orbs', exact: 13, matches: false }],
          conditionCards: [],
          awards: [],
        },
        lang,
        indexMap,
        core,
      )
      if (lang === 'en') assert.ok(syntheticNotExact.text.includes('not exactly 13 Light Orbs'), syntheticNotExact.text)
      if (lang === 'zh') assert.ok(syntheticNotExact.text.includes('并非恰好 13 颗'), syntheticNotExact.text)
      if (lang === 'ja') assert.ok(syntheticNotExact.text.includes('ちょうど13個ではない'), syntheticNotExact.text)
    }
  })

  test('renders shared clearTargets alternatives and dominating route choices', () => {
    for (const wishId of ['nagisa_1330', 'nagisa_1360']) {
      const wish = byId.get(wishId)!
      const clearGate = wish.gates.find((g) => g.kind === 'clear' && g.flag === 2)
      assert.ok(clearGate && clearGate.kind === 'clear')
      assert.deepEqual(clearGate.targetIds, ['fuuko_1700', 'fuuko_1860', 'fuuko_1870'])
    }

    for (const endingId of ['kappei_0250', 'kappei_0270']) {
      const summary = byId.get(endingId)!
      assert.ok(
        summary.gates.some(
          (g) => g.kind === 'choice' && g.menuId === 'kappei_0180' && g.choiceIds.includes('kappei_0200'),
        ),
        `${endingId} must include dominating choice kappei_0180 -> kappei_0200`,
      )
    }
  })
})
