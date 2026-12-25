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
    assert.deepEqual(
      kotomiBad.conditionCards,
      [],
      'kotomi_0920 must omit kotomi_0650 because it can be bypassed via kotomi_0620 -> kotomi_0640',
    )

    const afterStoryGood = byId.get('after_story_0590')!
    assert.deepEqual(afterStoryGood.conditionCards, [{ cardId: 'after_story_0460', branchId: 'after_story_0470' }])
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

  test('preserves boundary-source choices and renders alternative paths for tomoyo_0470 and yukine_0600', () => {
    const tomoyoBad = byId.get('tomoyo_0470')!
    assert.equal(tomoyoBad.gates.length, 0, 'tomoyo_0470 has no single unconditional choice')
    assert.equal(tomoyoBad.alternatives?.length, 2)
    assert.ok(
      tomoyoBad.alternatives!.some((b) =>
        b.some((g) => g.kind === 'choice' && g.menuId === 'tomoyo_0340' && g.choiceIds.includes('tomoyo_0350')),
      ),
    )
    assert.ok(
      tomoyoBad.alternatives!.some((b) =>
        b.some((g) => g.kind === 'choice' && g.menuId === 'tomoyo_0440' && g.choiceIds.includes('tomoyo_0450')),
      ),
    )

    const yukineBad = byId.get('yukine_0600')!
    assert.equal(yukineBad.gates.length, 0, 'yukine_0600 has no single unconditional choice')
    assert.equal(yukineBad.alternatives?.length, 2)
    assert.ok(
      yukineBad.alternatives!.some((b) =>
        b.some((g) => g.kind === 'choice' && g.menuId === 'yukine_0500' && g.choiceIds.includes('yukine_0510')),
      ),
    )
    assert.ok(
      yukineBad.alternatives!.some((b) =>
        b.some((g) => g.kind === 'choice' && g.menuId === 'yukine_0530' && g.choiceIds.includes('yukine_0550')),
      ),
    )

    for (const lang of ['zh', 'en', 'ja'] as LangKey[]) {
      const core = guide.chunkValues(lang, 'core')
      const indexMap = new Map(Object.entries(guide.buildNodeIndex(lang)))
      const anyPrefix = core['endingSummary.anyPath'].split('{')[0]

      const tomoyoText = formatEndingSummary(tomoyoBad, lang, indexMap, core).text
      assert.ok(tomoyoText.includes(anyPrefix), `${lang}:tomoyo_0470 missing anyPath prefix: ${tomoyoText}`)
      assert.ok(tomoyoText.includes(indexMap.get('tomoyo_0350')!.text), `${lang}:tomoyo_0470 missing tomoyo_0350`)
      assert.ok(tomoyoText.includes(indexMap.get('tomoyo_0450')!.text), `${lang}:tomoyo_0470 missing tomoyo_0450`)

      const yukineText = formatEndingSummary(yukineBad, lang, indexMap, core).text
      assert.ok(yukineText.includes(anyPrefix), `${lang}:yukine_0600 missing anyPath prefix: ${yukineText}`)
      assert.ok(yukineText.includes(indexMap.get('yukine_0510')!.text), `${lang}:yukine_0600 missing yukine_0510`)
      assert.ok(yukineText.includes(indexMap.get('yukine_0550')!.text), `${lang}:yukine_0600 missing yukine_0550`)
    }

    // Synthetic regression: boundary sources outside the basin carrying pick and history gate
    const synthetic = projectEndingSummaries(
      {
        sections: ['s'],
        roots: { school: 'entry', after: 'entry' },
        nodes: [
          {
            id: 'entry',
            section: 0,
            edges: [{ to: 'src_pick' }, { to: 'src_gate' }],
          },
          {
            id: 'src_pick',
            section: 0,
            pick: ['menu_a', 'src_pick'],
            edges: [{ to: 'end_bad' }, { to: 'end_good' }],
          },
          {
            id: 'src_gate',
            section: 0,
            gates: [{ kind: 'history', key: 'menu_b', accepts: ['opt_b'] }],
            edges: [{ to: 'end_bad' }, { to: 'end_good' }],
          },
          { id: 'end_bad', section: 0, edges: [] },
          { id: 'end_good', section: 0, edges: [] },
        ],
        targets: [],
        questions: { menu_a: ['src_pick', 'other_a'], menu_b: ['opt_b', 'other_b'] },
        schoolClear: 1,
        replayClear: 43,
        spend: { flag: 32, enables: [] },
        clears: {},
      },
      [
        {
          sectionId: 's',
          nodes: [
            { id: 'end_bad', kind: 'quit', endingKind: 'bad' },
            { id: 'end_good', kind: 'quit', endingKind: 'good' },
          ],
        },
      ],
    )
    const badSummary = synthetic.find((s) => s.id === 'end_bad')!
    assert.equal(badSummary.alternatives?.length, 2)
    assert.ok(
      badSummary.alternatives!.some((b) =>
        b.some((g) => g.kind === 'choice' && g.menuId === 'menu_a' && g.choiceIds.includes('src_pick')),
      ),
      'must preserve b.from.pick when boundary source is outside the basin',
    )
    assert.ok(
      badSummary.alternatives!.some((b) =>
        b.some((g) => g.kind === 'choice' && g.menuId === 'menu_b' && g.choiceIds.includes('opt_b')),
      ),
      'must preserve b.from.gates when boundary source is outside the basin',
    )
  })

  test('separates alternative paths and conditional orb awards on After Story and Tomoyo endings', () => {
    const ushio = byId.get('after_story_1860')!
    assert.deepEqual(
      ushio.conditionCards,
      [],
      'after_story_1860 must not emit after_story_1620 as a single-polarity condition card when both Yes and No reach it',
    )
    assert.ok(
      !ushio.gates.some((g) => g.kind === 'choice' && g.menuId === 'after_story_1680'),
      'after_story_1860 must not present replay-only after_story_1680 choice as unconditional',
    )
    assert.equal(ushio.alternatives?.length, 2)
    assert.ok(
      ushio.alternatives!.some((b) => b.some((g) => g.kind === 'orbs' && g.exact === 13 && !g.matches)),
      'after_story_1860 alternatives must include the orbs != 13 path',
    )
    assert.ok(
      ushio.alternatives!.some((b) =>
        b.some(
          (g) => g.kind === 'choice' && g.menuId === 'after_story_1680' && g.choiceIds.includes('after_story_1700'),
        ),
      ),
      'after_story_1860 alternatives must include the replay menu choice path',
    )

    const naoyukiOrb = ushio.awards.find((a) => a.cardId === 'after_story_1760')!
    const fukoOrb = ushio.awards.find((a) => a.cardId === 'after_story_1830')!
    const koukoOrb = ushio.awards.find((a) => a.cardId === 'after_story_1840')!
    assert.equal(naoyukiOrb.firstClearOnly, true)
    assert.equal(naoyukiOrb.conditional, undefined)
    assert.equal(fukoOrb.conditional, true)
    assert.equal(fukoOrb.firstClearOnly, undefined)
    assert.equal(koukoOrb.conditional, true)
    assert.equal(koukoOrb.firstClearOnly, undefined)

    const trueEnd = byId.get('after_story_1740')!
    assert.ok(
      !trueEnd.gates.some((g) => g.kind === 'choice' && g.menuId === 'after_story_1680'),
      'after_story_1740 must not present replay-only after_story_1680 choice as unconditional',
    )
    assert.equal(trueEnd.alternatives?.length, 2)
    assert.ok(
      trueEnd.alternatives!.some((b) => b.some((g) => g.kind === 'clear' && g.flag === 43 && !g.matches)),
      'after_story_1740 alternatives must include the automatic first-clear path',
    )

    const tomoyoGood = byId.get('tomoyo_0950')!
    const misaeOrb = tomoyoGood.awards.find((a) => a.cardId === 'tomoyo_0930')!
    const tomoyoOrb = tomoyoGood.awards.find((a) => a.cardId === 'tomoyo_0940')!
    assert.equal(tomoyoOrb.firstClearOnly, true)
    assert.equal(tomoyoOrb.conditional, undefined)
    assert.equal(misaeOrb.conditional, true)
    assert.equal(misaeOrb.firstClearOnly, undefined)

    const kotomiBad = byId.get('kotomi_0920')!
    const afterStoryGood = byId.get('after_story_0590')!

    for (const lang of ['zh', 'en', 'ja'] as LangKey[]) {
      const core = guide.chunkValues(lang, 'core')
      const indexMap = new Map(Object.entries(guide.buildNodeIndex(lang)))
      const condPrefix = core['endingSummary.orbAwardConditional'].split('{')[0]
      const condCardPrefix = core['endingSummary.conditionCards'].split('{')[0]
      const anyPrefix = core['endingSummary.anyPath'].split('{')[0]

      const ushioText = formatEndingSummary(ushio, lang, indexMap, core).text
      assert.ok(ushioText.includes(anyPrefix), `${lang}:after_story_1860 missing anyPath clause: ${ushioText}`)
      assert.ok(ushioText.includes(indexMap.get('after_story_1700')!.text), `${lang}:after_story_1860 missing 1700`)
      assert.ok(
        !ushioText.includes(condCardPrefix),
        `${lang}:after_story_1860 should not list ambiguous 1620: ${ushioText}`,
      )
      assert.ok(ushioText.includes(condPrefix), `${lang}:after_story_1860 missing conditional orb clause: ${ushioText}`)

      const trueEndText = formatEndingSummary(trueEnd, lang, indexMap, core).text
      assert.ok(trueEndText.includes(anyPrefix), `${lang}:after_story_1740 missing anyPath clause: ${trueEndText}`)
      assert.ok(trueEndText.includes(indexMap.get('after_story_1690')!.text), `${lang}:after_story_1740 missing 1690`)
      assert.ok(
        trueEndText.includes(core['endingSummary.orbsExact'].replace('{count}', '13')),
        `${lang}:after_story_1740 missing 13 orbs requirement: ${trueEndText}`,
      )

      const kotomiText = formatEndingSummary(kotomiBad, lang, indexMap, core).text
      assert.ok(
        !kotomiText.includes(condCardPrefix),
        `${lang}:kotomi_0920 must not list bypassable kotomi_0650 as a universal condition: ${kotomiText}`,
      )
      assert.ok(
        kotomiText.includes(indexMap.get('kotomi_0690')!.text),
        `${lang}:kotomi_0920 must retain decisive choice kotomi_0690: ${kotomiText}`,
      )

      const akioText = formatEndingSummary(afterStoryGood, lang, indexMap, core).text
      assert.ok(
        akioText.includes(condCardPrefix),
        `${lang}:after_story_0590 missing conditionCards clause: ${akioText}`,
      )
      assert.ok(
        akioText.includes(`${indexMap.get('after_story_0460')!.text} → ${indexMap.get('after_story_0470')!.text}`),
        `${lang}:after_story_0590 must preserve universal Yes branch polarity (after_story_0460 → after_story_0470): ${akioText}`,
      )
    }
  })
})
