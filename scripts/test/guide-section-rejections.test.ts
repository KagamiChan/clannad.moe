import { test } from 'vitest'
import type { NeutralSection } from '@clannad/core/types'
import { readGuideJson } from '../planner/guide-loader.ts'
import { guide, rejectGuide } from './guide-fixture.ts'

test('ending metadata require complete bindings and valid localized labels', () => {
  const file = 'sections/after-story.json'
  const section = guide.sections.get('after-story')!
  const ending = section.nodes.find((n) => n.id === guide.saveEnding)!
  const meta = ending.endingMeta!
  const reject = (change: object, reason: RegExp) =>
    rejectGuide(file, { ...section, nodes: section.nodes.map((n) => (n === ending ? { ...n, ...change } : n)) }, reason)

  for (const [endingMeta, reason] of [
    [{ safeTagId: 'missing', guideNoteId: 'missing' }, /safeTagId/],
    [{ safeTagId: meta.safeTagId }, /guideNoteId/],
    [{ ...meta, extra: 'extra' }, /Unrecognized key/],
    [{ ...meta, guideNoteRefs: [] }, /Too small|>=1/],
    [
      { ...meta, guideNoteRefs: [{ kind: 'node', sectionId: 'after-story', nodeId: 'missing' }] },
      /dangling ending guideNote reference/,
    ],
    [
      { ...meta, guideNoteRefs: [{ kind: 'route', routeId: 'missing', effect: 'enter' }] },
      /unknown route in guideNote/,
    ],
    [
      { ...meta, guideNoteRefs: [{ kind: 'route', routeId: 'nagisa', effect: 'enter', color: 'red' }] },
      /Unrecognized key/,
    ],
    [
      { ...meta, guideNoteRefs: [{ kind: 'node', sectionId: 'yukine', nodeId: 'yukine_0010' }] },
      /invalid guideNote reference/,
    ],
    [undefined, /Expected one writable RealLive ending with metadata/],
  ] as const)
    reject({ endingMeta }, reason)

  const path = 'locales/en/' + file
  for (const field of ['safeTag', 'guideNote']) {
    const chunk = readGuideJson(path) as { values: Record<string, string> }
    chunk.values['node.missing.' + field] = 'Orphan'
    rejectGuide(path, chunk, /unowned node label/)
  }
  for (const key of [meta.safeTagId, meta.guideNoteId]) {
    for (const value of [undefined, '  ', '<red>']) {
      const chunk = readGuideJson(path) as { values: Record<string, string> }
      if (value === undefined) delete chunk.values[key]
      else chunk.values[key] = value
      rejectGuide(path, chunk, /invalid .*Id|locale key mismatch/)
    }
  }
  const outOfRange = readGuideJson(path) as { values: Record<string, string> }
  outOfRange.values[meta.guideNoteId] = `Use {0} and {${meta.guideNoteRefs!.length}}.`
  rejectGuide(path, outOfRange, /out-of-range guideNote placeholder/)
  const unused = readGuideJson(path) as { values: Record<string, string> }
  unused.values[meta.guideNoteId] = 'Plain text without placeholder.'
  rejectGuide(path, unused, /unused guideNoteRefs\[0\]/)
})

test('checked section resolution rejects conflicting rule and ending declarations', () => {
  function reject(id: string, patch: object, pattern: RegExp) {
    const file = 'sections/' + guide.owners.get(id)! + '.json'
    const raw = readGuideJson(file) as NeutralSection
    Object.assign(
      raw.nodes.find((n) => n.id === id)!,
      patch,
    )
    rejectGuide(file, raw, pattern)
  }
  const guard = guide.nodeIndex.get('tomoyo_0900')!.node.persistentGuard!
  const misaeBase = {
    titleId: 'node.misae_0020.comment.title',
    summaryId: 'node.misae_0020.comment.summary',
    optionGroups: [],
  }
  const misaeQuiz = guide.sections.get('misae')!.nodes.find((n) => n.id === 'misae_0020')!.shrinkingQuiz!
  const manualRule = [{ kind: 'require', textId: 'node.fuuko_1600.comment.summary' }]
  const apr18Comment = guide.nodeIndex.get('apr18_0290')!.node.comment!
  const progressRequirement = { kind: 'orbs', minimum: 11 }
  const cases: Array<[string, object, RegExp]> = [
    ['nagisa_0390', { conditionMatch: { kind: 'inverted' } }, /Redundant/],
    [
      'tomoyo_0900',
      { persistentGuard: { ...guard, absent: undefined }, conditionMatch: { kind: 'inverted' } },
      /Redundant/,
    ],
    ['nagisa_1671', { conditionMatch: { kind: 'inverted' } }, /Redundant/],
    ['after_story_0460', { progressRequirement }, /Unexpected progressRequirement on condition/],
    [
      'after_story_0460',
      { conditionFormula: undefined, progressRequirement },
      /Unexpected progressRequirement on condition/,
    ],
    ['after_story_0460', { conditionFormula: { kind: 'orbs', minimum: 1, maximum: 2 } }, /orb bound/],
    [
      'kotomi_0650',
      { conditionFormula: { kind: 'atLeast', minimum: 2, items: [{ kind: 'flag', flag: 1 }] } },
      /Minimum/,
    ],
    [
      'kotomi_0650',
      {
        comment: {
          summaryId: 'node.kotomi_0650.comment.summary',
          optionGroups: [],
          rules: [{ kind: 'checklist', textId: 'node.kotomi_0650.comment.rule.0' }],
        },
      },
      /Formula and manual rules conflict/,
    ],
    [
      'misae_0020',
      { comment: { ...misaeBase, rules: [{ kind: 'case', textId: 'node.misae_0020.comment.rule.0' }] } },
      /shrinkingQuiz/,
    ],
    ['misae_0020', { comment: { ...misaeBase, cautionId: 'node.misae_0020.comment.caution' } }, /shrinkingQuiz/],
    ['misae_0020', { asideNoteIds: ['node.misae_0020.aside.0'] }, /shrinkingQuiz/],
    [
      'misae_0020',
      { shrinkingQuiz: { ...misaeQuiz, goodEnding: misaeQuiz.badEnding, badEnding: misaeQuiz.goodEnding } },
      /invalid shrinkingQuiz endings/,
    ],
    ['apr14_0050', { conditionFormula: { kind: 'flag', flag: 999 } }, /Unknown persistent flag/],
    ['nagisa_0980', { conditionMatch: undefined }, /stage outcome/],
    ['apr23_0560', { endingKind: undefined }, /endingKind/],
    ['apr23_0560', { endingKind: 'unknown' }, /endingKind/],
    ['apr23_0560', { presentation: 'bad' }, /endingKind/],
    ['nagisa_0390', { endingKind: 'bad' }, /endingKind/],
    ['apr18_0300', { requiresClause: 'missing' }, /Unknown clause/],
    [
      'fuuko_1600',
      { comment: { ...guide.nodeIndex.get('fuuko_1600')!.node.comment!, rules: manualRule } },
      /legacy allowlist|Formula and manual rules conflict/,
    ],
    [
      'nagisa_0290',
      { comment: { ...guide.nodeIndex.get('nagisa_0290')!.node.comment!, rules: manualRule } },
      /legacy allowlist|Formula reference and manual rules conflict/,
    ],
    [
      'apr18_0290',
      {
        comment: {
          ...apr18Comment,
          rules: [...apr18Comment.rules!, { kind: 'case', textId: 'node.apr18_0290.comment.rule.0' }],
        },
      },
      /legacy allowlist/,
    ],
    [
      'apr14_0050',
      {
        comment: {
          summaryId: 'node.apr14_0050.text',
          cautionId: 'node.apr14_0050.text',
          optionGroups: [],
          rules: [{ kind: 'case', textId: 'node.apr14_0050.text' }],
        },
      },
      /legacy allowlist|Formula and manual rules conflict/,
    ],
    ['kotomi_0650', { conditionBasis: 'sourceGuard' }, /conditionBasis cannot be declared alongside/],
    ['after_story_0460', { conditionBasis: 'sourceGuard' }, /conditionBasis cannot be declared alongside/],
    [
      'kotomi_0650',
      { conditionFormula: undefined, conditionMatch: undefined },
      /Expected conditionRef, conditionFormula, or conditionBasis/,
    ],
    ['fuuko_1600', { formulaRef: { sectionId: 'fuuko', nodeId: 'missing_node' } }, /does not exist/],
    ['fuuko_1600', { formulaRef: { sectionId: 'nagisa', nodeId: 'nagisa_1600' } }, /same section/],
    ['nagisa_0290', { formulaRef: { sectionId: 'nagisa', nodeId: 'nagisa_0300' } }, /displayable conditionFormula/],
    ['fuuko_1600', { formulaRef: { sectionId: 'fuuko', nodeId: 'fuuko_1630' } }, /displayable conditionFormula/],
    [
      'fuuko_1690',
      { formulaRef: { sectionId: 'fuuko', nodeId: 'fuuko_1660' } },
      /cascade|downstream outcome|branches/i,
    ],
  ]
  for (const [id, patch, pattern] of cases) reject(id, patch, pattern)

  const atLeast = structuredClone(guide.sections.get(guide.owners.get('apr15_0080')!)!)
  Object.assign(atLeast.nodes.find((n) => n.id === 'apr15_0080')!.comment!.optionGroups[0], {
    eventNoteId: 'node.apr15_0080.comment.optionNote.0',
  })
  rejectGuide('sections/' + atLeast.sectionId + '.json', atLeast, /eventNoteId/)

  const orphanPath = 'locales/en/sections/public/apr-15.json'
  const orphan = readGuideJson(orphanPath) as { values: Record<string, string> }
  orphan.values['node.apr15_0170.comment.optionNote.0'] = 'Stale'
  rejectGuide(orphanPath, orphan, /obsolete option note/)
})
