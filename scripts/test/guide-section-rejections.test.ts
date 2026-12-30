import assert from 'node:assert/strict'
import { test } from 'vitest'
import type { NeutralSection } from '@clannad/core/types'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { validateLocalesAndUi } from '../web/validate-guide.ts'
import { collect, guide, menuTable, rejectGuide } from './guide-fixture.ts'
import { data as planner } from './planner-snapshot.ts'

test('ending metadata require complete bindings and valid localized labels', () => {
  const file = 'sections/after-story.json'
  const section = guide.sections.get('after-story')!
  const ending = section.nodes.find((n) => n.id === guide.saveEnding)!
  const meta = ending.endingMeta!
  const reject = (change: object, reason: RegExp) =>
    rejectGuide(file, { ...section, nodes: section.nodes.map((n) => (n === ending ? { ...n, ...change } : n)) }, reason)

  for (const [endingMeta, reason] of [
    [{ safeTagId: 'missing' }, /safeTagId/],
    [{ ...meta, guideNoteId: `node.${ending.id}.guideNote` }, /Unrecognized key/],
    [{ ...meta, guideNoteRefs: [] }, /Unrecognized key/],
    [undefined, /Expected one writable RealLive ending with metadata/],
  ] as const)
    reject({ endingMeta }, reason)

  const path = 'locales/en/' + file
  for (const key of ['node.missing.safeTag', `node.${ending.id}.guideNote`]) {
    const chunk = readGuideJson(path) as { values: Record<string, string> }
    chunk.values[key] = 'Orphan'
    rejectGuide(path, chunk, /unowned node label/)
  }
  for (const value of [undefined, '  ', '<red>']) {
    const chunk = readGuideJson(path) as { values: Record<string, string> }
    if (value === undefined) delete chunk.values[meta.safeTagId]
    else chunk.values[meta.safeTagId] = value
    rejectGuide(path, chunk, /invalid .*Id|locale key mismatch/)
  }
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
  const [{ choiceId, ...lockout }] = guide.nodeIndex.get('apr20_0120')!.node.endingExclusions!
  reject(choiceId!, { endingExclusions: [lockout] }, /duplicates an ending exclusion/)
  reject(
    'after_story_1540',
    { comment: { optionGroups: [], selectRefs: [{ kind: 'node', sectionId: 'nagisa', nodeId: 'nagisa_1600' }] } },
    /Manual summary references/,
  )
  for (const id of 'nagisa_0290 nagisa_0390 nagisa_0950 apr18_0770 sunohara_0180 sunohara_0210'.split(' ')) {
    reject(
      id,
      { comment: { summaryId: 'node.' + id + '.comment.summary', optionGroups: [] } },
      /Derived summary has a manual owner/,
    )
  }
  for (const id of [
    'apr16_0410',
    'apr18_0140',
    'apr18_0150',
    'apr19_0330',
    'apr20_0330',
    'apr20_0360',
    'apr20_0780',
    'apr22_0500',
    'apr24_0490',
  ]) {
    const comment = guide.nodeIndex.get(id)!.node.comment
    const field = id === 'apr20_0780' || id === 'apr24_0490' ? 'summary' : 'select'
    reject(
      id,
      { comment: { ...comment, [field + 'Id']: 'node.' + id + '.comment.' + field } },
      /Derived (select|summary) has a manual owner/,
    )
  }
  reject(
    'apr20_0360',
    { comment: { summaryId: 'node.apr20_0360.comment.summary', optionGroups: [] } },
    /Derived summary has a manual owner/,
  )
  reject('apr18_0300', { requiresClause: 'empty-classroom' }, /Wrong availability clause/)
  reject('apr18_0310', { requiresClause: undefined }, /Wrong availability clause/)
  const lunch = guide.nodeIndex.get('apr18_0770')!.node.conditionFormula!
  reject(
    'apr18_0770',
    { conditionFormula: { ...lunch, contextChoice: 'apr18_0470' } },
    /Context choice must be a direct alternative/,
  )
  const checklist = structuredClone(guide.nodeIndex.get('apr23_0500')!.node.conditionFormula!)
  if (checklist.kind !== 'all') throw Error('Missing checklist')
  const pair = checklist.items.find((item) => item.kind === 'any')
  if (pair?.kind !== 'any') throw Error('Missing reference-room pair')
  pair.contextChoice = 'apr18_0590'
  reject('apr23_0500', { conditionFormula: checklist }, /Wrong reference-room date/)
  const table = structuredClone(menuTable)
  const availability = table.bindings.find((b) => b.scriptMenuId === '0422:914' && b.scope?.taken)!.availability
  if (availability?.kind !== 'all') throw Error('Missing conditional menu')
  availability.routes = ['nagisa']
  rejectGuide('menus.json', table, /Route label disagrees/)
  const guard = guide.nodeIndex.get('tomoyo_0900')!.node.persistentGuard!
  const misaeBase = {
    titleId: 'node.misae_0020.comment.title',
    summaryId: 'node.misae_0020.comment.summary',
    optionGroups: [],
  }
  const misaeQuiz = guide.sections.get('misae')!.nodes.find((n) => n.id === 'misae_0020')!.shrinkingQuiz!
  const manualRule = [{ kind: 'require', textId: 'node.fuuko_1600.comment.summary' }]
  const apr18Comment = guide.nodeIndex.get('apr18_0290')!.node.comment!
  const routeCondition = structuredClone(guide.nodeIndex.get('apr21_0560')!.node.conditionFormula!)
  if (routeCondition.kind !== 'any' || routeCondition.items[0].kind !== 'all') throw Error('Missing route condition')
  routeCondition.items[0].routes = ['nagisa']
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
    ['misae_0020', { comment: { ...misaeBase, cautionId: 'node.misae_0020.comment.caution' } }, /shrinkingQuiz/],
    ['misae_0020', { asideNoteIds: ['node.misae_0020.aside.0'] }, /shrinkingQuiz/],
    [
      misaeQuiz.menus[1],
      { routeGuidance: guide.nodeIndex.get('apr15_0110')!.node.routeGuidance },
      /shrinkingQuiz node .*routeGuidance/,
    ],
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
    ['apr18_0290', { comment: { ...apr18Comment, rules: manualRule } }, /Unrecognized key/],
    ['apr21_0560', { conditionFormula: routeCondition }, /Route label disagrees/],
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

test('orb tags and Illusionary World counts cannot detach from their checked inputs', () => {
  for (const [file, key, slot, wrong] of [
    ['after-story', 'after_story_0590.safeTag', '{minimum}', '{exact}'],
    ['after-story', 'after_story_1740.safeTag', '{exact}', '{minimum}'],
    ['public/apr-15', 'apr15_0320.comment.summary', '{school}', '{total}'],
  ]) {
    const path = 'locales/en/sections/' + file + '.json'
    const chunk = readGuideJson(path) as { values: Record<string, string> }
    const id = 'node.' + key
    chunk.values[id] = chunk.values[id].replaceAll(slot, wrong)
    rejectGuide(path, chunk, /Missing .* in en node\./)
  }
})

test('endingExclusion.route rejects invalid top-level routes and same-chapter routes', () => {
  const runWithRoute = (index: number, route: string) => {
    const file = 'sections/nagisa.json'
    const mutated = loadGuide((path) => {
      const raw = readGuideJson(path)
      if (path !== file) return raw
      const section = raw as NeutralSection
      const node = section.nodes.find((n) => n.id === 'nagisa_1630')!
      node.endingExclusions![index].route = route
      return section
    })
    return collect((check) => validateLocalesAndUi(mutated, planner, process.cwd(), check))
  }

  const invalidRouteErrors = runWithRoute(1, 'koumura')
  assert.ok(
    invalidRouteErrors.some((msg) => /endingExclusion route koumura .*not a valid top-level route/.test(msg)),
    `Expected invalid top-level route error, got: ${invalidRouteErrors.join('; ')}`,
  )
  assert.ok(
    invalidRouteErrors.some((msg) => /endingExclusion route koumura .*has no localized route text/.test(msg)),
    `Expected missing localized route text error, got: ${invalidRouteErrors.join('; ')}`,
  )

  const sameChapterErrors = runWithRoute(0, 'nagisa')
  assert.ok(
    sameChapterErrors.some((msg) => /endingExclusion route nagisa must differ from section route nagisa/.test(msg)),
    `Expected same-chapter route error, got: ${sameChapterErrors.join('; ')}`,
  )
})
