import assert from 'node:assert/strict'
import { test } from 'vitest'
import type { NeutralNode, NeutralSection } from '@clannad/core/types'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { generateGraph } from '../planner/generate-planner.ts'
import { loadGuide } from '../planner/guide-loader.ts'
import { schemas } from '../planner/validate-fields.ts'
import { checkSkipCauses } from '../web/validate-skip-causes.ts'
import { buildNodeIndex, guide, sections } from './guide-fixture.ts'

const { graph: baselinePlanner } = generateGraph(guide)

test('deterministic outcomes partition reachable parent histories after regeneration', () => {
  function errors(mutate: (section: NeutralSection, child: NeutralNode) => void, day: string, id: string) {
    const input = loadGuide()
    const section = input.sections.get('public/apr-' + day)!
    mutate(
      section,
      section.nodes.find((n) => n.id === id)!,
    )
    const { graph, source } = generateGraph(input)
    const failures: string[] = []
    checkSkipCauses(input.skipCauses, source, graph, (ok, message) => {
      if (!ok) failures.push(message)
    })
    return failures.join('\n')
  }
  const narrow = errors(
    (_, child) => {
      delete child.choiceRef
      delete child.includesSkipped
      child.skippedOnly = true
    },
    '18',
    'apr18_0780',
  )
  assert.match(narrow, /uncovered parent history .*apr18_0770.*apr18_0780.*witness.*"apr18_0520":"apr18_0540"/)
  const deleted = errors(
    (section, child) => {
      section.edges = section.edges.filter((e) => e.to !== child.id)
    },
    '15',
    'apr15_0240',
  )
  assert.match(
    deleted,
    /uncovered parent history .*apr15_0230.*detachedOutcomes.*apr15_0240.*witness.*"apr15_0140":"apr15_0160"/,
  )
  const overlap = errors(
    (_, child) => {
      child.choiceRef = { sectionId: 'public/apr-15', nodeId: 'apr15_0150' }
    },
    '15',
    'apr15_0240',
  )
  assert.match(overlap, /conflicting outcomes .*apr15_0230.*apr15_0240.*apr15_0250.*witness.*"apr15_0140":"apr15_0150"/)
  const plain = errors(
    (_, child) => {
      delete child.choiceRef
      delete child.includesSkipped
    },
    '18',
    'apr18_0780',
  )
  assert.match(plain, /absent-only badge accepts an answer .*apr18_0770.*apr18_0780.*witness.*apr18_0540/)
})

test('every skipped condition branch has verified incoming paths', () => {
  assert.deepEqual(new Set(baselinePlanner.sections), new Set(sections.map((section) => section.sectionId)))
  assert.equal(baselinePlanner.sections.length, 24)
  const data = structuredClone(guide.skipCauses)
  const verify = (rendered?: ReturnType<typeof checkSkipCauses>['paths'], graph = baselinePlanner) =>
    checkSkipCauses(data, sections, graph, (ok, message) => assert.ok(ok, message), rendered)
  const { paths, ...counts } = verify()
  assert.equal(counts.branches, Object.keys(paths).length)
  assert.equal(counts.sources, Object.keys(data.causes).length)
  const conditions = sections.flatMap((s) => s.nodes).filter((n) => n.kind === 'condition')
  assert.equal(counts.coverage.formulas, conditions.filter((n) => n.conditionFormula).length)
  assert.equal(
    counts.coverage.directMenus,
    conditions.filter((n) => n.conditionRef && baselinePlanner.questions[n.conditionRef.nodeId]).length,
  )
  assert.deepEqual(paths.kappei_0110.items.map((row) => row.nodeId).sort(), [
    'apr23_0950',
    'apr23_0990',
    'apr24_0610',
    'apr24_0650',
  ])
  const nested = paths.apr24_0650
  const [first, ...rest] = nested.items
  const project = (items: typeof rest) => verify({ ...paths, apr24_0650: { ...nested, items } })
  assert.throws(
    () => project([{ ...first, parentId: rest[0].parentId }, ...rest]),
    /apr24_0650: incompatible skip path/,
  )
  assert.throws(() => project([first, first, ...rest]), /apr24_0650: duplicate skip path/)
  assert.throws(() => project(rest), /apr24_0650: missing skip path /)
  const node = (id: string) => sections.flatMap((s) => s.nodes).find((n) => n.id === id)!
  assert.equal(paths.gunfight_0460.source, 'apr24_0380')
  assert.equal(node('gunfight_0440').choiceRef?.nodeId, 'apr24_0400')
  const trigger = node('gunfight_0370')
  const absentOnly = node('gunfight_0380')
  assert.ok(trigger.choiceRef && !trigger.includesSkipped && !trigger.routeBadges.length)
  trigger.routeBadges.push(...absentOnly.routeBadges)
  assert.throws(verify, /skip belongs to the absent-only sibling/)
  trigger.routeBadges.pop()
  // Keep the null-only edge while claiming the badge also covers an answer.
  assert.ok(absentOnly.skippedOnly && !absentOnly.choiceRef && !absentOnly.includesSkipped)
  absentOnly.includesSkipped = true
  assert.throws(
    () => verify(undefined, generateGraph(guide).graph),
    /gunfight_0380: mixed badge lacks an answer for gunfight_0080/,
  )
  delete absentOnly.includesSkipped
  for (const lang of searchLocales) {
    const index = buildNodeIndex(lang)
    for (const { expr } of Object.values(data.causes))
      for (const { ref, parentId } of expr.items) {
        for (const id of [parentId, ref.nodeId]) {
          assert.equal(index[id].sectionId, ref.sectionId)
          assert.ok(index[id].text.trim(), lang + ' skip link ' + id)
        }
      }
  }
  const impossible = node('tomoyo_0750')
  impossible.routeBadges.push({ side: 'right', effect: 'untrigger', key: 'not-triggered' })
  assert.throws(verify, /tomoyo_0750: unreachable skipped menu/)
  // The regenerated choice gate accepts null, but no skipped history reaches this condition.
  impossible.includesSkipped = true
  assert.throws(() => verify(undefined, generateGraph(guide).graph), /tomoyo_0750: unreachable skipped menu/)
  delete impossible.includesSkipped
  impossible.routeBadges.pop()
  const incompatible = data.causes.apr22_0730.bypasses!.find((b) => b.nodeId === 'apr22_0710')!
  const branch = paths.apr23_0990
  assert.throws(
    () => verify({ ...paths, apr23_0990: { ...branch, items: [...branch.items, incompatible] } }),
    /apr23_0990: incompatible skip path apr22_0710/,
  )
  assert.throws(() => verify({ ...paths, apr23_0990: { ...branch, items: [] } }), /missing skip paths/)
  for (const [source, cause] of Object.entries(data.causes)) {
    if (!cause.bypasses) continue
    for (const [i, row] of cause.bypasses.entries()) {
      cause.bypasses.splice(i, 1)
      assert.throws(verify, new RegExp(source + ': missing bypass ' + row.parentId + '→' + row.nodeId))
      cause.bypasses.splice(i, 0, row)
    }
  }
  const third = data.causes.apr23_1000.bypasses!
  third.push({ parentId: 'apr23_0530', nodeId: 'apr23_0540' })
  assert.throws(verify, /invalid bypass/)
  third.pop()
  const help = data.causes.apr22_0500.bypasses![0]
  help.nodeId = 'apr22_0480'
  assert.throws(verify, /invalid bypass/)
  help.nodeId = 'apr22_0490'
  const cause = data.causes.after_story_0820
  delete data.causes.after_story_0820
  assert.throws(verify, /after_story_1170: missing skip cause/)
  data.causes.after_story_0820 = cause
  cause.expr.items[0] = data.causes.after_story_0110.expr.items[0]
  assert.throws(verify, /after_story_0820: uncovered skip path/)
  cause.expr.items = []
  assert.equal(schemas.skipCauses.safeParse(data).success, false)
})
