import type { History } from '@clannad/core/planner-transition'
import assert from 'node:assert/strict'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { test } from 'vitest'
import { generateGraph, historySets, verifyForks } from '../planner/generate-planner.ts'
import { createPathPlanner } from '@clannad/core/path-planner'
import type { Gate, PlannerNode, PlannerGraph } from '@clannad/core/planner-types'
import type { NeutralSection } from '@clannad/core/types'
import { plannerClearKey, setOrbCount } from '@clannad/core/save'
import { guide } from './guide-fixture.ts'
import { data } from './planner-snapshot.ts'
import { planner, fixture } from './planner-fixture.ts'

test('a resume needs one run through both sides of a diamond', () => {
  const gate = (value: string): Gate => ({ kind: 'history', key: 'X', accepts: [value] })
  const graph = fixture([
    { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    ...['A', 'B'].map((id): PlannerNode => ({ id, section: 0, pick: ['X', id], edges: [{ to: 'join' }] })),
    { id: 'join', section: 0, edges: [{ to: 'start', gates: [gate('A')] }] },
    { id: 'start', section: 0, edges: [{ to: 'end', gates: [gate('B')] }] },
    { id: 'end', section: 0, edges: [] },
  ])
  const game = createPathPlanner(graph)
  assert.equal(game.plan('end', []).status, 'unavailable')
  for (const current of [{}, { X: 'A' }, { X: 'B' }, { X: null }] as History[]) {
    assert.equal(game.resume('end', [], { start: 'start', current }).status, 'unavailable')
  }
  graph.nodes[4].edges[0].gates = [gate('A')]
  assert.equal(createPathPlanner(graph).resume('end', [], { start: 'start', current: { X: 'A' } }).status, 'reachable')
})

test('unresolved predicates remain conditional and a relaxed blocker never produces a path', () => {
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'end', unresolved: true }] },
    { id: 'end', section: 0, edges: [] },
  ])
  const conditional = createPathPlanner(graph).plan('end', [])
  assert.equal(conditional.status, 'conditional')
  assert.equal(conditional.conditions[0].branch, 'end')
  graph.nodes[0].gates = [{ kind: 'clear', flag: 1, matches: true }]
  const blocked = createPathPlanner(graph).plan('end', [])
  assert.equal(blocked.status, 'blocked')
  assert.deepEqual(blocked.path, [])
})

test('additional menu guards distinguish occurrences and live choice negation uses the question domain', () => {
  function occurrence(taken: boolean) {
    const input = loadGuide((file) => {
      const raw = readGuideJson(file)
      if (file === 'menus.json') {
        const table = raw as typeof guide.menuTable
        const pair = table.bindings.filter((b) => b.scriptMenuId === '1417:75' && b.role === 'live-choice')
        for (const [i, b] of pair.entries()) {
          b.scope = pair[0].scope
          b.additionalScope = [{ scene: 'seen0417.ss', line: 1, taken: i === 0 || taken }]
        }
      }
      return raw
    })
    const { graph } = generateGraph(input)
    return ['apr17_0440', 'apr17_0530'].map((id) => graph.nodes.find((n) => n.id === id)!.pick![0])
  }
  assert.deepEqual(occurrence(true), ['apr17_0420', 'apr17_0420'])
  assert.deepEqual(occurrence(false), ['apr17_0420', 'apr17_0510'])
  const original = generateGraph(guide).graph
  assert.ok(!data.nodes.find((n) => n.id === 'apr24_0400')!.seen)
  const skipped = (graph: PlannerGraph) =>
    graph.nodes.find((n) => n.id === 'gunfight_0430')!.edges.find((e) => e.to === 'gunfight_0460')!.gates
  assert.deepEqual(original.nodes.find((n) => n.id === 'gunfight_0440')!.gates, [
    { kind: 'history', key: 'apr24_0380', accepts: ['apr24_0400'], school: undefined },
  ])
  assert.deepEqual(skipped(original), [{ kind: 'history', key: 'apr24_0380', accepts: [null], school: undefined }])

  // Negating one answer also accepts the other answer, unlike an absent-only branch.
  const input = loadGuide((file) => {
    const raw = readGuideJson(file)
    if (file === 'sections/gunfight.json') {
      const { nodes } = raw as NeutralSection
      nodes.find((n) => n.id === 'gunfight_0430')!.conditionRef!.nodeId = 'apr24_0400'
      delete nodes.find((n) => n.id === 'gunfight_0460')!.skippedOnly
    }
    return raw
  })
  assert.deepEqual(skipped(generateGraph(input).graph), [
    { kind: 'history', key: 'apr24_0380', accepts: ['apr24_0390', null], school: undefined },
  ])
})

test('a dropped Library guard contradicts the two-option Steam occurrence', () => {
  const menu = 'apr18_0290'
  const occurrence = guide.menuTable.bindings.find((b) => b.scriptMenuId === '0418:389')!
  const combo = planner.plan('tomoyo_0520', [plannerClearKey(15)])
  const prefix = combo.path.slice(0, combo.choices.find((step) => step.menu === menu)!.visit)
  const current = Object.fromEntries(
    prefix.flatMap((id) => {
      const pick = data.nodes.find((n) => n.id === id)!.pick
      return pick ? [pick] : []
    }),
  )
  function check(graph: PlannerGraph) {
    const { guards, matches } = historySets(graph)
    const visible = graph.nodes.find((n) => n.id === menu)!.edges.filter((e) => matches(guards(e.gates), [], current))
    assert.deepEqual([...new Set(visible.map((e) => e.to))].sort(), occurrence.choiceNodes)
  }
  check(data)
  const changed = structuredClone(data)
  delete changed.nodes.find((n) => n.id === menu)!.edges.find((e) => e.to === 'apr18_0300')!.gates
  assert.throws(() => check(changed))
})

test('a repeat award cannot justify crossing an orb threshold at a fork', () => {
  const graph = fixture([
    { section: 0, id: 'X', menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    { section: 0, id: 'A', pick: ['X', 'A'], edges: [{ to: 'end' }] },
    { section: 0, id: 'B', pick: ['X', 'B'], edges: [{ to: 'step' }] },
    { section: 0, id: 'step', award: { flag: 1, orbs: 1 }, edges: [{ to: 'other' }] },
    {
      section: 0,
      id: 'other',
      edges: [],
      gates: [{ kind: 'progress', matches: true, requirement: { kind: 'orbs', minimum: 11 } }],
    },
    { section: 0, id: 'end', edges: [] },
  ])
  graph.targets.push({ id: 'other', kind: 'good' })
  const sets = historySets(graph)
  const wins = sets.analyze('X', 'B', 'other', []).success
  assert.ok(sets.matches(wins, setOrbCount([], 10)))
  assert.ok(!sets.matches(wins, setOrbCount([plannerClearKey(1)], 10)))
  const forks = verifyForks(graph, [
    {
      menu: 'X',
      section: 'school',
      scope: 'in-route',
      arms: [
        { choice: 'A', targets: ['end'], paths: {} },
        { choice: 'B', targets: ['other'], paths: {} },
      ],
    },
  ])
  assert.deepEqual(forks.A.end, [])
})

function checkAwards(graph: PlannerGraph) {
  const parents = (id: string) => graph.nodes.filter((n) => n.edges.some((e) => e.to === id))
  for (const card of graph.nodes) {
    if (!card.award) continue
    const { flag, orbs } = card.award
    if (!orbs) {
      // Ending clears are idempotent writes, never first-only entrances.
      assert.ok(!card.gates?.some((g) => g.kind === 'clear' && g.flag === flag), card.id)
      continue
    }
    assert.ok(
      card.gates?.some((g) => g.kind === 'clear' && g.flag === flag && !g.matches),
      card.id,
    )
    for (const parent of parents(card.id)) {
      const bypass = parent.edges.find(
        (e) => e.to !== card.id && e.gates?.some((g) => g.kind === 'clear' && g.flag === flag && g.matches),
      )
      if (bypass) {
        assert.deepEqual(bypass.gates, [{ kind: 'clear', flag, matches: true }], card.id)
        assert.ok(
          card.edges.some((e) => e.to === bypass.to),
          card.id,
        )
        continue
      }
      const forks = parents(parent.id)
      assert.ok(forks.length, card.id)
      for (const fork of forks) {
        assert.ok(
          fork.edges.some(
            (e) => e.to === parent.id && e.gates?.some((g) => g.kind === 'clear' && g.flag === flag && !g.matches),
          ),
          card.id,
        )
        assert.ok(
          fork.edges.some(
            (e) =>
              e.to !== parent.id &&
              e.gates?.length === 1 &&
              e.gates[0].kind === 'clear' &&
              e.gates[0].flag === flag &&
              e.gates[0].matches,
          ),
          card.id,
        )
      }
    }
  }
}

test('every persistent award has an owned continuation independent of other flags', () => {
  checkAwards(data)
  for (const misae of [false, true])
    for (const owned of [false, true])
      for (const tomoyo of [false, true]) {
        const progress = [misae && 13, owned && 31, tomoyo && 3].flatMap((f) => (f ? [plannerClearKey(f)] : []))
        const plan = planner.plan('tomoyo_0950', progress, { start: 'tomoyo_0880' })
        assert.equal(plan.path.at(-1), 'tomoyo_0950')
        assert.equal(plan.path.includes('tomoyo_0930'), misae && !owned)
        assert.equal(plan.path.includes('tomoyo_0940'), !tomoyo)
      }
})

test('Kyou recovery respects earlier answers even when an intervening menu was not recorded', () => {
  const start = 'apr16_0410',
    target = 'fujibayashi_0680'
  const current = { apr15_0020: 'apr15_0040' }
  const gate = { kind: 'history' as const, key: 'apr16_0080', accepts: ['apr16_0090'] }
  assert.ok(planner.canSkipHistory(gate, start, [], { current }))
  assert.ok(!planner.canSkipHistory(gate, start, [], { current: { apr15_0020: 'apr15_0030' } }))
  assert.ok(!planner.canRecordHistory(gate, 'apr16_0090', start, [], { current }))
  for (const answers of [
    current,
    { ...current, apr16_0080: null },
    { ...current, apr15_0140: 'apr15_0150', apr16_0080: 'apr16_0090' },
  ]) {
    const history = { start, current: answers }
    const plan = planner.plan(target, [], history)
    assert.equal(plan.status, 'unavailable')
    assert.deepEqual(plan.choices, [])
    assert.deepEqual(planner.rewind(target, [], history)?.accepts, ['apr15_0030'])
  }
})

test('public menus across days reject mutually exclusive earlier answers', () => {
  const menus = data.nodes.filter(
    (n) =>
      n.menu &&
      data.sections[n.section].startsWith('public/') &&
      n.section > data.nodes.find((x) => x.id === 'apr16_0080')!.section,
  )
  const game = createPathPlanner({ ...data, targets: menus.map((n) => ({ id: n.id, kind: 'event' })) })
  const current = { apr15_0020: 'apr15_0040', apr16_0080: 'apr16_0090' }
  assert.ok(new Set(menus.map((n) => n.section)).size >= 9)
  for (const { id } of menus) {
    assert.equal(game.resume(id, [], { start: id, current }).status, 'unavailable', id)
  }
})
