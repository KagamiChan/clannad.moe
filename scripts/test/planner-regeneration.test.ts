import assert from 'node:assert/strict'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { test } from 'vitest'
import { generateGraph, generatePlanner, historySets } from '../planner/generate-planner.ts'
import { createPathPlanner } from '@clannad/core/path-planner'
import type { Gate, PlannerGraph } from '@clannad/core/planner-types'
import { plannerClearKey, setOrbCount } from '@clannad/core/save'
import { guide } from './guide-fixture.ts'
import { data } from './planner-snapshot.ts'

test('regeneration rejects a reversed first-award guard and incompatible hidden prefix', () => {
  const changed = loadGuide()
  const condition = changed.sections.get('tomoyo')!.nodes.find((n) => n.id === 'tomoyo_0931')!
  assert.ok(
    condition.kind === 'condition' &&
      condition.conditionFormula?.kind === 'not' &&
      condition.conditionFormula.expr.kind === 'flag',
  )
  condition.conditionFormula = condition.conditionFormula.expr
  assert.throws(() => generatePlanner(changed), /Missing save-point path for tomoyo_0940/)

  // The start requires continuing the courtyard conversation. Neither
  // that answer nor the intervening concern menu was supplied by the player.
  const id = 'apr16_0420'
  for (const answer of ['apr15_0150', 'apr15_0160']) {
    const gate: Gate = { kind: 'history', key: 'apr15_0140', accepts: [answer] }
    const engine = createPathPlanner({ ...data, targets: [{ id, kind: 'event', routes: [[gate]] }] })
    const history = { start: 'apr16_0410' }
    const expected = answer === 'apr15_0150' ? 'unavailable' : 'reachable'
    assert.equal(engine.plan(id, [], history).status, expected)
    assert.equal(engine.resume(id, [], history).status, expected)
  }
})

test('planner regeneration follows the checked unlock snapshot after a change and reset', () => {
  const original = [1, 2, 3, 4, 5, 6, 9, 12, 13, 15, 30, 31]
  const modified = [1, 3, 4, 5, 6, 9, 12, 13, 15, 30, 31]
  function verify(input: typeof guide, graphs: PlannerGraph[], expected: number[], locked: number | undefined) {
    assert.deepEqual(
      input.saves.clears.flatMap((c) => ('unlock' in c && c.unlock ? [c.flag] : [])),
      expected,
    )
    for (const graph of graphs) {
      const root = graph.nodes.find((n) => n.id === graph.roots.after)!
      assert.deepEqual(
        root.gates,
        expected.map((flag) => ({ kind: 'clear', flag, matches: true })),
      )
      assert.equal(createPathPlanner(graph).requirements(modified.map(plannerClearKey)).locked, locked)
    }
  }
  const changed = loadGuide((file) => {
    if (file === 'planner-preferences.json')
      return { ...guide.preferences, schoolOrder: guide.preferences.schoolOrder.filter((flag) => flag !== 2) }
    if (file !== 'save-bindings.json') return readGuideJson(file)
    const saves = readGuideJson(file) as typeof guide.saves
    const clear = saves.clears.find((c) => c.flag === 2)!
    assert.ok('unlock' in clear)
    delete clear.unlock
    return saves
  })
  verify(changed, [generateGraph(changed).graph], modified, undefined)
  verify(guide, [generateGraph(guide).graph, data], original, 11)
})

test('school transfer analysis and fallback use the same checked ending', () => {
  const changed = loadGuide((file) => {
    if (file !== 'save-bindings.json') return readGuideJson(file)
    const saves = readGuideJson(file) as typeof guide.saves
    saves.school.requires = 6
    return saves
  })
  const gate = { kind: 'history', school: true, key: 'nagisa_1780', accepts: ['nagisa_1790'] } as const
  for (const input of [changed, guide]) {
    const { graph } = generateGraph(input)
    const sets = historySets(graph)
    const expected = input === guide
    assert.equal(sets.reachable(graph.roots.after, sets.equals(gate.key, gate.accepts[0])), expected)
    for (const transfers of [undefined, sets.schoolTransfers()]) {
      const game = createPathPlanner({ ...graph, transfers })
      assert.equal(
        game.canRecordHistory({ ...gate, accepts: [...gate.accepts] }, gate.accepts[0], undefined, []),
        expected,
      )
    }
  }
})

test('replay, orb, spend and event targets follow a replacement catalog', () => {
  const input = loadGuide((file) => {
    if (file === 'planner-preferences.json')
      return {
        ...guide.preferences,
        afterOrbOrder: guide.preferences.afterOrbOrder.map((flag) => (flag === 33 ? 34 : flag)),
      }
    if (file === 'save-bindings.json') {
      const saves = readGuideJson(file) as typeof guide.saves
      saves.clears.find((c) => c.flag === 43)!.flag = 44
      saves.clears.find((c) => c.flag === 33)!.flag = 34
      saves.clears.find((c) => c.kind === 'spend')!.enables = [34, 10]
      saves.events.find((e) => e.key === 'Master')!.key = 'changed'
      return saves
    }
    if (file === 'sections/after-story.json' || file === 'sections/fuuko.json') {
      const section = readGuideJson(file) as import('@clannad/core/node-schema').StoredSection
      for (const award of section.clearAwards ?? []) if (award.flag === 33) award.flag = 34
      const rewriteFormulaFlags = (expr: import('@clannad/core/types').ConditionFormula) => {
        if (expr.kind === 'flag' && expr.flag === 33) expr.flag = 34
        else if (expr.kind === 'not') rewriteFormulaFlags(expr.expr)
        else if ('items' in expr) expr.items.forEach(rewriteFormulaFlags)
      }
      for (const node of section.nodes) {
        const guard = node.persistentGuard
        if (guard?.kind === 'flag' && guard.flag === 43) guard.flag = 44
        if (node.conditionFormula) rewriteFormulaFlags(node.conditionFormula)
        if (node.progressRequirement?.kind === 'event') node.progressRequirement.key = 'changed'
      }
      return section
    }
    return readGuideJson(file)
  })
  const compiled = generatePlanner(input)
  assert.equal(compiled.replayClear, 44)
  assert.ok(compiled.savePoints.some((p) => p.menu === 'after_story_1680' && p.replay))
  assert.equal(compiled.targets.find((t) => t.id === 'fuuko_0850')?.eventKey, 'changed')
  assert.equal(compiled.targets.find((t) => t.id === 'after_story_1830')?.flag, 34)
  const game = createPathPlanner(compiled)
  const ready = setOrbCount(['clear:2'], 1)
  assert.equal(game.needsWish(['clear:34']), false)
  assert.equal(game.needsWish([...ready, 'clear:34', 'clear:10']), false)
  assert.equal(game.needsWish([...ready, 'clear:34']), true)
  assert.equal(game.needsWish([...ready, 'clear:33', 'clear:10']), true)
})
