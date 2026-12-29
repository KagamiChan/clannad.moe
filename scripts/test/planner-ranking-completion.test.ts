import type { StoredSection } from '@clannad/core/node-schema'
import { createRecommendations } from '../../packages/web/src/planner-recommendations.ts'
import assert from 'node:assert/strict'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { test } from 'vitest'
import { deriveCompletionKeys, generateGraph } from '../planner/generate-planner.ts'
import { createPathPlanner } from '@clannad/core/path-planner'
import type { PlannerData } from '@clannad/core/planner-types'
import { plannerClearKey } from '@clannad/core/save'
import { data } from './planner-snapshot.ts'
import { guide } from './guide-fixture.ts'

test('completion ignores replay eligibility and isolates shared endings', () => {
  const changed = loadGuide((file) => {
    const raw = readGuideJson(file)
    if (file === 'save-bindings.json') {
      const replay = (raw as typeof guide.saves).clears.find((c) => c.kind === 'clear' && c.replay)!
      assert.equal(replay.flag, 43)
      replay.flag = 44
    }
    if (file.startsWith('sections/'))
      for (const node of (raw as StoredSection).nodes) {
        const guard = node.persistentGuard
        if (guard?.kind === 'flag' && guard.flag === 43) guard.flag = 44
      }
    return raw
  })
  const { graph } = generateGraph(changed)
  const snapshot: PlannerData = {
    ...graph,
    completionKeys: deriveCompletionKeys(graph, changed),
    preferences: changed.preferences,
    campaignPolicy: data.campaignPolicy,
    saveDates: {},
    savePoints: [],
    saveRequirements: {},
    saveChoices: {},
  }
  const { isCompleted } = createRecommendations(snapshot, createPathPlanner(snapshot))
  const target = (id: string) => snapshot.targets.find((t) => t.id === id)!
  const replay = target('after_story_1740')
  assert.deepEqual(snapshot.completionKeys[replay.id], ['ach:ACH_TRUE_END'])
  assert.ok(isCompleted(replay, ['ach:ACH_TRUE_END']))
  assert.ok(!isCompleted(replay, [plannerClearKey(44)]))
  assert.ok(!isCompleted(replay, [plannerClearKey(43)]))
  assert.ok(!isCompleted(target('fuuko_1860'), [plannerClearKey(2), 'fuuko_1870']))
  assert.ok(isCompleted(target('fuuko_1870'), ['fuuko_1870']))
})

test('orb completion follows the unconditional award, preserving separate ending flags', () => {
  const summaries = structuredClone(data.endingSummaries)
  const tomoyo = summaries.find((s) => s.id === 'tomoyo_0950')!
  const first = tomoyo.awards.find((a) => a.flag === 3)!
  const optional = tomoyo.awards.find((a) => a.flag === 31)!
  assert.deepEqual(data.completionKeys[tomoyo.id], ['clear:3'])
  delete first.firstClearOnly
  first.conditional = true
  const keys = () => deriveCompletionKeys({ targets: data.targets, endingSummaries: summaries }, guide)
  assert.deepEqual(keys()[tomoyo.id], [tomoyo.id])
  delete optional.conditional
  optional.firstClearOnly = true
  assert.deepEqual(keys()[tomoyo.id], ['clear:31'])
  assert.deepEqual(data.completionKeys.yukine_0620, ['clear:6'])
  assert.deepEqual(data.completionKeys.after_story_1860, ['after_story_1860'])
})
