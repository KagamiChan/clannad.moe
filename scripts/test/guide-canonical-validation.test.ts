import assert from 'node:assert/strict'
import { describe, test } from 'vitest'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import type { Check } from '../planner/validate-fields.ts'
import {
  validateDateTransitions,
  validateEventMarks,
  validateLocalesAndUi,
  validateManifestAndRoutes,
  validateManualJumps,
  validateReferencesAndCanonicalCounts,
  validateSectionStructure,
  validateSteamAndPlanner,
} from '../web/validate-guide.ts'
import { data as planner } from './planner-snapshot.ts'

const guide = loadGuide()
const rootDir = process.cwd()

function assertValid(run: (check: Check) => void): void {
  const errors: string[] = []
  run((condition, message) => {
    if (!condition) errors.push(message)
  })
  assert.equal(errors.length, 0, `${errors.length} validation failure(s):\n  - ${errors.join('\n  - ')}`)
}

describe('canonical guide validation', () => {
  test('manifest and canonical routes', () => {
    assertValid((check) => validateManifestAndRoutes(guide, check))
  })

  test('per-section structure, jumps, DAG acyclicity, and subgraphs', () => {
    assertValid((check) => validateSectionStructure(guide, check))
  })

  test('commentary/aside references, canonical counts, and terminal route exits', () => {
    assertValid((check) => validateReferencesAndCanonicalCounts(guide, check))
  })

  test('date transitions and milestone reachability', () => {
    assertValid((check) => validateDateTransitions(guide, check))
  })

  test('manual contents jump targets', () => {
    assertValid((check) => validateManualJumps(guide, check))
  })

  test('event marks', () => {
    assertValid((check) => validateEventMarks(guide, check))
  })

  test('Steam choices, skip causes, achievements, and condition formulas', () => {
    assertValid((check) => validateSteamAndPlanner(guide, planner, check))
  })

  test('locale key parity and UI message catalogs', () => {
    assertValid((check) => validateLocalesAndUi(guide, planner, rootDir, check))
  })

  test('rejects manual script notes on conditions and merged options at the schema boundary', () => {
    for (const id of ['kotomi_0650', 'fuuko_0090']) {
      assert.throws(
        () =>
          loadGuide((file) => {
            if (file !== 'menus.json') return readGuideJson(file)
            const table = readGuideJson(file) as { nodes: Record<string, object> }
            table.nodes[id] = { ...table.nodes[id], scriptNoteId: 'node.fuuko_0150.scriptNote' }
            return table
          }),
        /scriptNoteId/,
      )
    }
  })
})
