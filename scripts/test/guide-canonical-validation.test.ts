import assert from 'node:assert/strict'
import { describe, test } from 'vitest'
import { loadGuide } from '../planner/guide-loader.ts'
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

  test('rejects manual scriptNoteId on condition nodes with conditionFormula and duplicate option scriptNote text', () => {
    const collectErrors = (mutatedGuide: typeof guide) => {
      const errors: string[] = []
      validateLocalesAndUi(mutatedGuide, planner, rootDir, (condition, message) => {
        if (!condition) errors.push(message)
      })
      return errors
    }

    const withConditionNote: typeof guide = {
      ...guide,
      menuTable: {
        ...guide.menuTable,
        nodes: {
          ...guide.menuTable.nodes,
          kotomi_0650: { scriptNoteId: 'node.kotomi_0630.scriptNote' },
        },
      },
    }
    const conditionErrors = collectErrors(withConditionNote)
    assert.ok(
      conditionErrors.some((msg) => msg.includes('condition node kotomi_0650 with conditionFormula')),
      `expected conditionFormula+scriptNoteId rejection, got: ${conditionErrors.join('; ')}`,
    )

    const withDuplicateOptionNote: typeof guide = {
      ...guide,
      menuTable: {
        ...guide.menuTable,
        nodes: {
          ...guide.menuTable.nodes,
          fuuko_0090: { ...guide.menuTable.nodes.fuuko_0090, scriptNoteId: 'node.fuuko_0150.scriptNote' },
        },
      },
    }
    const duplicateErrors = collectErrors(withDuplicateOptionNote)
    assert.ok(
      duplicateErrors.some((msg) => msg.includes('duplicate manual scriptNote text across option nodes')),
      `expected duplicate option scriptNote text rejection, got: ${duplicateErrors.join('; ')}`,
    )
  })
})
