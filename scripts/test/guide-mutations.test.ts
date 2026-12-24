import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import { test } from 'vitest'
import {
  DECLARATION_FAMILIES,
  applyJsonPatches,
  loadMutationCorpus,
  summarizeResults,
  type MutationCaseResult,
} from '../verify/run-guide-mutations.ts'

test('guide-mutations.json covers all nine declaration families and every patch applies cleanly to data/', () => {
  const corpus = loadMutationCorpus()
  const covered = new Set(corpus.mutations.map((m) => m.family))
  for (const family of DECLARATION_FAMILIES) {
    assert.ok(covered.has(family), `Missing declaration family in guide-mutations.json: ${family}`)
  }

  for (const entry of corpus.mutations) {
    const filePath = path.join('data', entry.file)
    assert.ok(fs.existsSync(filePath), `Target data file missing for ${entry.id}: ${filePath}`)
    const original: unknown = JSON.parse(fs.readFileSync(filePath, 'utf8'))
    const mutated = applyJsonPatches(original, entry.patches)
    assert.notEqual(
      JSON.stringify(mutated),
      JSON.stringify(original),
      `Mutation ${entry.id} produced no change to ${entry.file}`,
    )
  }
})

test('applyJsonPatches supports test, replace, add, and remove without mutating input', () => {
  const input = { a: [{ id: 'x', flag: 8 }], b: { keep: true } }
  const patched = applyJsonPatches(input, [
    { op: 'test', path: '/a/0/flag', value: 8 },
    { op: 'replace', path: '/a/0/flag', value: 7 },
    { op: 'add', path: '/a/-', value: { id: 'y', flag: 9 } },
    { op: 'remove', path: '/b/keep' },
  ])
  assert.deepEqual(input, { a: [{ id: 'x', flag: 8 }], b: { keep: true } })
  assert.deepEqual(patched, {
    a: [
      { id: 'x', flag: 7 },
      { id: 'y', flag: 9 },
    ],
    b: {},
  })
  assert.throws(() => applyJsonPatches(input, [{ op: 'test', path: '/a/0/flag', value: 99 }]), /JSON patch test failed/)
})

test('summarizeResults computes semanticMutationDetectionRate and flags expectation mismatches', () => {
  const cases: MutationCaseResult[] = [
    {
      id: 'c1',
      family: 'conditionFormula',
      file: 'sections/after-story.json',
      expected: 'rejected',
      actual: 'rejected',
      matchedExpectation: true,
      stage: 'lean-verify',
      diagnostic: 'ERROR',
      durationMs: 10,
    },
    {
      id: 'c2',
      family: 'conditionBasis',
      file: 'sections/kotomi.json',
      expected: 'known-gap',
      actual: 'passed',
      matchedExpectation: true,
      stage: null,
      diagnostic: null,
      durationMs: 12,
    },
    {
      id: 'c3',
      family: 'optionGroups',
      file: 'sections/kotomi.json',
      expected: 'rejected',
      actual: 'passed',
      matchedExpectation: false,
      stage: null,
      diagnostic: null,
      durationMs: 8,
    },
    {
      id: 'c4',
      family: 'save-bindings.json',
      file: 'save-bindings.json',
      expected: 'known-gap',
      actual: 'rejected',
      matchedExpectation: false,
      stage: 'lean-verify',
      diagnostic: 'ERROR',
      durationMs: 15,
    },
  ]

  const summary = summarizeResults(cases)
  assert.equal(summary.total, 4)
  assert.equal(summary.rejected, 2)
  assert.equal(summary.knownGaps, 1)
  assert.equal(summary.unexpectedPasses, 1)
  assert.equal(summary.unexpectedRejections, 1)
  assert.equal(summary.semanticMutationDetectionRate, 50)
})
