import assert from 'node:assert/strict'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { test } from 'vitest'
import {
  DECLARATION_FAMILIES,
  applyJsonPatches,
  classifyLeanVerifyResult,
  classifyPlannerExportResult,
  classifyValidateResult,
  loadMutationCorpus,
  runMutationCase,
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
  assert.equal(summary.harnessErrors, 0)
  assert.equal(summary.unexpectedPasses, 1)
  assert.equal(summary.unexpectedRejections, 1)
  assert.equal(summary.semanticMutationDetectionRate, 50)

  const withHarnessError = summarizeResults([
    ...cases,
    {
      id: 'c5',
      family: 'targetRule',
      file: 'sections/tomoyo.json',
      expected: 'rejected',
      actual: 'error',
      matchedExpectation: false,
      stage: 'lean-verify',
      diagnostic: 'spawn error in lean-verify: ENOENT',
      durationMs: 1,
    },
  ])
  assert.equal(withHarnessError.total, 5)
  assert.equal(withHarnessError.rejected, 2)
  assert.equal(withHarnessError.harnessErrors, 1)
  assert.equal(withHarnessError.semanticMutationDetectionRate, 40)
})

test('mutation corpus and runner reject combining --only planner with --section', () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'clannad-mutation-scope-test-'))
  try {
    const badCorpusPath = path.join(tmpDir, 'bad-corpus.json')
    fs.writeFileSync(
      badCorpusPath,
      JSON.stringify({
        schemaVersion: 1,
        mutations: [
          {
            id: 'bad-planner-scope',
            family: 'targetRule',
            description: 'invalid scope',
            file: 'sections/tomoyo.json',
            patches: [{ op: 'test', path: '/sectionId', value: 'tomoyo' }],
            scope: { sectionId: 'tomoyo', only: 'planner' },
            expected: 'known-gap',
          },
        ],
      }),
    )
    assert.throws(() => loadMutationCorpus(badCorpusPath), /scope\.only === 'planner' cannot be combined/)
    assert.throws(
      () =>
        runMutationCase(
          {
            id: 'bad-planner-scope',
            family: 'targetRule',
            description: 'invalid scope',
            file: 'sections/tomoyo.json',
            patches: [{ op: 'test', path: '/sectionId', value: 'tomoyo' }],
            scope: { sectionId: 'tomoyo', only: 'planner' },
            expected: 'known-gap',
          },
          { corpusPath: '/tmp/nonexistent-corpus.json', verifyBin: '/tmp/nonexistent-bin' },
        ),
      /--only planner cannot be combined with --section/,
    )
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true })
  }
})

test('stage classifiers separate semantic rejections from spawn errors, signals, and uncaught crashes', () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'clannad-mutation-classify-test-'))
  try {
    // validate: structured validation failure is rejected; TypeError/spawn/signal are errors.
    const valRejected = classifyValidateResult({
      exitCode: 1,
      signal: null,
      error: null,
      stdout: '',
      stderr: '\n1 validation failure(s):\n  - apr15_0140: skip cause mismatch\n',
    })
    assert.equal(valRejected.status, 'rejected')
    assert.match(valRejected.diagnostic, /apr15_0140: skip cause mismatch/)

    assert.equal(
      classifyValidateResult({
        exitCode: 1,
        signal: null,
        error: null,
        stdout: '',
        stderr: 'TypeError: Cannot read properties of undefined (reading "id")\n    at validate.ts:10:5',
      }).status,
      'error',
    )
    assert.equal(
      classifyValidateResult({
        exitCode: null,
        signal: 'SIGKILL',
        error: null,
        stdout: '',
        stderr: '',
      }).status,
      'error',
    )
    assert.equal(
      classifyValidateResult({
        exitCode: null,
        signal: null,
        error: new Error('spawn ENOENT'),
        stdout: '',
        stderr: '',
      }).status,
      'error',
    )

    // planner-export: TypeError/spawn/signal are errors.
    assert.equal(
      classifyPlannerExportResult({
        exitCode: 1,
        signal: null,
        error: null,
        stdout: '',
        stderr: 'TypeError: Cannot read properties of undefined\n    at generate-planner.ts:12:3',
      }).status,
      'error',
    )
    assert.equal(
      classifyPlannerExportResult({
        exitCode: null,
        signal: 'SIGSEGV',
        error: null,
        stdout: '',
        stderr: '',
      }).status,
      'error',
    )

    // lean-verify: requires structured finding in JSON report.
    const missingReport = path.join(tmpDir, 'missing.json')
    assert.equal(
      classifyLeanVerifyResult(
        { exitCode: 1, signal: null, error: null, stdout: '', stderr: 'uncaught exception: missing file' },
        missingReport,
      ).status,
      'error',
    )
    assert.equal(
      classifyLeanVerifyResult(
        { exitCode: null, signal: null, error: new Error('spawn EACCES'), stdout: '', stderr: '' },
        missingReport,
      ).status,
      'error',
    )

    const emptyReport = path.join(tmpDir, 'empty.json')
    fs.writeFileSync(emptyReport, JSON.stringify({ results: [] }))
    assert.equal(
      classifyLeanVerifyResult({ exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }, emptyReport).status,
      'error',
    )
    assert.equal(
      classifyLeanVerifyResult({ exitCode: 1, signal: null, error: null, stdout: '', stderr: '' }, emptyReport).status,
      'error',
    )

    const passReport = path.join(tmpDir, 'pass.json')
    fs.writeFileSync(
      passReport,
      JSON.stringify({ results: [{ kind: 'planner', id: 'p1', status: 'PASS', message: '' }] }),
    )
    assert.equal(
      classifyLeanVerifyResult({ exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }, passReport).status,
      'passed',
    )

    const failReport = path.join(tmpDir, 'fail.json')
    fs.writeFileSync(
      failReport,
      JSON.stringify({
        results: [{ kind: 'condition', id: 'after_story_0621', status: 'ERROR', message: 'flag mismatch' }],
      }),
    )
    const leanRejected = classifyLeanVerifyResult(
      { exitCode: 1, signal: null, error: null, stdout: '', stderr: 'uncaught exception: guide verification failed' },
      failReport,
    )
    assert.equal(leanRejected.status, 'rejected')
    assert.match(leanRejected.diagnostic, /ERROR \[condition\] after_story_0621: flag mismatch/)
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true })
  }
})

test('validate-stage schema mutation is classified as rejected rather than harness error', () => {
  const corpus = loadMutationCorpus()
  const entry = corpus.mutations.find((m) => m.id === 'condition-basis-kotomi-0650-counter-to-source-guard')
  assert.ok(entry, 'Expected condition-basis-kotomi-0650-counter-to-source-guard in guide-mutations.json')
  const result = runMutationCase(entry, {
    corpusPath: '/tmp/unused-corpus.json',
    verifyBin: '/tmp/unused-verify-bin',
  })
  assert.equal(result.actual, 'rejected')
  assert.equal(result.stage, 'validate')
  assert.equal(result.matchedExpectation, true)
  assert.match(result.diagnostic ?? '', /conditionBasis cannot be declared alongside/)
})
