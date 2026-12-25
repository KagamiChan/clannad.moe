import assert from 'node:assert/strict'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { test } from 'vitest'
import {
  DECLARATION_FAMILIES,
  applyJsonPatches,
  getMutationConcurrency,
  loadMutationCorpus,
  needsPlannerGraph,
  runMutationSuite,
  shouldRunPlannerExport,
  stageMutatedDataDir,
  summarizeResults,
  type MutationCase,
  type MutationCaseResult,
} from '../verify/guide-mutations-engine.ts'

test('guide-mutations.json stays within the per-family smoke cap and every patch applies cleanly to data/', () => {
  const corpus = loadMutationCorpus()
  const counts = new Map<string, number>()
  for (const m of corpus.mutations) {
    counts.set(m.family, (counts.get(m.family) ?? 0) + 1)
  }
  // `routeGuidance` covers three distinct Lean verifiers (`EndingGuidance`, `EventCast`, `RouteGuidance`).
  const maxPerFamily = (family: (typeof DECLARATION_FAMILIES)[number]) => (family === 'routeGuidance' ? 3 : 1)
  for (const family of DECLARATION_FAMILIES) {
    const count = counts.get(family) ?? 0
    assert.ok(count >= 1, `Missing declaration family in guide-mutations.json: ${family}`)
    assert.ok(
      count <= maxPerFamily(family),
      `Too many mutations for '${family}' in guide-mutations.json (${count} > ${maxPerFamily(family)})`,
    )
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

test('stageMutatedDataDir symlinks unmodified entries and never mutates source data', () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'clannad-mutation-stage-test-'))
  try {
    const sourceDataDir = path.join(tmpDir, 'source-data')
    fs.mkdirSync(path.join(sourceDataDir, 'sections', 'public'), { recursive: true })
    fs.mkdirSync(path.join(sourceDataDir, 'locales', 'en'), { recursive: true })

    const originalTarget = JSON.stringify({ sectionId: 'after-story', flag: 8 }, null, 2) + '\n'
    const originalSibling = JSON.stringify({ sectionId: 'kotomi' }, null, 2) + '\n'
    const originalManifest = JSON.stringify({ schemaVersion: 2 }, null, 2) + '\n'
    const originalPublic = JSON.stringify({ sectionId: 'public/apr-15' }, null, 2) + '\n'
    const originalLocale = JSON.stringify({ ok: true }, null, 2) + '\n'

    fs.writeFileSync(path.join(sourceDataDir, 'manifest.json'), originalManifest)
    fs.writeFileSync(path.join(sourceDataDir, 'sections', 'after-story.json'), originalTarget)
    fs.writeFileSync(path.join(sourceDataDir, 'sections', 'kotomi.json'), originalSibling)
    fs.writeFileSync(path.join(sourceDataDir, 'sections', 'public', 'apr-15.json'), originalPublic)
    fs.writeFileSync(path.join(sourceDataDir, 'locales', 'en', 'common.json'), originalLocale)

    const mutatedDataDir = path.join(tmpDir, 'staged-data')
    const patchedTarget = JSON.stringify({ sectionId: 'after-story', flag: 7 }, null, 2) + '\n'
    const stagedPath = stageMutatedDataDir(sourceDataDir, mutatedDataDir, 'sections/after-story.json', patchedTarget)

    assert.equal(stagedPath, path.join(mutatedDataDir, 'sections', 'after-story.json'))
    assert.equal(fs.lstatSync(path.join(mutatedDataDir, 'sections')).isDirectory(), true)
    assert.equal(fs.lstatSync(path.join(mutatedDataDir, 'sections')).isSymbolicLink(), false)
    assert.equal(fs.lstatSync(stagedPath).isFile(), true)
    assert.equal(fs.lstatSync(stagedPath).isSymbolicLink(), false)
    assert.equal(fs.readFileSync(stagedPath, 'utf8'), patchedTarget)

    assert.equal(fs.lstatSync(path.join(mutatedDataDir, 'manifest.json')).isSymbolicLink(), true)
    assert.equal(fs.lstatSync(path.join(mutatedDataDir, 'locales')).isSymbolicLink(), true)
    assert.equal(fs.lstatSync(path.join(mutatedDataDir, 'sections', 'kotomi.json')).isSymbolicLink(), true)
    assert.equal(fs.lstatSync(path.join(mutatedDataDir, 'sections', 'public')).isSymbolicLink(), true)
    assert.equal(fs.readFileSync(path.join(mutatedDataDir, 'manifest.json'), 'utf8'), originalManifest)
    assert.equal(fs.readFileSync(path.join(mutatedDataDir, 'locales', 'en', 'common.json'), 'utf8'), originalLocale)

    fs.rmSync(mutatedDataDir, { recursive: true, force: true })
    assert.equal(fs.readFileSync(path.join(sourceDataDir, 'sections', 'after-story.json'), 'utf8'), originalTarget)
    assert.equal(fs.readFileSync(path.join(sourceDataDir, 'sections', 'kotomi.json'), 'utf8'), originalSibling)
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true })
  }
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
  assert.equal(summary.schemaVersion, 1)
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

test('mutation corpus, scope gating, and worker concurrency bounds reject invalid scopes', async () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'clannad-mutation-scope-test-'))
  try {
    const writeCorpus = (name: string, scope: Record<string, unknown>) => {
      const file = path.join(tmpDir, name)
      fs.writeFileSync(
        file,
        JSON.stringify({
          schemaVersion: 1,
          mutations: [
            {
              id: name,
              family: 'targetRule',
              description: 'invalid scope',
              file: 'sections/tomoyo.json',
              patches: [{ op: 'test', path: '/sectionId', value: 'tomoyo' }],
              scope,
              expected: 'known-gap',
            },
          ],
        }),
      )
      return file
    }

    assert.throws(
      () => loadMutationCorpus(writeCorpus('planner-section.json', { sectionId: 'tomoyo', only: 'planner' })),
      /scope\.only === 'planner' cannot be combined/,
    )
    assert.throws(
      () =>
        loadMutationCorpus(writeCorpus('deadlines-section.json', { sectionId: 'public/apr-15', only: 'deadlines' })),
      /scope\.only === 'deadlines' cannot be combined with scope\.sectionId/,
    )
    assert.throws(
      () => loadMutationCorpus(writeCorpus('target-history.json', { only: 'history', targetId: 'tomoyo_0520' })),
      /scope\.targetId requires scope\.only === 'planner'/,
    )
    assert.throws(
      () => loadMutationCorpus(writeCorpus('target-deadlines.json', { only: 'deadlines', targetId: 'apr15_0050' })),
      /scope\.targetId requires scope\.only === 'planner'/,
    )
    assert.throws(
      () => loadMutationCorpus(writeCorpus('target-no-only.json', { targetId: 'tomoyo_0520' })),
      /scope\.targetId requires scope\.only === 'planner'/,
    )

    const badTargetCase: MutationCase = {
      id: 'bad-target-scope',
      family: 'targetRule',
      description: 'targetId without only: planner',
      file: 'sections/tomoyo.json',
      patches: [{ op: 'test', path: '/sectionId', value: 'tomoyo' }],
      scope: { only: 'history', targetId: 'tomoyo_0520' },
      expected: 'known-gap',
    }
    await assert.rejects(
      () =>
        runMutationSuite([badTargetCase], {
          corpusPath: '/tmp/nonexistent-corpus.json',
          verifyBin: '/tmp/nonexistent-bin',
        }),
      /--target requires --only planner/,
    )
    await assert.rejects(
      () =>
        runMutationSuite(
          [{ ...badTargetCase, id: 'bad-deadlines', scope: { sectionId: 'tomoyo', only: 'deadlines' } }],
          {
            corpusPath: '/tmp/nonexistent-corpus.json',
            verifyBin: '/tmp/nonexistent-bin',
          },
        ),
      /--only deadlines cannot be combined with --section/,
    )

    const corpus = loadMutationCorpus()
    assert.deepEqual(
      new Set(corpus.mutations.filter((m) => shouldRunPlannerExport(m)).map((m) => m.id)),
      new Set(['target-rule-tomoyo-0520-wrong-clear-flag', 'route-deadline-apr15-0050-false-last-chance']),
    )
    assert.equal(needsPlannerGraph({ scope: {} }), true)
    assert.equal(needsPlannerGraph({ scope: { only: 'planner' } }), true)
    assert.equal(needsPlannerGraph({ scope: { only: 'deadlines' } }), true)
    assert.equal(shouldRunPlannerExport({ scope: { only: 'deadlines' } }), true)
    assert.equal(needsPlannerGraph({ scope: { sectionId: 'after-story', only: 'history' } }), false)
    assert.equal(
      shouldRunPlannerExport({ scope: { sectionId: 'after-story', only: 'history' }, expectedStage: 'planner-export' }),
      true,
    )

    assert.equal(getMutationConcurrency(0, 8), 0)
    assert.equal(getMutationConcurrency(9, 16), 4)
    assert.equal(getMutationConcurrency(9, 2), 2)
    assert.equal(getMutationConcurrency(2, 8), 2)
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true })
  }
})
