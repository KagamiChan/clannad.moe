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
  getMutationConcurrency,
  loadMutationCorpus,
  needsPlannerGraph,
  runMutationCase,
  runWithConcurrency,
  shouldRunPlannerExport,
  stageMutatedDataDir,
  summarizeResults,
  type CommandRunner,
  type MutationCase,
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

test('mutation corpus and runner reject combining --only planner with --section', async () => {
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
    await assert.rejects(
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

test('conditional Stage 2 gating runs planner export only when planner graph or planner-export stage is needed', async () => {
  const corpus = loadMutationCorpus()
  const plannerIds = corpus.mutations.filter((m) => shouldRunPlannerExport(m)).map((m) => m.id)
  assert.deepEqual(plannerIds, [
    'save-bindings-swap-after-story-and-gunfight-flags',
    'steam-achievements-swap-fuko-and-kotomi-targets',
    'target-rule-tomoyo-0520-wrong-clear-flag',
    'route-deadline-apr15-0050-false-last-chance',
  ])

  assert.equal(needsPlannerGraph({ scope: {} }), true)
  assert.equal(shouldRunPlannerExport({ scope: {} }), true)
  assert.equal(needsPlannerGraph({ scope: { only: 'planner' } }), true)
  assert.equal(shouldRunPlannerExport({ scope: { only: 'planner' } }), true)
  assert.equal(needsPlannerGraph({ scope: { sectionId: 'after-story', only: 'history' } }), false)
  assert.equal(
    shouldRunPlannerExport({ scope: { sectionId: 'after-story', only: 'history' }, expectedStage: 'lean-verify' }),
    false,
  )
  assert.equal(
    shouldRunPlannerExport({ scope: { sectionId: 'after-story', only: 'history' }, expectedStage: 'planner-export' }),
    true,
  )

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'clannad-mutation-stage2-test-'))
  try {
    const dataDir = path.join(tmpDir, 'data')
    fs.mkdirSync(path.join(dataDir, 'sections'), { recursive: true })
    fs.writeFileSync(path.join(dataDir, 'sections', 'tomoyo.json'), JSON.stringify({ flag: 15 }) + '\n')

    const runWithStub = async (entry: MutationCase, failPlannerExport = false) => {
      const invocations: Array<{ cmd: string; args: string[] }> = []
      const commandRunner: CommandRunner = async (cmd, args) => {
        invocations.push({ cmd, args })
        const script = args[0] ?? ''
        if (script.endsWith('validate.ts')) {
          return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
        }
        if (script.endsWith('export-planner-graph.ts')) {
          if (failPlannerExport) {
            return { exitCode: 1, signal: null, error: null, stdout: '', stderr: 'planner export invariant failed\n' }
          }
          return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
        }
        const reportIdx = args.indexOf('--json')
        if (reportIdx !== -1 && args[reportIdx + 1]) {
          fs.writeFileSync(
            args[reportIdx + 1],
            JSON.stringify({ results: [{ kind: 'check', id: 'ok', status: 'PASS', message: '' }] }),
          )
        }
        return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
      }

      const result = await runMutationCase(entry, {
        corpusPath: path.join(tmpDir, 'corpus.json'),
        verifyBin: path.join(tmpDir, 'clannad-verify'),
        dataDir,
        commandRunner,
      })
      return { result, invocations }
    }

    const baseCase: Omit<MutationCase, 'scope' | 'expected' | 'expectedStage'> = {
      id: 'stage2-gating-case',
      family: 'targetRule',
      description: 'test stage 2 gating',
      file: 'sections/tomoyo.json',
      patches: [{ op: 'replace', path: '/flag', value: 14 }],
    }

    // Non-planner scoped case skips Stage 2 and omits --planner-graph.
    const nonPlanner = await runWithStub({
      ...baseCase,
      scope: { sectionId: 'tomoyo', only: 'history' },
      expected: 'known-gap',
    })
    assert.equal(nonPlanner.result.actual, 'passed')
    assert.equal(nonPlanner.invocations.length, 2)
    assert.ok(nonPlanner.invocations[0].args[0].endsWith('validate.ts'))
    assert.ok(!nonPlanner.invocations.some((c) => c.args[0]?.endsWith('export-planner-graph.ts')))
    assert.ok(!nonPlanner.invocations[1].args.includes('--planner-graph'))

    // Planner-scoped case runs Stage 2 and passes --planner-graph.
    const planner = await runWithStub({
      ...baseCase,
      scope: { only: 'planner' },
      expected: 'known-gap',
    })
    assert.equal(planner.result.actual, 'passed')
    assert.equal(planner.invocations.length, 3)
    assert.ok(planner.invocations[1].args[0].endsWith('export-planner-graph.ts'))
    assert.ok(planner.invocations[2].args.includes('--planner-graph'))

    // Non-planner scope with expectedStage === 'planner-export' still runs Stage 2.
    const plannerExpected = await runWithStub(
      {
        ...baseCase,
        scope: { sectionId: 'tomoyo', only: 'history' },
        expected: 'rejected',
        expectedStage: 'planner-export',
      },
      true,
    )
    assert.equal(plannerExpected.result.actual, 'rejected')
    assert.equal(plannerExpected.result.stage, 'planner-export')
    assert.equal(plannerExpected.result.matchedExpectation, true)
    assert.equal(plannerExpected.invocations.length, 2)
    assert.ok(plannerExpected.invocations[1].args[0].endsWith('export-planner-graph.ts'))
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true })
  }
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
    // Real parent directory created along entry.file, real file written for patched target.
    assert.equal(fs.lstatSync(path.join(mutatedDataDir, 'sections')).isDirectory(), true)
    assert.equal(fs.lstatSync(path.join(mutatedDataDir, 'sections')).isSymbolicLink(), false)
    assert.equal(fs.lstatSync(stagedPath).isFile(), true)
    assert.equal(fs.lstatSync(stagedPath).isSymbolicLink(), false)
    assert.equal(fs.readFileSync(stagedPath, 'utf8'), patchedTarget)

    // Unmodified sibling files and directories are symlinked.
    assert.equal(fs.lstatSync(path.join(mutatedDataDir, 'manifest.json')).isSymbolicLink(), true)
    assert.equal(fs.lstatSync(path.join(mutatedDataDir, 'locales')).isSymbolicLink(), true)
    assert.equal(fs.lstatSync(path.join(mutatedDataDir, 'sections', 'kotomi.json')).isSymbolicLink(), true)
    assert.equal(fs.lstatSync(path.join(mutatedDataDir, 'sections', 'public')).isSymbolicLink(), true)

    // Symlinked entries are readable with original content.
    assert.equal(fs.readFileSync(path.join(mutatedDataDir, 'manifest.json'), 'utf8'), originalManifest)
    assert.equal(fs.readFileSync(path.join(mutatedDataDir, 'sections', 'kotomi.json'), 'utf8'), originalSibling)
    assert.equal(
      fs.readFileSync(path.join(mutatedDataDir, 'sections', 'public', 'apr-15.json'), 'utf8'),
      originalPublic,
    )
    assert.equal(fs.readFileSync(path.join(mutatedDataDir, 'locales', 'en', 'common.json'), 'utf8'), originalLocale)

    // Removing staged directory leaves source data completely untouched.
    fs.rmSync(mutatedDataDir, { recursive: true, force: true })
    assert.equal(fs.readFileSync(path.join(sourceDataDir, 'sections', 'after-story.json'), 'utf8'), originalTarget)
    assert.equal(fs.readFileSync(path.join(sourceDataDir, 'sections', 'kotomi.json'), 'utf8'), originalSibling)
    assert.equal(fs.readFileSync(path.join(sourceDataDir, 'sections', 'public', 'apr-15.json'), 'utf8'), originalPublic)
    assert.equal(fs.readFileSync(path.join(sourceDataDir, 'locales', 'en', 'common.json'), 'utf8'), originalLocale)
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true })
  }
})

test('runWithConcurrency bounds parallelism and preserves deterministic corpus ordering', async () => {
  assert.equal(getMutationConcurrency(0, 8), 0)
  assert.equal(getMutationConcurrency(9, 16), 4)
  assert.equal(getMutationConcurrency(9, 4), 4)
  assert.equal(getMutationConcurrency(9, 2), 2)
  assert.equal(getMutationConcurrency(2, 8), 2)

  const items = [
    { id: 'case-0', delayMs: 45 },
    { id: 'case-1', delayMs: 5 },
    { id: 'case-2', delayMs: 30 },
    { id: 'case-3', delayMs: 1 },
    { id: 'case-4', delayMs: 20 },
    { id: 'case-5', delayMs: 10 },
  ]
  const completionOrder: string[] = []
  let active = 0
  let maxActive = 0

  const results = await runWithConcurrency(items, 3, async (item, index) => {
    active++
    maxActive = Math.max(maxActive, active)
    await new Promise((resolve) => setTimeout(resolve, item.delayMs))
    completionOrder.push(item.id)
    active--
    return `${index}:${item.id}`
  })

  assert.equal(maxActive, 3)
  assert.notDeepEqual(
    completionOrder,
    items.map((item) => item.id),
  )
  assert.deepEqual(results, ['0:case-0', '1:case-1', '2:case-2', '3:case-3', '4:case-4', '5:case-5'])
})

test('validate-stage schema mutation is classified as rejected rather than harness error', async () => {
  const corpus = loadMutationCorpus()
  const entry = corpus.mutations.find((m) => m.id === 'condition-basis-kotomi-0650-counter-to-source-guard')
  assert.ok(entry, 'Expected condition-basis-kotomi-0650-counter-to-source-guard in guide-mutations.json')
  const result = await runMutationCase(entry, {
    corpusPath: '/tmp/unused-corpus.json',
    verifyBin: '/tmp/unused-verify-bin',
  })
  assert.equal(result.actual, 'rejected')
  assert.equal(result.stage, 'validate')
  assert.equal(result.matchedExpectation, true)
  assert.match(result.diagnostic ?? '', /conditionBasis cannot be declared alongside/)
})
