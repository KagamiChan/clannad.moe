import assert from 'node:assert/strict'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { test } from 'vitest'
import { buildPlannerExport } from '../planner/export-planner-graph.ts'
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
  runMutationSuite,
  runValidateInProcess,
  runWithConcurrency,
  shouldRunPlannerExport,
  stageMutatedDataDir,
  summarizeResults,
  type BatchMutationManifest,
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

    const badTargetCorpusPath = path.join(tmpDir, 'bad-target-corpus.json')
    fs.writeFileSync(
      badTargetCorpusPath,
      JSON.stringify({
        schemaVersion: 1,
        mutations: [
          {
            id: 'bad-target-scope',
            family: 'targetRule',
            description: 'targetId without only: planner',
            file: 'sections/tomoyo.json',
            patches: [{ op: 'test', path: '/sectionId', value: 'tomoyo' }],
            scope: { only: 'history', targetId: 'tomoyo_0520' },
            expected: 'known-gap',
          },
        ],
      }),
    )
    assert.throws(() => loadMutationCorpus(badTargetCorpusPath), /scope\.targetId requires scope\.only === 'planner'/)

    const badTargetNoOnlyPath = path.join(tmpDir, 'bad-target-no-only.json')
    fs.writeFileSync(
      badTargetNoOnlyPath,
      JSON.stringify({
        schemaVersion: 1,
        mutations: [
          {
            id: 'bad-target-no-only',
            family: 'targetRule',
            description: 'targetId without only',
            file: 'sections/tomoyo.json',
            patches: [{ op: 'test', path: '/sectionId', value: 'tomoyo' }],
            scope: { targetId: 'tomoyo_0520' },
            expected: 'known-gap',
          },
        ],
      }),
    )
    assert.throws(() => loadMutationCorpus(badTargetNoOnlyPath), /scope\.targetId requires scope\.only === 'planner'/)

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
        runMutationCase(badTargetCase, {
          corpusPath: '/tmp/nonexistent-corpus.json',
          verifyBin: '/tmp/nonexistent-bin',
        }),
      /--target requires --only planner/,
    )
    await assert.rejects(
      () =>
        runMutationSuite([badTargetCase], {
          corpusPath: '/tmp/nonexistent-corpus.json',
          verifyBin: '/tmp/nonexistent-bin',
        }),
      /--target requires --only planner/,
    )

    const badDeadlinesSectionPath = path.join(tmpDir, 'bad-deadlines-section.json')
    fs.writeFileSync(
      badDeadlinesSectionPath,
      JSON.stringify({
        schemaVersion: 1,
        mutations: [
          {
            id: 'bad-deadlines-section',
            family: 'routeDeadlines',
            description: 'deadlines with sectionId',
            file: 'sections/public/apr-15.json',
            patches: [{ op: 'test', path: '/sectionId', value: 'public/apr-15' }],
            scope: { sectionId: 'public/apr-15', only: 'deadlines' },
            expected: 'rejected',
            expectedStage: 'lean-verify',
          },
        ],
      }),
    )
    assert.throws(
      () => loadMutationCorpus(badDeadlinesSectionPath),
      /scope\.only === 'deadlines' cannot be combined with scope\.sectionId/,
    )

    const badDeadlinesTargetPath = path.join(tmpDir, 'bad-deadlines-target.json')
    fs.writeFileSync(
      badDeadlinesTargetPath,
      JSON.stringify({
        schemaVersion: 1,
        mutations: [
          {
            id: 'bad-deadlines-target',
            family: 'routeDeadlines',
            description: 'deadlines with targetId',
            file: 'sections/public/apr-15.json',
            patches: [{ op: 'test', path: '/sectionId', value: 'public/apr-15' }],
            scope: { only: 'deadlines', targetId: 'apr15_0050' },
            expected: 'rejected',
            expectedStage: 'lean-verify',
          },
        ],
      }),
    )
    assert.throws(
      () => loadMutationCorpus(badDeadlinesTargetPath),
      /scope\.targetId requires scope\.only === 'planner'/,
    )

    const badDeadlinesSectionCase: MutationCase = {
      id: 'bad-deadlines-section',
      family: 'routeDeadlines',
      description: 'deadlines with sectionId',
      file: 'sections/public/apr-15.json',
      patches: [{ op: 'test', path: '/sectionId', value: 'public/apr-15' }],
      scope: { sectionId: 'public/apr-15', only: 'deadlines' },
      expected: 'rejected',
      expectedStage: 'lean-verify',
    }
    await assert.rejects(
      () =>
        runMutationCase(badDeadlinesSectionCase, {
          corpusPath: '/tmp/nonexistent-corpus.json',
          verifyBin: '/tmp/nonexistent-bin',
        }),
      /--only deadlines cannot be combined with --section/,
    )
    await assert.rejects(
      () =>
        runMutationSuite([badDeadlinesSectionCase], {
          corpusPath: '/tmp/nonexistent-corpus.json',
          verifyBin: '/tmp/nonexistent-bin',
        }),
      /--only deadlines cannot be combined with --section/,
    )
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true })
  }
})

test('target-scoped planner mutations forward --target, serialize targetId, and skip hints/resumes', async () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'clannad-mutation-target-test-'))
  try {
    const dataDir = path.join(tmpDir, 'data')
    fs.mkdirSync(path.join(dataDir, 'sections'), { recursive: true })
    fs.writeFileSync(path.join(dataDir, 'sections', 'tomoyo.json'), JSON.stringify({ flag: 15 }) + '\n')

    const entry: MutationCase = {
      id: 'case-planner-target',
      family: 'targetRule',
      description: 'target-scoped planner check',
      file: 'sections/tomoyo.json',
      patches: [{ op: 'replace', path: '/flag', value: 14 }],
      scope: { only: 'planner', targetId: 'tomoyo_0520' },
      expected: 'known-gap',
    }

    // 1. runMutationCase forwards --only planner --target tomoyo_0520 to clannad-verify.
    let capturedVerifyArgs: string[] = []
    const caseResult = await runMutationCase(entry, {
      corpusPath: path.join(tmpDir, 'corpus.json'),
      verifyBin: path.join(tmpDir, 'clannad-verify'),
      dataDir,
      commandRunner: async (_cmd, args) => {
        const script = args[0] ?? ''
        if (script.endsWith('validate.ts')) {
          return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
        }
        if (script.endsWith('export-planner-graph.ts')) {
          fs.writeFileSync(args[args.length - 1], JSON.stringify({ nodes: [] }) + '\n')
          return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
        }
        capturedVerifyArgs = args
        const reportPath = args[args.indexOf('--json') + 1]
        fs.writeFileSync(
          reportPath,
          JSON.stringify({ results: [{ kind: 'planner', id: 'target/tomoyo_0520', status: 'PASS', message: '' }] }),
        )
        return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
      },
    })
    assert.equal(caseResult.actual, 'passed')
    assert.equal(capturedVerifyArgs[capturedVerifyArgs.indexOf('--only') + 1], 'planner')
    assert.equal(capturedVerifyArgs[capturedVerifyArgs.indexOf('--target') + 1], 'tomoyo_0520')

    // 2. runMutationSuite serializes targetId into BatchMutationManifestCase and passes skipHintsAndResumes.
    let capturedManifest: BatchMutationManifest | undefined
    let capturedExportOptions: unknown
    const suiteResults = await runMutationSuite([entry], {
      corpusPath: path.join(tmpDir, 'corpus.json'),
      verifyBin: path.join(tmpDir, 'clannad-verify'),
      dataDir,
      validateRunner: () => ({ outcome: { status: 'passed' }, guide: {} as never }),
      plannerExportRunner: (_guide, outputPath, _planner, options) => {
        capturedExportOptions = options
        fs.writeFileSync(outputPath, JSON.stringify({ nodes: [] }) + '\n')
        return { status: 'passed' }
      },
      commandRunner: async (_cmd, args) => {
        const manifestPath = args[args.indexOf('--batch-mutations') + 1]
        capturedManifest = JSON.parse(fs.readFileSync(manifestPath, 'utf8')) as BatchMutationManifest
        const c = capturedManifest.cases[0]
        fs.writeFileSync(
          c.output,
          JSON.stringify({ results: [{ kind: 'planner', id: 'target/tomoyo_0520', status: 'PASS', message: '' }] }),
        )
        fs.writeFileSync(
          capturedManifest.resultsOutput,
          JSON.stringify({
            schemaVersion: 1,
            corpusParseMs: 1,
            cacheHits: 0,
            cacheMisses: 1,
            cases: [{ id: c.id, exitCode: 0, error: null, cacheHit: false, durationMs: 2 }],
          }),
        )
        return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
      },
    })
    assert.equal(suiteResults[0].actual, 'passed')
    assert.deepEqual(capturedExportOptions, { skipHintsAndResumes: true })
    assert.equal(capturedManifest?.cases[0].only, 'planner')
    assert.equal(capturedManifest?.cases[0].targetId, 'tomoyo_0520')

    // 2b. Deadlines-scoped mutations forward --only deadlines, include plannerGraph, and skip hints/resumes.
    const deadlinesEntry: MutationCase = {
      id: 'case-deadlines-only',
      family: 'routeDeadlines',
      description: 'deadlines-scoped check',
      file: 'sections/tomoyo.json',
      patches: [{ op: 'replace', path: '/flag', value: 14 }],
      scope: { only: 'deadlines' },
      expected: 'rejected',
      expectedStage: 'lean-verify',
    }
    let capturedDeadlinesArgs: string[] = []
    const deadlinesCaseResult = await runMutationCase(deadlinesEntry, {
      corpusPath: path.join(tmpDir, 'corpus.json'),
      verifyBin: path.join(tmpDir, 'clannad-verify'),
      dataDir,
      commandRunner: async (_cmd, args) => {
        const script = args[0] ?? ''
        if (script.endsWith('validate.ts')) {
          return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
        }
        if (script.endsWith('export-planner-graph.ts')) {
          fs.writeFileSync(args[args.length - 1], JSON.stringify({ nodes: [] }) + '\n')
          return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
        }
        capturedDeadlinesArgs = args
        const reportPath = args[args.indexOf('--json') + 1]
        fs.writeFileSync(
          reportPath,
          JSON.stringify({
            results: [
              { kind: 'planner', id: 'deadline/apr15_0050/0:apr15_0060:kotomi', status: 'ERROR', message: 'false' },
            ],
          }),
        )
        return { exitCode: 1, signal: null, error: null, stdout: '', stderr: 'guide verification failed' }
      },
    })
    assert.equal(deadlinesCaseResult.actual, 'rejected')
    assert.equal(deadlinesCaseResult.stage, 'lean-verify')
    assert.equal(capturedDeadlinesArgs[capturedDeadlinesArgs.indexOf('--only') + 1], 'deadlines')
    assert.ok(capturedDeadlinesArgs.includes('--planner-graph'))

    let capturedDeadlinesManifest: BatchMutationManifest | undefined
    let capturedDeadlinesExportOptions: unknown
    const deadlinesSuiteResults = await runMutationSuite([deadlinesEntry], {
      corpusPath: path.join(tmpDir, 'corpus.json'),
      verifyBin: path.join(tmpDir, 'clannad-verify'),
      dataDir,
      validateRunner: () => ({ outcome: { status: 'passed' }, guide: {} as never }),
      plannerExportRunner: (_guide, outputPath, _planner, options) => {
        capturedDeadlinesExportOptions = options
        fs.writeFileSync(outputPath, JSON.stringify({ nodes: [] }) + '\n')
        return { status: 'passed' }
      },
      commandRunner: async (_cmd, args) => {
        const manifestPath = args[args.indexOf('--batch-mutations') + 1]
        capturedDeadlinesManifest = JSON.parse(fs.readFileSync(manifestPath, 'utf8')) as BatchMutationManifest
        const c = capturedDeadlinesManifest.cases[0]
        fs.writeFileSync(
          c.output,
          JSON.stringify({
            results: [
              { kind: 'planner', id: 'deadline/apr15_0050/0:apr15_0060:kotomi', status: 'ERROR', message: 'false' },
            ],
          }),
        )
        fs.writeFileSync(
          capturedDeadlinesManifest.resultsOutput,
          JSON.stringify({
            schemaVersion: 1,
            corpusParseMs: 1,
            cacheHits: 0,
            cacheMisses: 1,
            cases: [{ id: c.id, exitCode: 1, error: 'guide verification failed', cacheHit: false, durationMs: 2 }],
          }),
        )
        return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
      },
    })
    assert.equal(deadlinesSuiteResults[0].actual, 'rejected')
    assert.deepEqual(capturedDeadlinesExportOptions, { skipHintsAndResumes: true })
    assert.equal(capturedDeadlinesManifest?.cases[0].only, 'deadlines')
    assert.ok(capturedDeadlinesManifest?.cases[0].plannerGraph?.endsWith('planner-graph.json'))

    // 3. buildPlannerExport with skipHintsAndResumes skips resumes & hints while preserving targets/events.
    const syntheticGuide = {
      menuTable: {
        bindings: [{ role: 'live-choice', parentId: 'm1', scriptMenuId: 's1', choiceNodes: ['c1'] }],
      },
      saves: {
        clears: [{ kind: 'clear', flag: 15, endings: ['tomoyo_end'] }],
        events: [{ key: 'combo_64', target: 'tomoyo_0520', both: [42] }],
        school: { requires: 0, records: [] },
      },
      achievements: [{ kind: 'target', targetId: 'tomoyo_0520', flag: 99 }],
    } as unknown as Parameters<typeof buildPlannerExport>[0]
    const syntheticGraph = {
      roots: { school: 'start', after: 'after' },
      nodes: [{ id: 'tomoyo_0520', edges: [] }],
      targets: [{ id: 'tomoyo_0520', kind: 'achievement', routes: [[]] }],
      clears: {},
      forks: {},
      transfers: { keys: [], runs: [] },
    } as unknown as Parameters<typeof buildPlannerExport>[1]

    const exported = buildPlannerExport(syntheticGuide, syntheticGraph, { skipHintsAndResumes: true })
    assert.deepEqual(exported.hints, [])
    assert.deepEqual(exported.resumes, [])
    assert.deepEqual(exported.targets, [{ id: 'tomoyo_0520', kind: 'achievement', routes: [[]], flag: 99 }])
    assert.deepEqual(exported.events, [{ key: 'combo_64', target: 'tomoyo_0520', flag: 42 }])
    assert.deepEqual(exported.endings, [['tomoyo_end', 15]])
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
    'target-rule-tomoyo-0520-wrong-clear-flag',
    'route-deadline-apr15-0050-false-last-chance',
  ])

  assert.equal(needsPlannerGraph({ scope: {} }), true)
  assert.equal(shouldRunPlannerExport({ scope: {} }), true)
  assert.equal(needsPlannerGraph({ scope: { only: 'planner' } }), true)
  assert.equal(shouldRunPlannerExport({ scope: { only: 'planner' } }), true)
  assert.equal(needsPlannerGraph({ scope: { only: 'deadlines' } }), true)
  assert.equal(shouldRunPlannerExport({ scope: { only: 'deadlines' } }), true)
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

test('runValidateInProcess classifies schema errors, semantic validation errors, and unexpected crashes', () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'clannad-validate-inproc-test-'))
  try {
    // Missing dataDir is a harness error (ENOENT), not a semantic rejection.
    const missing = runValidateInProcess(path.join(tmpDir, 'nonexistent-data'))
    assert.equal(missing.outcome.status, 'error')
    assert.match(missing.outcome.diagnostic, /validate failed unexpectedly/)

    // Semantic validation error (validateGuide errors) is classified as rejected.
    const corpus = loadMutationCorpus()
    const skipCase = corpus.mutations.find((m) => m.id === 'skip-causes-apr15-0140-wrong-choice')
    assert.ok(skipCase, 'Expected skip-causes-apr15-0140-wrong-choice in guide-mutations.json')
    const sourceDataDir = path.resolve('data')
    const original: unknown = JSON.parse(fs.readFileSync(path.join(sourceDataDir, skipCase.file), 'utf8'))
    const mutated = applyJsonPatches(original, skipCase.patches)
    const stagedDataDir = path.join(tmpDir, 'staged-skip')
    stageMutatedDataDir(sourceDataDir, stagedDataDir, skipCase.file, JSON.stringify(mutated, null, 2) + '\n')

    const semantic = runValidateInProcess(stagedDataDir)
    assert.equal(semantic.outcome.status, 'rejected')
    assert.ok(semantic.outcome.diagnostic.length > 0)
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true })
  }
})

test('runMutationSuite batches Lean cases into one manifest, isolates errors, and matches single-case output', async () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'clannad-mutation-batch-test-'))
  try {
    const dataDir = path.join(tmpDir, 'data')
    fs.mkdirSync(path.join(dataDir, 'sections'), { recursive: true })
    fs.writeFileSync(path.join(dataDir, 'sections', 'tomoyo.json'), JSON.stringify({ flag: 15 }) + '\n')

    const cases: MutationCase[] = [
      {
        id: 'case-validate-fail',
        family: 'conditionBasis',
        description: 'fails in validate',
        file: 'sections/tomoyo.json',
        patches: [{ op: 'replace', path: '/flag', value: 1 }],
        scope: { sectionId: 'tomoyo', only: 'history' },
        expected: 'rejected',
        expectedStage: 'validate',
      },
      {
        id: 'case-planner-export-fail',
        family: 'targetRule',
        description: 'fails in planner-export',
        file: 'sections/tomoyo.json',
        patches: [{ op: 'replace', path: '/flag', value: 2 }],
        scope: { only: 'planner' },
        expected: 'rejected',
        expectedStage: 'planner-export',
      },
      {
        id: 'case-lean-rejected',
        family: 'conditionFormula',
        description: 'rejected by lean-verify',
        file: 'sections/tomoyo.json',
        patches: [{ op: 'replace', path: '/flag', value: 3 }],
        scope: { sectionId: 'tomoyo', only: 'history' },
        expected: 'rejected',
        expectedStage: 'lean-verify',
      },
      {
        id: 'case-lean-passed-planner',
        family: 'targetRule',
        description: 'known-gap passing lean-verify with planner graph',
        file: 'sections/tomoyo.json',
        patches: [{ op: 'replace', path: '/flag', value: 4 }],
        scope: { only: 'planner' },
        expected: 'known-gap',
      },
      {
        id: 'case-lean-isolated-error',
        family: 'optionGroups',
        description: 'throws inside lean batch without aborting siblings',
        file: 'sections/tomoyo.json',
        patches: [{ op: 'replace', path: '/flag', value: 5 }],
        scope: { sectionId: 'tomoyo', only: 'badges' },
        expected: 'rejected',
        expectedStage: 'lean-verify',
      },
    ]

    const batchInvocations: Array<{ cmd: string; args: string[]; manifest: BatchMutationManifest }> = []
    const batchRunner: CommandRunner = async (cmd, args) => {
      const manifestIdx = args.indexOf('--batch-mutations')
      assert.notEqual(manifestIdx, -1, 'Expected --batch-mutations flag')
      const manifestPath = args[manifestIdx + 1]
      const manifest = JSON.parse(fs.readFileSync(manifestPath, 'utf8')) as BatchMutationManifest
      batchInvocations.push({ cmd, args, manifest })

      const statuses = manifest.cases.map((entry) => {
        if (entry.id === 'case-lean-rejected') {
          fs.writeFileSync(
            entry.output,
            JSON.stringify({
              results: [{ kind: 'condition', id: 'tomoyo_01', status: 'ERROR', message: 'flag mismatch' }],
            }),
          )
          return { id: entry.id, exitCode: 1, error: 'guide verification failed', cacheHit: false, durationMs: 12 }
        }
        if (entry.id === 'case-lean-passed-planner') {
          fs.writeFileSync(
            entry.output,
            JSON.stringify({ results: [{ kind: 'planner', id: 'p1', status: 'PASS', message: '' }] }),
          )
          return { id: entry.id, exitCode: 0, error: null, cacheHit: true, durationMs: 8 }
        }
        return { id: entry.id, exitCode: 1, error: 'simulated per-case exception', cacheHit: true, durationMs: 3 }
      })

      fs.writeFileSync(
        manifest.resultsOutput,
        JSON.stringify({
          schemaVersion: 1,
          corpusParseMs: 5,
          cacheHits: 2,
          cacheMisses: 1,
          cases: statuses,
        }),
      )
      return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
    }

    const batchedResults = await runMutationSuite(cases, {
      corpusPath: path.join(tmpDir, 'corpus.json'),
      verifyBin: path.join(tmpDir, 'clannad-verify'),
      dataDir,
      commandRunner: batchRunner,
      validateRunner: (stagedDir) => {
        const doc = JSON.parse(fs.readFileSync(path.join(stagedDir, 'sections', 'tomoyo.json'), 'utf8')) as {
          flag: number
        }
        if (doc.flag === 1) {
          return { outcome: { status: 'rejected', diagnostic: 'schema failure' } }
        }
        return { outcome: { status: 'passed' }, guide: {} as never }
      },
      plannerExportRunner: (_guide, outputPath) => {
        if (outputPath.includes('case-planner-export-fail')) {
          return { status: 'rejected', diagnostic: 'planner export invariant failed' }
        }
        fs.writeFileSync(outputPath, JSON.stringify({ nodes: [] }) + '\n')
        return { status: 'passed' }
      },
    })

    // Exactly one batched Lean invocation with only the 3 cases that passed Stage 1 & 2.
    assert.equal(batchInvocations.length, 1)
    assert.deepEqual(
      batchInvocations[0].manifest.cases.map((c) => c.id),
      ['case-lean-rejected', 'case-lean-passed-planner', 'case-lean-isolated-error'],
    )
    assert.equal(batchInvocations[0].manifest.cases[0].plannerGraph, undefined)
    assert.ok(batchInvocations[0].manifest.cases[1].plannerGraph?.endsWith('planner-graph.json'))
    assert.equal(batchInvocations[0].manifest.cases[1].sectionId, undefined)
    assert.equal(batchInvocations[0].manifest.cases[1].only, 'planner')

    // Compare against equivalent single-case runMutationCase executions.
    const singleCaseRunner: CommandRunner = async (_cmd, args) => {
      const script = args[0] ?? ''
      if (script.endsWith('validate.ts')) {
        const dataIdx = args.indexOf('--data')
        const doc = JSON.parse(fs.readFileSync(path.join(args[dataIdx + 1], 'sections', 'tomoyo.json'), 'utf8')) as {
          flag: number
        }
        if (doc.flag === 1) {
          return {
            exitCode: 1,
            signal: null,
            error: null,
            stdout: '',
            stderr: '\n1 validation failure(s):\n  - schema failure\n',
          }
        }
        return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
      }
      if (script.endsWith('export-planner-graph.ts')) {
        const outPath = args[args.length - 1]
        if (outPath.includes('case-planner-export-fail')) {
          return { exitCode: 1, signal: null, error: null, stdout: '', stderr: 'planner export invariant failed\n' }
        }
        fs.writeFileSync(outPath, JSON.stringify({ nodes: [] }) + '\n')
        return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
      }
      const dataIdx = args.indexOf('--data')
      const reportIdx = args.indexOf('--json')
      const doc = JSON.parse(fs.readFileSync(path.join(args[dataIdx + 1], 'sections', 'tomoyo.json'), 'utf8')) as {
        flag: number
      }
      if (doc.flag === 3) {
        fs.writeFileSync(
          args[reportIdx + 1],
          JSON.stringify({
            results: [{ kind: 'condition', id: 'tomoyo_01', status: 'ERROR', message: 'flag mismatch' }],
          }),
        )
        return { exitCode: 1, signal: null, error: null, stdout: '', stderr: 'guide verification failed' }
      }
      if (doc.flag === 4) {
        fs.writeFileSync(
          args[reportIdx + 1],
          JSON.stringify({ results: [{ kind: 'planner', id: 'p1', status: 'PASS', message: '' }] }),
        )
        return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
      }
      return { exitCode: 1, signal: null, error: null, stdout: '', stderr: 'simulated per-case exception' }
    }

    const singleResults: MutationCaseResult[] = []
    for (const entry of cases) {
      singleResults.push(
        await runMutationCase(entry, {
          corpusPath: path.join(tmpDir, 'corpus.json'),
          verifyBin: path.join(tmpDir, 'clannad-verify'),
          dataDir,
          commandRunner: singleCaseRunner,
        }),
      )
    }

    const normalize = (r: MutationCaseResult) => ({
      id: r.id,
      family: r.family,
      file: r.file,
      expected: r.expected,
      expectedStage: r.expectedStage,
      actual: r.actual,
      matchedExpectation: r.matchedExpectation,
      stage: r.stage,
      diagnostic: r.diagnostic,
    })
    assert.deepEqual(batchedResults.map(normalize), singleResults.map(normalize))

    const batchedSummary = summarizeResults(batchedResults)
    const singleSummary = summarizeResults(singleResults)
    assert.equal(batchedSummary.total, singleSummary.total)
    assert.equal(batchedSummary.rejected, singleSummary.rejected)
    assert.equal(batchedSummary.knownGaps, singleSummary.knownGaps)
    assert.equal(batchedSummary.harnessErrors, singleSummary.harnessErrors)
    assert.equal(batchedSummary.unexpectedPasses, singleSummary.unexpectedPasses)
    assert.equal(batchedSummary.unexpectedRejections, singleSummary.unexpectedRejections)
    assert.equal(batchedSummary.semanticMutationDetectionRate, singleSummary.semanticMutationDetectionRate)
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true })
  }
})

test('runMutationSuite marks all queued Lean cases as error when batch process crashes or omits summary', async () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'clannad-mutation-batch-crash-test-'))
  try {
    const dataDir = path.join(tmpDir, 'data')
    fs.mkdirSync(path.join(dataDir, 'sections'), { recursive: true })
    fs.writeFileSync(path.join(dataDir, 'sections', 'tomoyo.json'), JSON.stringify({ flag: 15 }) + '\n')

    const entry: MutationCase = {
      id: 'case-crash',
      family: 'conditionFormula',
      description: 'batch crashes',
      file: 'sections/tomoyo.json',
      patches: [{ op: 'replace', path: '/flag', value: 7 }],
      scope: { sectionId: 'tomoyo', only: 'history' },
      expected: 'rejected',
      expectedStage: 'lean-verify',
    }

    const crashed = await runMutationSuite([entry], {
      corpusPath: path.join(tmpDir, 'corpus.json'),
      verifyBin: path.join(tmpDir, 'clannad-verify'),
      dataDir,
      validateRunner: () => ({ outcome: { status: 'passed' }, guide: {} as never }),
      commandRunner: async () => ({
        exitCode: 1,
        signal: null,
        error: null,
        stdout: '',
        stderr: 'failed to read corpus.json',
      }),
    })
    assert.equal(crashed[0].actual, 'error')
    assert.equal(crashed[0].stage, 'lean-verify')
    assert.equal(crashed[0].matchedExpectation, false)

    const missingSummary = await runMutationSuite([entry], {
      corpusPath: path.join(tmpDir, 'corpus.json'),
      verifyBin: path.join(tmpDir, 'clannad-verify'),
      dataDir,
      validateRunner: () => ({ outcome: { status: 'passed' }, guide: {} as never }),
      commandRunner: async () => ({ exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }),
    })
    assert.equal(missingSummary[0].actual, 'error')
    assert.match(missingSummary[0].diagnostic ?? '', /without producing batch summary/)
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true })
  }
})

test('runMutationSuite invokes planner export lazily only for cases requiring planner-graph', async () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'clannad-mutation-lazy-planner-test-'))
  try {
    const dataDir = path.join(tmpDir, 'data')
    fs.mkdirSync(path.join(dataDir, 'sections'), { recursive: true })
    fs.writeFileSync(path.join(dataDir, 'sections', 'tomoyo.json'), JSON.stringify({ flag: 15 }) + '\n')

    const cases: MutationCase[] = [
      {
        id: 'case-history-only',
        family: 'conditionFormula',
        description: 'does not need planner export',
        file: 'sections/tomoyo.json',
        patches: [{ op: 'replace', path: '/flag', value: 1 }],
        scope: { sectionId: 'tomoyo', only: 'history' },
        expected: 'known-gap',
      },
      {
        id: 'case-planner-only',
        family: 'targetRule',
        description: 'needs lazy planner export',
        file: 'sections/tomoyo.json',
        patches: [{ op: 'replace', path: '/flag', value: 2 }],
        scope: { only: 'planner' },
        expected: 'known-gap',
      },
      {
        id: 'case-badges-only',
        family: 'optionGroups',
        description: 'does not need planner export',
        file: 'sections/tomoyo.json',
        patches: [{ op: 'replace', path: '/flag', value: 3 }],
        scope: { sectionId: 'tomoyo', only: 'badges' },
        expected: 'known-gap',
      },
    ]

    const plannerExportCalls: Array<{ outputPath: string; receivedPlanner: unknown }> = []
    const results = await runMutationSuite(cases, {
      corpusPath: path.join(tmpDir, 'corpus.json'),
      verifyBin: path.join(tmpDir, 'clannad-verify'),
      dataDir,
      validateRunner: () => ({ outcome: { status: 'passed' }, guide: {} as never }),
      plannerExportRunner: (_guide, outputPath, planner) => {
        plannerExportCalls.push({ outputPath, receivedPlanner: planner })
        fs.writeFileSync(outputPath, JSON.stringify({ nodes: [] }) + '\n')
        return { status: 'passed' }
      },
      commandRunner: async (_cmd, args) => {
        const manifestPath = args[args.indexOf('--batch-mutations') + 1]
        const manifest = JSON.parse(fs.readFileSync(manifestPath, 'utf8')) as BatchMutationManifest
        const statuses = manifest.cases.map((entry) => {
          fs.writeFileSync(
            entry.output,
            JSON.stringify({ results: [{ kind: 'planner', id: 'p1', status: 'PASS', message: '' }] }),
          )
          return { id: entry.id, exitCode: 0, error: null, cacheHit: false, durationMs: 1 }
        })
        fs.writeFileSync(
          manifest.resultsOutput,
          JSON.stringify({ schemaVersion: 1, corpusParseMs: 1, cacheHits: 0, cacheMisses: 1, cases: statuses }),
        )
        return { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
      },
    })

    assert.equal(plannerExportCalls.length, 1)
    assert.ok(plannerExportCalls[0].outputPath.includes('case-planner-only'))
    assert.equal(plannerExportCalls[0].receivedPlanner, undefined)
    assert.deepEqual(
      results.map((r) => r.actual),
      ['passed', 'passed', 'passed'],
    )
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true })
  }
})
