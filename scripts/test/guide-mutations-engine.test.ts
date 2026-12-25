import assert from 'node:assert/strict'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { test } from 'vitest'
import { buildPlannerExport } from '../planner/export-planner-graph.ts'
import {
  applyJsonPatches,
  classifyLeanVerifyResult,
  loadMutationCorpus,
  runMutationSuite,
  runValidateInProcess,
  stageMutatedDataDir,
  summarizeResults,
  type BatchMutationManifest,
  type CommandResult,
  type CommandRunner,
  type MutationCase,
} from '../verify/guide-mutations-engine.ts'

async function withTempDir<T>(prefix: string, fn: (tmpDir: string) => Promise<T> | T): Promise<T> {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), prefix))
  try {
    return await fn(tmpDir)
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true })
  }
}

function writeJson(filePath: string, value: unknown): void {
  fs.writeFileSync(filePath, JSON.stringify(value) + '\n')
}

function makeFixtureDataDir(tmpDir: string): string {
  const dataDir = path.join(tmpDir, 'data')
  fs.mkdirSync(path.join(dataDir, 'sections'), { recursive: true })
  writeJson(path.join(dataDir, 'sections', 'tomoyo.json'), { flag: 15 })
  return dataDir
}

function makeCase(
  id: string,
  flag: number,
  scope: MutationCase['scope'],
  expected: MutationCase['expected'],
  expectedStage?: MutationCase['expectedStage'],
): MutationCase {
  return {
    id,
    family: 'targetRule',
    description: id,
    file: 'sections/tomoyo.json',
    patches: [{ op: 'replace', path: '/flag', value: flag }],
    scope,
    expected,
    ...(expectedStage ? { expectedStage } : {}),
  }
}

const okCmd: CommandResult = { exitCode: 0, signal: null, error: null, stdout: '', stderr: '' }
const passValidate = () => ({ outcome: { status: 'passed' as const }, guide: {} as never })

test('classifyLeanVerifyResult separates structured findings from crashes, signals, and empty reports', async () => {
  await withTempDir('clannad-mutation-classify-test-', (tmpDir) => {
    const missing = path.join(tmpDir, 'missing.json')
    assert.equal(classifyLeanVerifyResult({ ...okCmd, exitCode: 1, stderr: 'missing file' }, missing).status, 'error')
    assert.equal(
      classifyLeanVerifyResult({ ...okCmd, exitCode: null, error: new Error('spawn EACCES') }, missing).status,
      'error',
    )
    assert.equal(classifyLeanVerifyResult({ ...okCmd, exitCode: null, signal: 'SIGKILL' }, missing).status, 'error')

    const empty = path.join(tmpDir, 'empty.json')
    writeJson(empty, { results: [] })
    assert.equal(classifyLeanVerifyResult(okCmd, empty).status, 'error')
    assert.equal(classifyLeanVerifyResult({ ...okCmd, exitCode: 1 }, empty).status, 'error')

    const pass = path.join(tmpDir, 'pass.json')
    writeJson(pass, { results: [{ kind: 'planner', id: 'p1', status: 'PASS', message: '' }] })
    assert.equal(classifyLeanVerifyResult(okCmd, pass).status, 'passed')

    const fail = path.join(tmpDir, 'fail.json')
    writeJson(fail, { results: [{ kind: 'condition', id: 'after_story_0621', status: 'ERROR', message: 'mismatch' }] })
    const rejected = classifyLeanVerifyResult({ ...okCmd, exitCode: 1, stderr: 'guide verification failed' }, fail)
    assert.equal(rejected.status, 'rejected')
    assert.match(rejected.diagnostic, /ERROR \[condition\] after_story_0621: mismatch/)
  })
})

test('runValidateInProcess classifies missing dataDir, schema errors, and semantic validation errors', async () => {
  await withTempDir('clannad-validate-inproc-test-', (tmpDir) => {
    const missing = runValidateInProcess(path.join(tmpDir, 'nonexistent-data'))
    assert.equal(missing.outcome.status, 'error')
    assert.match(missing.outcome.diagnostic, /validate failed unexpectedly/)

    const corpus = loadMutationCorpus()
    const sourceDataDir = path.resolve('data')
    const stageCase = (id: string, dirName: string) => {
      const entry = corpus.mutations.find((m) => m.id === id)
      assert.ok(entry, `Expected ${id} in guide-mutations.json`)
      const original: unknown = JSON.parse(fs.readFileSync(path.join(sourceDataDir, entry.file), 'utf8'))
      const stagedDir = path.join(tmpDir, dirName)
      const content = JSON.stringify(applyJsonPatches(original, entry.patches), null, 2) + '\n'
      stageMutatedDataDir(sourceDataDir, stagedDir, entry.file, content)
      return stagedDir
    }

    const schemaRes = runValidateInProcess(stageCase('condition-basis-kotomi-0650-counter-to-source-guard', 'schema'))
    assert.equal(schemaRes.outcome.status, 'rejected')
    assert.match(schemaRes.outcome.diagnostic, /conditionBasis cannot be declared alongside/)

    const semanticRes = runValidateInProcess(stageCase('skip-causes-apr15-0140-wrong-choice', 'semantic'))
    assert.equal(semanticRes.outcome.status, 'rejected')
    assert.ok(semanticRes.outcome.diagnostic.length > 0)
  })
})

test('runMutationSuite batches Lean cases into one manifest, isolates errors, and handles batch crashes', async () => {
  await withTempDir('clannad-mutation-batch-test-', async (tmpDir) => {
    const dataDir = makeFixtureDataDir(tmpDir)
    const cases: MutationCase[] = [
      makeCase('case-validate-fail', 1, { sectionId: 'tomoyo', only: 'history' }, 'rejected', 'validate'),
      makeCase('case-planner-export-fail', 2, { only: 'planner' }, 'rejected', 'planner-export'),
      makeCase('case-lean-rejected', 3, { sectionId: 'tomoyo', only: 'history' }, 'rejected', 'lean-verify'),
      makeCase('case-lean-passed-planner', 4, { only: 'planner' }, 'known-gap'),
      makeCase('case-lean-isolated-error', 5, { sectionId: 'tomoyo', only: 'badges' }, 'rejected', 'lean-verify'),
    ]

    const manifests: BatchMutationManifest[] = []
    const batchRunner: CommandRunner = async (_cmd, args) => {
      const idx = args.indexOf('--batch-mutations')
      assert.notEqual(idx, -1, 'Expected --batch-mutations flag')
      const manifest = JSON.parse(fs.readFileSync(args[idx + 1], 'utf8')) as BatchMutationManifest
      manifests.push(manifest)
      const statuses = manifest.cases.map((entry) => {
        if (entry.id === 'case-lean-rejected') {
          writeJson(entry.output, {
            results: [{ kind: 'condition', id: 'tomoyo_01', status: 'ERROR', message: 'bad' }],
          })
          return { id: entry.id, exitCode: 1, error: 'guide verification failed', cacheHit: false, durationMs: 12 }
        }
        if (entry.id === 'case-lean-passed-planner') {
          writeJson(entry.output, { results: [{ kind: 'planner', id: 'p1', status: 'PASS', message: '' }] })
          return { id: entry.id, exitCode: 0, error: null, cacheHit: true, durationMs: 8 }
        }
        return { id: entry.id, exitCode: 1, error: 'simulated per-case exception', cacheHit: true, durationMs: 3 }
      })
      writeJson(manifest.resultsOutput, {
        schemaVersion: 1,
        corpusParseMs: 5,
        cacheHits: 2,
        cacheMisses: 1,
        cases: statuses,
      })
      return okCmd
    }

    const base = {
      corpusPath: path.join(tmpDir, 'corpus.json'),
      verifyBin: path.join(tmpDir, 'clannad-verify'),
      dataDir,
    }
    const results = await runMutationSuite(cases, {
      ...base,
      commandRunner: batchRunner,
      validateRunner: (stagedDir) => {
        const doc = JSON.parse(fs.readFileSync(path.join(stagedDir, 'sections', 'tomoyo.json'), 'utf8')) as {
          flag: number
        }
        return doc.flag === 1 ? { outcome: { status: 'rejected', diagnostic: 'schema failure' } } : passValidate()
      },
      plannerExportRunner: (_guide, outputPath) => {
        if (outputPath.includes('case-planner-export-fail')) {
          return { status: 'rejected', diagnostic: 'planner export invariant failed' }
        }
        writeJson(outputPath, { nodes: [] })
        return { status: 'passed' }
      },
    })

    assert.equal(manifests.length, 1)
    assert.deepEqual(
      manifests[0].cases.map((c) => c.id),
      ['case-lean-rejected', 'case-lean-passed-planner', 'case-lean-isolated-error'],
    )
    assert.equal(manifests[0].cases[0].plannerGraph, undefined)
    assert.ok(manifests[0].cases[1].plannerGraph?.endsWith('planner-graph.json'))
    assert.deepEqual(
      results.map((r) => [r.id, r.actual, r.stage, r.matchedExpectation]),
      [
        ['case-validate-fail', 'rejected', 'validate', true],
        ['case-planner-export-fail', 'rejected', 'planner-export', true],
        ['case-lean-rejected', 'rejected', 'lean-verify', true],
        ['case-lean-passed-planner', 'passed', null, true],
        ['case-lean-isolated-error', 'error', 'lean-verify', false],
      ],
    )
    const summary = summarizeResults(results)
    assert.deepEqual([summary.rejected, summary.knownGaps, summary.harnessErrors], [3, 1, 1])

    const crashed = await runMutationSuite([cases[2]], {
      ...base,
      validateRunner: passValidate,
      commandRunner: async () => ({ ...okCmd, exitCode: 1, stderr: 'failed to read corpus.json' }),
    })
    assert.deepEqual([crashed[0].actual, crashed[0].stage], ['error', 'lean-verify'])

    const missingSummary = await runMutationSuite([cases[2]], {
      ...base,
      validateRunner: passValidate,
      commandRunner: async () => okCmd,
    })
    assert.equal(missingSummary[0].actual, 'error')
    assert.match(missingSummary[0].diagnostic ?? '', /without producing batch summary/)
  })
})

test('runMutationSuite runs Stage 2 planner export lazily and forwards targetId/deadlines with skipHintsAndResumes', async () => {
  await withTempDir('clannad-mutation-lazy-planner-test-', async (tmpDir) => {
    const dataDir = makeFixtureDataDir(tmpDir)
    const cases: MutationCase[] = [
      makeCase('case-history-only', 1, { sectionId: 'tomoyo', only: 'history' }, 'known-gap'),
      makeCase('case-planner-target', 2, { only: 'planner', targetId: 'tomoyo_0520' }, 'known-gap'),
      makeCase('case-deadlines-only', 3, { only: 'deadlines' }, 'known-gap'),
    ]

    const exportCalls: Array<{ outputPath: string; planner: unknown; options: unknown }> = []
    let capturedManifest: BatchMutationManifest | undefined
    const results = await runMutationSuite(cases, {
      corpusPath: path.join(tmpDir, 'corpus.json'),
      verifyBin: path.join(tmpDir, 'clannad-verify'),
      dataDir,
      validateRunner: passValidate,
      plannerExportRunner: (_guide, outputPath, planner, options) => {
        exportCalls.push({ outputPath, planner, options })
        writeJson(outputPath, { nodes: [] })
        return { status: 'passed' }
      },
      commandRunner: async (_cmd, args) => {
        const idx = args.indexOf('--batch-mutations')
        capturedManifest = JSON.parse(fs.readFileSync(args[idx + 1], 'utf8')) as BatchMutationManifest
        const statuses = capturedManifest.cases.map((entry) => {
          writeJson(entry.output, { results: [{ kind: 'planner', id: 'p1', status: 'PASS', message: '' }] })
          return { id: entry.id, exitCode: 0, error: null, cacheHit: false, durationMs: 1 }
        })
        writeJson(capturedManifest.resultsOutput, {
          schemaVersion: 1,
          corpusParseMs: 1,
          cacheHits: 0,
          cacheMisses: 1,
          cases: statuses,
        })
        return okCmd
      },
    })

    assert.equal(exportCalls.length, 2)
    assert.ok(exportCalls[0].outputPath.includes('case-planner-target'))
    assert.ok(exportCalls[1].outputPath.includes('case-deadlines-only'))
    assert.equal(exportCalls[0].planner, undefined)
    assert.deepEqual(exportCalls[0].options, { skipHintsAndResumes: true })
    assert.deepEqual(exportCalls[1].options, { skipHintsAndResumes: true })
    assert.deepEqual([capturedManifest?.cases[1].only, capturedManifest?.cases[1].targetId], ['planner', 'tomoyo_0520'])
    assert.equal(capturedManifest?.cases[2].only, 'deadlines')
    assert.ok(capturedManifest?.cases[2].plannerGraph?.endsWith('planner-graph.json'))
    assert.deepEqual(
      results.map((r) => r.actual),
      ['passed', 'passed', 'passed'],
    )

    const guide = {
      menuTable: { bindings: [{ role: 'live-choice', parentId: 'm1', scriptMenuId: 's1', choiceNodes: ['c1'] }] },
      saves: {
        clears: [{ kind: 'clear', flag: 15, endings: ['tomoyo_end'] }],
        events: [{ key: 'combo_64', target: 'tomoyo_0520', both: [42] }],
        school: { requires: 0, overwriteAnswer: true, records: [] },
      },
      achievements: [{ kind: 'target', targetId: 'tomoyo_0520', flag: 99 }],
    } as unknown as Parameters<typeof buildPlannerExport>[0]
    const graph = {
      roots: { school: 'start', after: 'after' },
      nodes: [{ id: 'tomoyo_0520', edges: [] }],
      targets: [{ id: 'tomoyo_0520', kind: 'achievement', routes: [[]] }],
      clears: {},
      forks: {},
      transfers: { keys: [], runs: [] },
    } as unknown as Parameters<typeof buildPlannerExport>[1]

    const exported = buildPlannerExport(guide, graph, { skipHintsAndResumes: true })
    assert.deepEqual(exported.hints, [])
    assert.deepEqual(exported.resumes, [])
    assert.deepEqual(exported.targets, [{ id: 'tomoyo_0520', kind: 'achievement', routes: [[]], flag: 99 }])
    assert.deepEqual(exported.events, [{ key: 'combo_64', target: 'tomoyo_0520', flag: 42 }])
    assert.deepEqual(exported.endings, [['tomoyo_end', 15]])
  })
})
