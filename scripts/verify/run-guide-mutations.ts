#!/usr/bin/env node
// End-to-end guide JSON mutation runner.
//
//   node scripts/verify/run-guide-mutations.ts --corpus /path/to/corpus.json [--verify-bin PATH] [--json REPORT]
//
// Stages data/ into an isolated temporary directory per mutation case via
// symlinks for unmodified entries, applies the declarative JSON patch, runs
// TypeScript validation, conditional planner export, and targeted Lean
// verification, and emits a reproducible JSON summary report.
import { spawn } from 'node:child_process'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import { z } from 'zod'

export const DECLARATION_FAMILIES = [
  'conditionFormula',
  'conditionBasis',
  'optionGroups',
  'skipCauses',
  'save-bindings.json',
  'steam-achievements.json',
  'targetRule',
  'comment.rules',
  'endingMeta.guideNote',
  'routeCommit',
  'routeDeadlines',
  'endingExclusions',
] as const

export type DeclarationFamily = (typeof DECLARATION_FAMILIES)[number]

export const VERIFY_DOMAINS = ['graph', 'history', 'persistent', 'menus', 'jumps', 'badges', 'planner'] as const
export type VerifyDomain = (typeof VERIFY_DOMAINS)[number]

export const FAILURE_STAGES = ['validate', 'planner-export', 'lean-verify'] as const
export type FailureStage = (typeof FAILURE_STAGES)[number]

const patchOpSchema = z.discriminatedUnion('op', [
  z.strictObject({ op: z.literal('test'), path: z.string().startsWith('/'), value: z.unknown() }),
  z.strictObject({ op: z.literal('replace'), path: z.string().startsWith('/'), value: z.unknown() }),
  z.strictObject({ op: z.literal('add'), path: z.string().startsWith('/'), value: z.unknown() }),
  z.strictObject({ op: z.literal('remove'), path: z.string().startsWith('/') }),
])

export type JsonPatchOp = z.infer<typeof patchOpSchema>

const mutationCaseSchema = z
  .strictObject({
    id: z.string().min(1),
    family: z.enum(DECLARATION_FAMILIES),
    description: z.string().min(1),
    file: z.string().min(1),
    patches: z.array(patchOpSchema).min(1),
    scope: z
      .strictObject({
        sectionId: z.string().min(1).optional(),
        only: z.enum(VERIFY_DOMAINS).optional(),
      })
      .refine((s) => !(s.only === 'planner' && s.sectionId !== undefined), {
        message: "scope.only === 'planner' cannot be combined with scope.sectionId",
      }),
    expected: z.enum(['rejected', 'known-gap']),
    expectedStage: z.enum(FAILURE_STAGES).optional(),
  })
  .refine((c) => !(c.expected !== 'rejected' && c.expectedStage !== undefined), {
    message: "expectedStage can only be specified when expected === 'rejected'",
  })

export type MutationCase = z.infer<typeof mutationCaseSchema>

const mutationCorpusSchema = z.strictObject({
  schemaVersion: z.literal(1),
  mutations: z.array(mutationCaseSchema).min(1),
})

export type MutationCorpus = z.infer<typeof mutationCorpusSchema>

export interface MutationCaseResult {
  id: string
  family: DeclarationFamily
  file: string
  expected: 'rejected' | 'known-gap'
  expectedStage?: FailureStage
  actual: 'rejected' | 'passed' | 'error'
  matchedExpectation: boolean
  stage: FailureStage | null
  diagnostic: string | null
  durationMs: number
}

export interface MutationSummaryReport {
  schemaVersion: 1
  total: number
  rejected: number
  knownGaps: number
  harnessErrors: number
  unexpectedPasses: number
  unexpectedRejections: number
  semanticMutationDetectionRate: number
  cases: MutationCaseResult[]
}

const REPO_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..')
export const DEFAULT_MUTATIONS_PATH = path.join(REPO_ROOT, 'scripts/verify/guide-mutations.json')
export const DEFAULT_VERIFY_BIN = path.join(REPO_ROOT, 'formal/.lake/build/bin/clannad-verify')

export function loadMutationCorpus(filePath = DEFAULT_MUTATIONS_PATH): MutationCorpus {
  const raw: unknown = JSON.parse(fs.readFileSync(filePath, 'utf8'))
  const corpus = mutationCorpusSchema.parse(raw)
  const seen = new Set<string>()
  for (const entry of corpus.mutations) {
    if (seen.has(entry.id)) throw new Error(`Duplicate mutation id: ${entry.id}`)
    seen.add(entry.id)
    if (path.isAbsolute(entry.file) || entry.file.split(/[/\\]/).includes('..')) {
      throw new Error(`Invalid relative data file path in ${entry.id}: ${entry.file}`)
    }
  }
  return corpus
}

function decodePointerSegment(segment: string): string {
  return segment.replaceAll('~1', '/').replaceAll('~0', '~')
}

function parsePointer(pointer: string): string[] {
  if (!pointer.startsWith('/')) throw new Error(`JSON pointer must start with '/': ${pointer}`)
  return pointer.slice(1).split('/').map(decodePointerSegment)
}

function parseArrayIndex(token: string, length: number, allowEnd: boolean): number {
  if (allowEnd && token === '-') return length
  if (!/^(0|[1-9]\d*)$/.test(token)) throw new Error(`Invalid array index: ${token}`)
  const index = Number(token)
  const max = allowEnd ? length : length - 1
  if (index < 0 || index > max) throw new Error(`Array index out of bounds: ${index} (length ${length})`)
  return index
}

function deepEqual(a: unknown, b: unknown): boolean {
  return JSON.stringify(a) === JSON.stringify(b)
}

export function applyJsonPatches(input: unknown, patches: readonly JsonPatchOp[]): unknown {
  const doc: unknown = structuredClone(input)
  for (const op of patches) {
    const segments = parsePointer(op.path)
    if (segments.length === 0) throw new Error(`Root-level JSON patch is not supported: ${op.path}`)
    let parent: unknown = doc
    for (let i = 0; i < segments.length - 1; i++) {
      const seg = segments[i]
      if (Array.isArray(parent)) {
        parent = parent[parseArrayIndex(seg, parent.length, false)]
      } else if (parent && typeof parent === 'object') {
        const record = parent as Record<string, unknown>
        if (!(seg in record)) throw new Error(`Missing path segment '${seg}' in ${op.path}`)
        parent = record[seg]
      } else {
        throw new Error(`Cannot traverse non-container at '${seg}' in ${op.path}`)
      }
    }
    const key = segments[segments.length - 1]
    if (Array.isArray(parent)) {
      if (op.op === 'add') {
        const index = parseArrayIndex(key, parent.length, true)
        parent.splice(index, 0, structuredClone(op.value))
      } else {
        const index = parseArrayIndex(key, parent.length, false)
        if (op.op === 'test') {
          if (!deepEqual(parent[index], op.value)) {
            throw new Error(
              `JSON patch test failed at ${op.path}: expected ${JSON.stringify(op.value)}, got ${JSON.stringify(parent[index])}`,
            )
          }
        } else if (op.op === 'replace') {
          parent[index] = structuredClone(op.value)
        } else {
          parent.splice(index, 1)
        }
      }
    } else if (parent && typeof parent === 'object') {
      const record = parent as Record<string, unknown>
      if (op.op === 'test') {
        if (!(key in record) || !deepEqual(record[key], op.value)) {
          throw new Error(
            `JSON patch test failed at ${op.path}: expected ${JSON.stringify(op.value)}, got ${JSON.stringify(record[key])}`,
          )
        }
      } else if (op.op === 'add') {
        record[key] = structuredClone(op.value)
      } else if (op.op === 'replace') {
        if (!(key in record)) throw new Error(`Cannot replace missing key '${key}' at ${op.path}`)
        record[key] = structuredClone(op.value)
      } else {
        if (!(key in record)) throw new Error(`Cannot remove missing key '${key}' at ${op.path}`)
        delete record[key]
      }
    } else {
      throw new Error(`Target parent is not a container at ${op.path}`)
    }
  }
  return doc
}

export function summarizeResults(cases: readonly MutationCaseResult[]): MutationSummaryReport {
  const total = cases.length
  const rejected = cases.filter((c) => c.actual === 'rejected').length
  const knownGaps = cases.filter((c) => c.expected === 'known-gap' && c.actual === 'passed').length
  const harnessErrors = cases.filter((c) => c.actual === 'error').length
  const unexpectedPasses = cases.filter((c) => c.expected === 'rejected' && c.actual === 'passed').length
  const unexpectedRejections = cases.filter((c) => c.expected === 'known-gap' && c.actual === 'rejected').length
  const semanticMutationDetectionRate = total === 0 ? 0 : Math.round((rejected / total) * 10000) / 100
  return {
    schemaVersion: 1,
    total,
    rejected,
    knownGaps,
    harnessErrors,
    unexpectedPasses,
    unexpectedRejections,
    semanticMutationDetectionRate,
    cases: [...cases],
  }
}

export interface CommandResult {
  exitCode: number | null
  signal: NodeJS.Signals | null
  error: Error | null
  stdout: string
  stderr: string
}

export type StageOutcome =
  | { status: 'passed' }
  | { status: 'rejected'; diagnostic: string }
  | { status: 'error'; diagnostic: string }

function firstDiagnosticLine(stdout: string, stderr: string): string {
  const combined = `${stderr}\n${stdout}`
    .split(/\r?\n/)
    .map((line) => line.trim())
    .filter(Boolean)
  const bullet = combined.find((line) => line.startsWith('- '))
  if (bullet) return bullet.slice(2).trim()
  const errorLine = combined.find((line) => /ERROR|WARN|EVIDENCE_GAP|Error:|failed/i.test(line))
  return errorLine ?? combined[0] ?? 'non-zero exit status'
}

function formatProcessError(stage: FailureStage, result: CommandResult): string {
  if (result.error) return `spawn error in ${stage}: ${result.error.message}`
  if (result.signal) return `${stage} terminated by signal ${result.signal}`
  if (result.exitCode === null) return `${stage} terminated without exit code`
  return `${stage} failed unexpectedly (exit ${result.exitCode}): ${firstDiagnosticLine(result.stdout, result.stderr)}`
}

function isUncaughtJsCrash(stderr: string): boolean {
  return /(?:^|\n)\s*(?:TypeError|ReferenceError|RangeError|SyntaxError|URIError|EvalError|AssertionError)(?:\s*\[[^\]]+\])?:|\bError \[ERR_|\bCannot find module\b|\bENOENT:|\bEACCES:/.test(
    stderr,
  )
}

export function classifyValidateResult(result: CommandResult): StageOutcome {
  if (result.error || result.signal || result.exitCode === null) {
    return { status: 'error', diagnostic: formatProcessError('validate', result) }
  }
  if (result.exitCode === 0) return { status: 'passed' }
  if (result.exitCode === 1 && /^\s*\d+ validation failure\(s\):/m.test(result.stderr)) {
    return { status: 'rejected', diagnostic: firstDiagnosticLine(result.stdout, result.stderr) }
  }
  return { status: 'error', diagnostic: formatProcessError('validate', result) }
}

export function classifyPlannerExportResult(result: CommandResult): StageOutcome {
  if (result.error || result.signal || result.exitCode === null) {
    return { status: 'error', diagnostic: formatProcessError('planner-export', result) }
  }
  if (result.exitCode === 0) return { status: 'passed' }
  if (result.exitCode === 1 && !isUncaughtJsCrash(result.stderr) && !/\bUsage:\b/.test(result.stderr)) {
    return { status: 'rejected', diagnostic: firstDiagnosticLine(result.stdout, result.stderr) }
  }
  return { status: 'error', diagnostic: formatProcessError('planner-export', result) }
}

interface LeanFinding {
  kind: string
  id: string
  status: string
  message: string
}

function readLeanReport(reportPath: string): { results: LeanFinding[] } | null {
  if (!fs.existsSync(reportPath)) return null
  try {
    const parsed = JSON.parse(fs.readFileSync(reportPath, 'utf8')) as { results?: unknown }
    if (!parsed || !Array.isArray(parsed.results)) return null
    return { results: parsed.results as LeanFinding[] }
  } catch {
    return null
  }
}

export function classifyLeanVerifyResult(result: CommandResult, reportPath: string): StageOutcome {
  if (result.error || result.signal || result.exitCode === null) {
    return { status: 'error', diagnostic: formatProcessError('lean-verify', result) }
  }
  const report = readLeanReport(reportPath)
  if (result.exitCode === 0) {
    if (!report || report.results.length === 0) {
      return {
        status: 'error',
        diagnostic: 'lean-verify exited 0 without producing any structured findings',
      }
    }
    return { status: 'passed' }
  }
  if (result.exitCode === 1) {
    const failing = report?.results.find(
      (r) => r.status === 'ERROR' || r.status === 'WARN' || r.status === 'EVIDENCE_GAP',
    )
    if (failing) {
      return {
        status: 'rejected',
        diagnostic: `${failing.status} [${failing.kind}] ${failing.id}: ${failing.message}`,
      }
    }
    return {
      status: 'error',
      diagnostic: `${formatProcessError('lean-verify', result)} (no structured finding in report)`,
    }
  }
  return { status: 'error', diagnostic: formatProcessError('lean-verify', result) }
}

export type CommandRunner = (cmd: string, args: string[], cwd: string) => Promise<CommandResult>

export const DEFAULT_MAX_CONCURRENCY = 4

export function getMutationConcurrency(caseCount: number, parallelism = os.availableParallelism()): number {
  if (caseCount <= 0) return 0
  return Math.max(1, Math.min(DEFAULT_MAX_CONCURRENCY, parallelism, caseCount))
}

export async function runWithConcurrency<T, R>(
  items: readonly T[],
  concurrency: number,
  worker: (item: T, index: number) => Promise<R>,
): Promise<R[]> {
  if (items.length === 0) return []
  const workerCount = Math.max(1, Math.min(concurrency, items.length))
  const results = new Array<R>(items.length)
  let nextIndex = 0

  await Promise.all(
    Array.from({ length: workerCount }, async () => {
      while (nextIndex < items.length) {
        const index = nextIndex++
        results[index] = await worker(items[index], index)
      }
    }),
  )

  return results
}

export function needsPlannerGraph(entry: Pick<MutationCase, 'scope'>): boolean {
  return entry.scope.only === 'planner' || (!entry.scope.only && !entry.scope.sectionId)
}

export function shouldRunPlannerExport(entry: Pick<MutationCase, 'scope' | 'expectedStage'>): boolean {
  return needsPlannerGraph(entry) || entry.expectedStage === 'planner-export'
}

export function stageMutatedDataDir(
  sourceDataDir: string,
  mutatedDataDir: string,
  relativeTargetFile: string,
  mutatedContent: string,
): string {
  if (path.isAbsolute(relativeTargetFile)) {
    throw new Error(`Invalid relative data file path: ${relativeTargetFile}`)
  }
  const segments = relativeTargetFile.split(/[/\\]+/).filter((seg) => seg.length > 0 && seg !== '.')
  if (segments.length === 0 || segments.includes('..')) {
    throw new Error(`Invalid relative data file path: ${relativeTargetFile}`)
  }

  const stageLevel = (srcDir: string, dstDir: string, depth: number): string => {
    fs.mkdirSync(dstDir, { recursive: true })
    const targetName = segments[depth]
    const isLeaf = depth === segments.length - 1
    let stagedTargetPath: string | null = null

    for (const dirent of fs.readdirSync(srcDir, { withFileTypes: true })) {
      const srcEntry = path.resolve(srcDir, dirent.name)
      const dstEntry = path.join(dstDir, dirent.name)
      if (dirent.name === targetName) {
        if (isLeaf) {
          fs.writeFileSync(dstEntry, mutatedContent)
          stagedTargetPath = dstEntry
        } else {
          stagedTargetPath = stageLevel(srcEntry, dstEntry, depth + 1)
        }
      } else {
        const isDir = fs.statSync(srcEntry).isDirectory()
        fs.symlinkSync(srcEntry, dstEntry, isDir ? 'dir' : 'file')
      }
    }

    if (!stagedTargetPath) {
      throw new Error(`Target path segment '${targetName}' not found in ${srcDir}`)
    }
    return stagedTargetPath
  }

  return stageLevel(path.resolve(sourceDataDir), mutatedDataDir, 0)
}

function runCommand(cmd: string, args: string[], cwd: string): Promise<CommandResult> {
  return new Promise((resolve) => {
    const child = spawn(cmd, args, {
      cwd,
      stdio: ['ignore', 'pipe', 'pipe'],
    })
    const stdoutChunks: Buffer[] = []
    const stderrChunks: Buffer[] = []
    let settled = false

    const finish = (result: CommandResult) => {
      if (settled) return
      settled = true
      resolve(result)
    }

    child.stdout.on('data', (chunk: Buffer) => {
      stdoutChunks.push(chunk)
    })
    child.stderr.on('data', (chunk: Buffer) => {
      stderrChunks.push(chunk)
    })
    child.on('error', (error) => {
      finish({
        exitCode: null,
        signal: null,
        error,
        stdout: Buffer.concat(stdoutChunks).toString('utf8'),
        stderr: Buffer.concat(stderrChunks).toString('utf8'),
      })
    })
    child.on('close', (code, signal) => {
      finish({
        exitCode: code,
        signal,
        error: null,
        stdout: Buffer.concat(stdoutChunks).toString('utf8'),
        stderr: Buffer.concat(stderrChunks).toString('utf8'),
      })
    })
  })
}

function makeStageResult(
  entry: MutationCase,
  stage: FailureStage,
  outcome: Exclude<StageOutcome, { status: 'passed' }>,
  start: number,
): MutationCaseResult {
  const actual = outcome.status === 'error' ? 'error' : 'rejected'
  const matchedExpectation =
    actual === 'rejected' && entry.expected === 'rejected' && (!entry.expectedStage || entry.expectedStage === stage)
  return {
    id: entry.id,
    family: entry.family,
    file: entry.file,
    expected: entry.expected,
    ...(entry.expectedStage ? { expectedStage: entry.expectedStage } : {}),
    actual,
    matchedExpectation,
    stage,
    diagnostic: outcome.diagnostic,
    durationMs: Date.now() - start,
  }
}

export async function runMutationCase(
  entry: MutationCase,
  options: { corpusPath: string; verifyBin: string; dataDir?: string; commandRunner?: CommandRunner },
): Promise<MutationCaseResult> {
  if (entry.scope.only === 'planner' && entry.scope.sectionId !== undefined) {
    throw new Error(`Invalid scope in ${entry.id}: --only planner cannot be combined with --section`)
  }
  const start = Date.now()
  const execCommand = options.commandRunner ?? runCommand
  const sourceDataDir = options.dataDir ?? path.join(REPO_ROOT, 'data')
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), `clannad-mutation-${entry.id}-`))
  try {
    const sourceTargetPath = path.join(sourceDataDir, entry.file)
    const original: unknown = JSON.parse(fs.readFileSync(sourceTargetPath, 'utf8'))
    const mutated = applyJsonPatches(original, entry.patches)
    const mutatedContent = JSON.stringify(mutated, null, 2) + '\n'

    const mutatedDataDir = path.join(tmpDir, 'data')
    stageMutatedDataDir(sourceDataDir, mutatedDataDir, entry.file, mutatedContent)

    // Stage 1: TypeScript validation
    const validate = classifyValidateResult(
      await execCommand(
        process.execPath,
        [path.join(REPO_ROOT, 'scripts/web/validate.ts'), '--data', mutatedDataDir],
        REPO_ROOT,
      ),
    )
    if (validate.status !== 'passed') {
      return makeStageResult(entry, 'validate', validate, start)
    }

    // Stage 2: Conditional planner export
    const includePlannerGraph = needsPlannerGraph(entry)
    const plannerGraphPath = path.join(tmpDir, 'planner-graph.json')
    if (shouldRunPlannerExport(entry)) {
      const plannerExport = classifyPlannerExportResult(
        await execCommand(
          process.execPath,
          [path.join(REPO_ROOT, 'scripts/planner/export-planner-graph.ts'), '--data', mutatedDataDir, plannerGraphPath],
          REPO_ROOT,
        ),
      )
      if (plannerExport.status !== 'passed') {
        return makeStageResult(entry, 'planner-export', plannerExport, start)
      }
    }

    // Stage 3: Targeted Lean verification reusing saved VM corpus
    const verifyReportPath = path.join(tmpDir, 'lean-report.json')
    const verifyArgs = [
      '--corpus',
      path.resolve(options.corpusPath),
      '--data',
      mutatedDataDir,
      '--strict-gaps',
      '--json',
      verifyReportPath,
    ]
    if (entry.scope.sectionId) {
      verifyArgs.push('--section', entry.scope.sectionId)
    }
    if (entry.scope.only) {
      verifyArgs.push('--only', entry.scope.only)
    }
    if (includePlannerGraph) {
      verifyArgs.push('--planner-graph', plannerGraphPath)
    }

    const leanVerify = classifyLeanVerifyResult(
      await execCommand(path.resolve(options.verifyBin), verifyArgs, path.join(REPO_ROOT, 'formal')),
      verifyReportPath,
    )
    if (leanVerify.status !== 'passed') {
      return makeStageResult(entry, 'lean-verify', leanVerify, start)
    }

    return {
      id: entry.id,
      family: entry.family,
      file: entry.file,
      expected: entry.expected,
      ...(entry.expectedStage ? { expectedStage: entry.expectedStage } : {}),
      actual: 'passed',
      matchedExpectation: entry.expected === 'known-gap',
      stage: null,
      diagnostic: null,
      durationMs: Date.now() - start,
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true })
  }
}

interface CliArgs {
  corpusPath: string
  verifyBin: string
  mutationsPath: string
  jsonOutput?: string
  caseFilter: Set<string>
}

function parseCliArgs(argv: string[]): CliArgs {
  let corpusPath: string | undefined
  let verifyBin = DEFAULT_VERIFY_BIN
  let mutationsPath = DEFAULT_MUTATIONS_PATH
  let jsonOutput: string | undefined
  const caseFilter = new Set<string>()

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]
    const next = () => {
      const value = argv[++i]
      if (!value) throw new Error(`Missing value for ${arg}`)
      return value
    }
    if (arg === '--corpus') corpusPath = next()
    else if (arg === '--verify-bin') verifyBin = next()
    else if (arg === '--mutations') mutationsPath = next()
    else if (arg === '--json') jsonOutput = next()
    else if (arg === '--case') caseFilter.add(next())
    else throw new Error(`Unknown argument: ${arg}`)
  }

  if (!corpusPath) {
    throw new Error(
      'Usage: node scripts/verify/run-guide-mutations.ts --corpus CORPUS_JSON [--verify-bin BIN] [--mutations JSON] [--json REPORT] [--case ID]',
    )
  }
  return { corpusPath, verifyBin, mutationsPath, jsonOutput, caseFilter }
}

async function main(): Promise<void> {
  const args = parseCliArgs(process.argv.slice(2))
  if (!fs.existsSync(args.corpusPath)) {
    throw new Error(`Missing corpus file: ${args.corpusPath}`)
  }
  if (!fs.existsSync(args.verifyBin)) {
    throw new Error(`Missing clannad-verify binary: ${args.verifyBin}`)
  }

  const corpus = loadMutationCorpus(args.mutationsPath)
  const selected =
    args.caseFilter.size > 0 ? corpus.mutations.filter((m) => args.caseFilter.has(m.id)) : corpus.mutations
  if (selected.length === 0) {
    throw new Error(`No mutation cases matched filter: ${[...args.caseFilter].join(', ')}`)
  }

  const concurrency = getMutationConcurrency(selected.length)
  const results = await runWithConcurrency(selected, concurrency, (entry) =>
    runMutationCase(entry, { corpusPath: args.corpusPath, verifyBin: args.verifyBin }),
  )

  for (const result of results) {
    const statusLabel = result.actual === 'error' ? 'ERROR' : result.matchedExpectation ? 'OK' : 'MISMATCH'
    const detail = result.stage ? ` [${result.stage}] ${result.diagnostic}` : ''
    console.log(
      `${statusLabel} ${result.id} (${result.family}): expected=${result.expected} actual=${result.actual} (${result.durationMs} ms)${detail}`,
    )
  }

  const summary = summarizeResults(results)
  if (args.jsonOutput) {
    fs.mkdirSync(path.dirname(path.resolve(args.jsonOutput)), { recursive: true })
    fs.writeFileSync(args.jsonOutput, JSON.stringify(summary, null, 2) + '\n')
  }

  console.log(
    `\nSummary: ${summary.rejected}/${summary.total} rejected (${summary.semanticMutationDetectionRate}% semantic-mutation-detection-rate), ` +
      `${summary.knownGaps} known-gap, ${summary.harnessErrors} harness-error, ` +
      `${summary.unexpectedPasses} unexpected-pass, ${summary.unexpectedRejections} unexpected-rejection.`,
  )

  if (
    summary.harnessErrors > 0 ||
    summary.unexpectedPasses > 0 ||
    summary.unexpectedRejections > 0 ||
    summary.cases.some((c) => !c.matchedExpectation)
  ) {
    process.exit(1)
  }
}

const selfUrl = new URL(import.meta.url)
selfUrl.search = ''
if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(selfUrl)) {
  await main()
}
