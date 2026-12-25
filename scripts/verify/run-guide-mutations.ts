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
import { fileURLToPath, pathToFileURL } from 'node:url'
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads'
import { ZodError, z } from 'zod'
import { buildPlannerExport, type PlannerExportOptions } from '../planner/export-planner-graph.ts'
import { generateGraph, type generatePlanner } from '../planner/generate-planner.ts'
import { GuideValidationError, loadGuide } from '../planner/guide-loader.ts'
import { validateGuide } from '../web/validate-guide.ts'
import { scanUiSources, type UiSourceScan } from '../web/validate-ui.ts'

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
  'menuLoop',
] as const

export type DeclarationFamily = (typeof DECLARATION_FAMILIES)[number]

export const VERIFY_DOMAINS = [
  'graph',
  'history',
  'persistent',
  'menus',
  'jumps',
  'badges',
  'planner',
  'deadlines',
] as const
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
        targetId: z.string().min(1).optional(),
      })
      .refine((s) => !(s.only === 'planner' && s.sectionId !== undefined), {
        message: "scope.only === 'planner' cannot be combined with scope.sectionId",
      })
      .refine((s) => !(s.only === 'deadlines' && s.sectionId !== undefined), {
        message: "scope.only === 'deadlines' cannot be combined with scope.sectionId",
      })
      .refine((s) => !(s.targetId !== undefined && s.only !== 'planner'), {
        message: "scope.targetId requires scope.only === 'planner'",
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
  return (
    entry.scope.only === 'planner' || entry.scope.only === 'deadlines' || (!entry.scope.only && !entry.scope.sectionId)
  )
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

function isJsCrashError(error: unknown): boolean {
  if (
    error instanceof TypeError ||
    error instanceof ReferenceError ||
    error instanceof RangeError ||
    error instanceof SyntaxError ||
    error instanceof URIError ||
    error instanceof EvalError
  ) {
    return true
  }
  if (error && typeof error === 'object' && 'code' in error) {
    const code = (error as { code?: unknown }).code
    if (typeof code === 'string' && (code.startsWith('ERR_') || code === 'ENOENT' || code === 'EACCES')) {
      return true
    }
  }
  return false
}

const UI_SCAN_PACKAGES = ['packages/web', 'packages/core'] as const

function scanRepoUiSources(rootDir = REPO_ROOT): UiSourceScan {
  return scanUiSources(UI_SCAN_PACKAGES.map((pkg) => path.join(rootDir, pkg)))
}

export interface InProcessValidateResult {
  outcome: StageOutcome
  guide?: ReturnType<typeof loadGuide>
}

export function runValidateInProcess(
  dataDir: string,
  rootDir = REPO_ROOT,
  uiScan?: UiSourceScan,
): InProcessValidateResult {
  const dataUrl = pathToFileURL(path.resolve(dataDir) + path.sep)
  let guide: ReturnType<typeof loadGuide>
  try {
    guide = loadGuide(dataUrl)
  } catch (error) {
    if (error instanceof GuideValidationError || error instanceof ZodError) {
      const detail = error.message.replace(/\s*\n\s*/g, ' ').trim()
      return { outcome: { status: 'rejected', diagnostic: detail } }
    }
    const detail = error instanceof Error ? error.message : String(error)
    return { outcome: { status: 'error', diagnostic: `validate failed unexpectedly: ${detail}` } }
  }
  try {
    const { graph: planner } = generateGraph(guide)
    const { errors } = validateGuide(guide, { planner, rootDir, uiScan })
    if (errors.length > 0) {
      return { outcome: { status: 'rejected', diagnostic: errors[0] } }
    }
    return { outcome: { status: 'passed' }, guide }
  } catch (error) {
    if (error instanceof GuideValidationError || error instanceof ZodError) {
      const detail = error.message.replace(/\s*\n\s*/g, ' ').trim()
      return { outcome: { status: 'rejected', diagnostic: detail } }
    }
    const detail = error instanceof Error ? error.message : String(error)
    return { outcome: { status: 'error', diagnostic: `validate failed unexpectedly: ${detail}` } }
  }
}

export function runPlannerExportInProcess(
  guide: ReturnType<typeof loadGuide>,
  outputPath: string,
  planner?: ReturnType<typeof generatePlanner>,
  options?: PlannerExportOptions,
): StageOutcome {
  try {
    const exported = buildPlannerExport(guide, planner, options)
    fs.writeFileSync(outputPath, JSON.stringify(exported) + '\n')
    return { status: 'passed' }
  } catch (error) {
    const detail = error instanceof Error ? error.message : String(error)
    if (isJsCrashError(error)) {
      return { status: 'error', diagnostic: `planner-export failed unexpectedly: ${detail}` }
    }
    return { status: 'rejected', diagnostic: detail }
  }
}

export interface BatchMutationManifestCase {
  id: string
  dataDir: string
  output: string
  sectionId?: string
  only?: VerifyDomain
  targetId?: string
  plannerGraph?: string
  strict: boolean
}

export interface BatchMutationManifest {
  schemaVersion: 1
  resultsOutput: string
  cases: BatchMutationManifestCase[]
}

export interface BatchMutationCaseStatus {
  id: string
  exitCode: number
  error?: string | null
  cacheHit?: boolean
  durationMs?: number
}

export interface BatchMutationSummary {
  schemaVersion: 1
  corpusParseMs: number
  cacheHits: number
  cacheMisses: number
  cases: BatchMutationCaseStatus[]
}

function readBatchSummary(summaryPath: string): BatchMutationSummary | null {
  if (!fs.existsSync(summaryPath)) return null
  try {
    const parsed = JSON.parse(fs.readFileSync(summaryPath, 'utf8')) as Partial<BatchMutationSummary>
    if (!parsed || parsed.schemaVersion !== 1 || !Array.isArray(parsed.cases)) return null
    return parsed as BatchMutationSummary
  } catch {
    return null
  }
}

function makeStageResultWithDuration(
  entry: MutationCase,
  stage: FailureStage,
  outcome: Exclude<StageOutcome, { status: 'passed' }>,
  durationMs: number,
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
    durationMs,
  }
}

function makeStageResult(
  entry: MutationCase,
  stage: FailureStage,
  outcome: Exclude<StageOutcome, { status: 'passed' }>,
  start: number,
): MutationCaseResult {
  return makeStageResultWithDuration(entry, stage, outcome, Date.now() - start)
}

export async function runMutationCase(
  entry: MutationCase,
  options: { corpusPath: string; verifyBin: string; dataDir?: string; commandRunner?: CommandRunner },
): Promise<MutationCaseResult> {
  if (entry.scope.only === 'planner' && entry.scope.sectionId !== undefined) {
    throw new Error(`Invalid scope in ${entry.id}: --only planner cannot be combined with --section`)
  }
  if (entry.scope.only === 'deadlines' && entry.scope.sectionId !== undefined) {
    throw new Error(`Invalid scope in ${entry.id}: --only deadlines cannot be combined with --section`)
  }
  if (entry.scope.targetId !== undefined && entry.scope.only !== 'planner') {
    throw new Error(`Invalid scope in ${entry.id}: --target requires --only planner`)
  }
  const start = Date.now()
  const useSubprocessStages = options.commandRunner !== undefined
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
    let validatedGuide: ReturnType<typeof loadGuide> | undefined
    if (useSubprocessStages) {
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
    } else {
      const { outcome: validate, guide } = runValidateInProcess(mutatedDataDir)
      if (validate.status !== 'passed') {
        return makeStageResult(entry, 'validate', validate, start)
      }
      validatedGuide = guide
    }

    // Stage 2: Conditional planner export (computes generatePlanner lazily)
    const includePlannerGraph = needsPlannerGraph(entry)
    const plannerGraphPath = path.join(tmpDir, 'planner-graph.json')
    if (shouldRunPlannerExport(entry)) {
      const plannerExport = useSubprocessStages
        ? classifyPlannerExportResult(
            await execCommand(
              process.execPath,
              [
                path.join(REPO_ROOT, 'scripts/planner/export-planner-graph.ts'),
                '--data',
                mutatedDataDir,
                plannerGraphPath,
              ],
              REPO_ROOT,
            ),
          )
        : runPlannerExportInProcess(
            validatedGuide!,
            plannerGraphPath,
            undefined,
            entry.scope.targetId || entry.scope.only === 'deadlines' ? { skipHintsAndResumes: true } : undefined,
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
    if (entry.scope.targetId) {
      verifyArgs.push('--target', entry.scope.targetId)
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

interface StageWorkerTask {
  index: number
  entry: MutationCase
  sourceDataDir: string
  caseDir: string
}

type StageWorkerOutput =
  | { kind: 'done'; index: number; result: MutationCaseResult }
  | {
      kind: 'lean'
      index: number
      stageDurationMs: number
      dataDir: string
      reportPath: string
      plannerGraphPath?: string
    }

function executeStage1And2(
  task: StageWorkerTask,
  runValidate: (dataDir: string) => InProcessValidateResult = runValidateInProcess,
  runPlannerExport: (
    guide: ReturnType<typeof loadGuide>,
    outputPath: string,
    planner?: ReturnType<typeof generatePlanner>,
    options?: PlannerExportOptions,
  ) => StageOutcome = runPlannerExportInProcess,
): StageWorkerOutput {
  const { index, entry, sourceDataDir, caseDir } = task
  const start = Date.now()
  fs.mkdirSync(caseDir, { recursive: true })

  const sourceTargetPath = path.join(sourceDataDir, entry.file)
  const original: unknown = JSON.parse(fs.readFileSync(sourceTargetPath, 'utf8'))
  const mutated = applyJsonPatches(original, entry.patches)
  const mutatedContent = JSON.stringify(mutated, null, 2) + '\n'

  const mutatedDataDir = path.join(caseDir, 'data')
  stageMutatedDataDir(sourceDataDir, mutatedDataDir, entry.file, mutatedContent)

  // Stage 1: In-process TypeScript validation
  const { outcome: validate, guide } = runValidate(mutatedDataDir)
  if (validate.status !== 'passed') {
    return { kind: 'done', index, result: makeStageResult(entry, 'validate', validate, start) }
  }

  // Stage 2: Conditional in-process planner export (computes generatePlanner lazily)
  const includePlannerGraph = needsPlannerGraph(entry)
  const plannerGraphPath = path.join(caseDir, 'planner-graph.json')
  if (shouldRunPlannerExport(entry)) {
    const exportOptions =
      entry.scope.targetId || entry.scope.only === 'deadlines' ? { skipHintsAndResumes: true } : undefined
    const plannerExport = runPlannerExport(guide!, plannerGraphPath, undefined, exportOptions)
    if (plannerExport.status !== 'passed') {
      return { kind: 'done', index, result: makeStageResult(entry, 'planner-export', plannerExport, start) }
    }
  }

  return {
    kind: 'lean',
    index,
    stageDurationMs: Date.now() - start,
    dataDir: mutatedDataDir,
    reportPath: path.join(caseDir, 'lean-report.json'),
    plannerGraphPath: includePlannerGraph ? plannerGraphPath : undefined,
  }
}

async function runStage1And2InWorkers(
  tasks: readonly StageWorkerTask[],
  uiScan?: UiSourceScan,
): Promise<StageWorkerOutput[]> {
  const workerCount = getMutationConcurrency(tasks.length)
  if (workerCount <= 1) {
    const runValidate = (dataDir: string) => runValidateInProcess(dataDir, REPO_ROOT, uiScan)
    return tasks.map((task) => executeStage1And2(task, runValidate))
  }

  const workerScript = fileURLToPath(selfUrl)
  const outputs = new Array<StageWorkerOutput>(tasks.length)
  let nextTask = 0

  const workerExecArgv = process.execArgv.filter((arg, idx, arr) => {
    if (arg.startsWith('--input-type')) return false
    if (idx > 0 && arr[idx - 1] === '--input-type') return false
    return true
  })
  const workers = Array.from(
    { length: workerCount },
    () => new Worker(workerScript, { workerData: { stageWorker: true, uiScan }, execArgv: workerExecArgv }),
  )
  try {
    await Promise.all(
      workers.map(
        (worker) =>
          new Promise<void>((resolve, reject) => {
            const dispatch = () => {
              if (nextTask >= tasks.length) {
                resolve()
                return
              }
              worker.postMessage(tasks[nextTask++])
            }
            worker.on('message', (msg: StageWorkerOutput) => {
              outputs[msg.index] = msg
              dispatch()
            })
            worker.on('error', reject)
            dispatch()
          }),
      ),
    )
  } finally {
    await Promise.all(workers.map((worker) => worker.terminate()))
  }
  return outputs
}

export async function runMutationSuite(
  entries: readonly MutationCase[],
  options: {
    corpusPath: string
    verifyBin: string
    dataDir?: string
    commandRunner?: CommandRunner
    validateRunner?: (dataDir: string) => InProcessValidateResult
    plannerExportRunner?: (
      guide: ReturnType<typeof loadGuide>,
      outputPath: string,
      planner?: ReturnType<typeof generatePlanner>,
      options?: PlannerExportOptions,
    ) => StageOutcome
  },
): Promise<MutationCaseResult[]> {
  for (const entry of entries) {
    if (entry.scope.only === 'planner' && entry.scope.sectionId !== undefined) {
      throw new Error(`Invalid scope in ${entry.id}: --only planner cannot be combined with --section`)
    }
    if (entry.scope.only === 'deadlines' && entry.scope.sectionId !== undefined) {
      throw new Error(`Invalid scope in ${entry.id}: --only deadlines cannot be combined with --section`)
    }
    if (entry.scope.targetId !== undefined && entry.scope.only !== 'planner') {
      throw new Error(`Invalid scope in ${entry.id}: --target requires --only planner`)
    }
  }
  if (entries.length === 0) return []

  const execCommand = options.commandRunner ?? runCommand
  const sourceDataDir = options.dataDir ?? path.join(REPO_ROOT, 'data')
  const batchTmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'clannad-mutation-batch-'))

  interface QueuedLeanCase {
    index: number
    entry: MutationCase
    stageDurationMs: number
    dataDir: string
    reportPath: string
    plannerGraphPath?: string
  }

  try {
    const results = new Array<MutationCaseResult>(entries.length)
    const leanQueue: QueuedLeanCase[] = []

    const tasks: StageWorkerTask[] = entries.map((entry, index) => ({
      index,
      entry,
      sourceDataDir,
      caseDir: path.join(batchTmpDir, `${index}-${entry.id}`),
    }))

    const useWorkers =
      isMainThread &&
      entries.length > 1 &&
      options.validateRunner === undefined &&
      options.plannerExportRunner === undefined
    const uiScan = options.validateRunner === undefined ? scanRepoUiSources(REPO_ROOT) : undefined
    const inlineValidate =
      options.validateRunner ?? ((dataDir: string) => runValidateInProcess(dataDir, REPO_ROOT, uiScan))
    const stageOutputs = useWorkers
      ? await runStage1And2InWorkers(tasks, uiScan)
      : tasks.map((task) => executeStage1And2(task, inlineValidate, options.plannerExportRunner))

    for (const out of stageOutputs) {
      if (out.kind === 'done') {
        results[out.index] = out.result
      } else {
        leanQueue.push({
          index: out.index,
          entry: entries[out.index],
          stageDurationMs: out.stageDurationMs,
          dataDir: out.dataDir,
          reportPath: out.reportPath,
          plannerGraphPath: out.plannerGraphPath,
        })
      }
    }

    // Stage 3: Single batched Lean verification reusing parsed corpus and Tags-keyed index cache
    if (leanQueue.length > 0) {
      const manifestPath = path.join(batchTmpDir, 'manifest.json')
      const summaryPath = path.join(batchTmpDir, 'batch-summary.json')
      const manifest: BatchMutationManifest = {
        schemaVersion: 1,
        resultsOutput: summaryPath,
        cases: leanQueue.map((item) => ({
          id: item.entry.id,
          dataDir: item.dataDir,
          output: item.reportPath,
          ...(item.entry.scope.sectionId ? { sectionId: item.entry.scope.sectionId } : {}),
          ...(item.entry.scope.only ? { only: item.entry.scope.only } : {}),
          ...(item.entry.scope.targetId ? { targetId: item.entry.scope.targetId } : {}),
          ...(item.plannerGraphPath ? { plannerGraph: item.plannerGraphPath } : {}),
          strict: true,
        })),
      }
      fs.writeFileSync(manifestPath, JSON.stringify(manifest, null, 2) + '\n')

      const batchStart = Date.now()
      const batchResult = await execCommand(
        path.resolve(options.verifyBin),
        ['--batch-mutations', manifestPath, '--corpus', path.resolve(options.corpusPath)],
        path.join(REPO_ROOT, 'formal'),
      )
      const batchElapsedMs = Date.now() - batchStart
      const batchSummary = readBatchSummary(summaryPath)

      if (batchResult.error || batchResult.signal || batchResult.exitCode !== 0 || !batchSummary) {
        const batchErrorOutcome: Exclude<StageOutcome, { status: 'passed' }> =
          batchResult.error || batchResult.signal || batchResult.exitCode !== 0
            ? { status: 'error', diagnostic: formatProcessError('lean-verify', batchResult) }
            : { status: 'error', diagnostic: 'lean-verify batch mode exited 0 without producing batch summary' }
        for (const item of leanQueue) {
          results[item.index] = makeStageResultWithDuration(
            item.entry,
            'lean-verify',
            batchErrorOutcome,
            item.stageDurationMs + batchElapsedMs,
          )
        }
      } else {
        const statusById = new Map<string, BatchMutationCaseStatus>()
        for (const status of batchSummary.cases) {
          statusById.set(status.id, status)
        }
        for (const item of leanQueue) {
          const caseStatus = statusById.get(item.entry.id)
          if (!caseStatus) {
            results[item.index] = makeStageResultWithDuration(
              item.entry,
              'lean-verify',
              { status: 'error', diagnostic: `lean-verify batch summary omitted case ${item.entry.id}` },
              item.stageDurationMs,
            )
            continue
          }
          const durationMs = item.stageDurationMs + (caseStatus.durationMs ?? 0)
          const leanVerify = classifyLeanVerifyResult(
            {
              exitCode: caseStatus.exitCode,
              signal: null,
              error: null,
              stdout: '',
              stderr: caseStatus.error ?? '',
            },
            item.reportPath,
          )
          if (leanVerify.status !== 'passed') {
            results[item.index] = makeStageResultWithDuration(item.entry, 'lean-verify', leanVerify, durationMs)
          } else {
            results[item.index] = {
              id: item.entry.id,
              family: item.entry.family,
              file: item.entry.file,
              expected: item.entry.expected,
              ...(item.entry.expectedStage ? { expectedStage: item.entry.expectedStage } : {}),
              actual: 'passed',
              matchedExpectation: item.entry.expected === 'known-gap',
              stage: null,
              diagnostic: null,
              durationMs,
            }
          }
        }
      }
    }

    return results
  } finally {
    fs.rmSync(batchTmpDir, { recursive: true, force: true })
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

  const results = await runMutationSuite(selected, { corpusPath: args.corpusPath, verifyBin: args.verifyBin })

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
if (!isMainThread && parentPort && workerData && typeof workerData === 'object' && 'stageWorker' in workerData) {
  const uiScan = (workerData as { uiScan?: UiSourceScan }).uiScan
  const runValidate = (dataDir: string) => runValidateInProcess(dataDir, REPO_ROOT, uiScan)
  parentPort.on('message', (task: StageWorkerTask) => {
    parentPort!.postMessage(executeStage1And2(task, runValidate))
  })
} else if (isMainThread && process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(selfUrl)) {
  await main()
}
