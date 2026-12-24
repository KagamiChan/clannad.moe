#!/usr/bin/env node
// End-to-end guide JSON mutation runner.
//
//   node scripts/verify/run-guide-mutations.ts --corpus /path/to/corpus.json [--verify-bin PATH] [--json REPORT]
//
// Copies data/ into an isolated temporary directory per mutation case, applies
// the declarative JSON patch, runs TypeScript validation, planner export, and
// targeted Lean verification, and emits a reproducible JSON summary report.
import { spawnSync } from 'node:child_process'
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
] as const

export type DeclarationFamily = (typeof DECLARATION_FAMILIES)[number]

export const VERIFY_DOMAINS = ['graph', 'history', 'persistent', 'menus', 'jumps', 'badges', 'planner'] as const
export type VerifyDomain = (typeof VERIFY_DOMAINS)[number]

const patchOpSchema = z.discriminatedUnion('op', [
  z.strictObject({ op: z.literal('test'), path: z.string().startsWith('/'), value: z.unknown() }),
  z.strictObject({ op: z.literal('replace'), path: z.string().startsWith('/'), value: z.unknown() }),
  z.strictObject({ op: z.literal('add'), path: z.string().startsWith('/'), value: z.unknown() }),
  z.strictObject({ op: z.literal('remove'), path: z.string().startsWith('/') }),
])

export type JsonPatchOp = z.infer<typeof patchOpSchema>

const mutationCaseSchema = z.strictObject({
  id: z.string().min(1),
  family: z.enum(DECLARATION_FAMILIES),
  description: z.string().min(1),
  file: z.string().min(1),
  patches: z.array(patchOpSchema).min(1),
  scope: z.strictObject({
    sectionId: z.string().min(1).optional(),
    only: z.enum(VERIFY_DOMAINS).optional(),
  }),
  expected: z.enum(['rejected', 'known-gap']),
})

export type MutationCase = z.infer<typeof mutationCaseSchema>

const mutationCorpusSchema = z.strictObject({
  schemaVersion: z.literal(1),
  mutations: z.array(mutationCaseSchema).min(1),
})

export type MutationCorpus = z.infer<typeof mutationCorpusSchema>

export type FailureStage = 'validate' | 'planner-export' | 'lean-verify'

export interface MutationCaseResult {
  id: string
  family: DeclarationFamily
  file: string
  expected: 'rejected' | 'known-gap'
  actual: 'rejected' | 'passed'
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
  const unexpectedPasses = cases.filter((c) => c.expected === 'rejected' && c.actual === 'passed').length
  const unexpectedRejections = cases.filter((c) => c.expected === 'known-gap' && c.actual === 'rejected').length
  const semanticMutationDetectionRate = total === 0 ? 0 : Math.round((rejected / total) * 10000) / 100
  return {
    schemaVersion: 1,
    total,
    rejected,
    knownGaps,
    unexpectedPasses,
    unexpectedRejections,
    semanticMutationDetectionRate,
    cases: [...cases],
  }
}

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

interface LeanFinding {
  kind: string
  id: string
  status: string
  message: string
}

function extractLeanDiagnostic(reportPath: string, stdout: string, stderr: string): string {
  if (fs.existsSync(reportPath)) {
    try {
      const report = JSON.parse(fs.readFileSync(reportPath, 'utf8')) as { results?: LeanFinding[] }
      const failing = report.results?.find((r) => r.status !== 'PASS')
      if (failing) return `${failing.status} [${failing.kind}] ${failing.id}: ${failing.message}`
    } catch {
      // Fall back to process output if JSON report was incomplete.
    }
  }
  return firstDiagnosticLine(stdout, stderr)
}

function runCommand(cmd: string, args: string[], cwd: string): { ok: boolean; stdout: string; stderr: string } {
  const result = spawnSync(cmd, args, {
    cwd,
    encoding: 'utf8',
    maxBuffer: 32 * 1024 * 1024,
  })
  if (result.error) {
    return { ok: false, stdout: result.stdout ?? '', stderr: result.error.message }
  }
  return {
    ok: result.status === 0,
    stdout: result.stdout ?? '',
    stderr: result.stderr ?? '',
  }
}

export function runMutationCase(
  entry: MutationCase,
  options: { corpusPath: string; verifyBin: string; dataDir?: string },
): MutationCaseResult {
  const start = Date.now()
  const sourceDataDir = options.dataDir ?? path.join(REPO_ROOT, 'data')
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), `clannad-mutation-${entry.id}-`))
  try {
    const mutatedDataDir = path.join(tmpDir, 'data')
    fs.cpSync(sourceDataDir, mutatedDataDir, { recursive: true })

    const targetPath = path.join(mutatedDataDir, entry.file)
    const original: unknown = JSON.parse(fs.readFileSync(targetPath, 'utf8'))
    const mutated = applyJsonPatches(original, entry.patches)
    fs.writeFileSync(targetPath, JSON.stringify(mutated, null, 2) + '\n')

    // Stage 1: TypeScript validation
    const validate = runCommand(
      process.execPath,
      [path.join(REPO_ROOT, 'scripts/web/validate.ts'), '--data', mutatedDataDir],
      REPO_ROOT,
    )
    if (!validate.ok) {
      return {
        id: entry.id,
        family: entry.family,
        file: entry.file,
        expected: entry.expected,
        actual: 'rejected',
        matchedExpectation: entry.expected === 'rejected',
        stage: 'validate',
        diagnostic: firstDiagnosticLine(validate.stdout, validate.stderr),
        durationMs: Date.now() - start,
      }
    }

    // Stage 2: Planner export
    const plannerGraphPath = path.join(tmpDir, 'planner-graph.json')
    const plannerExport = runCommand(
      process.execPath,
      [path.join(REPO_ROOT, 'scripts/planner/export-planner-graph.ts'), '--data', mutatedDataDir, plannerGraphPath],
      REPO_ROOT,
    )
    if (!plannerExport.ok) {
      return {
        id: entry.id,
        family: entry.family,
        file: entry.file,
        expected: entry.expected,
        actual: 'rejected',
        matchedExpectation: entry.expected === 'rejected',
        stage: 'planner-export',
        diagnostic: firstDiagnosticLine(plannerExport.stdout, plannerExport.stderr),
        durationMs: Date.now() - start,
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
    if (!entry.scope.sectionId && (!entry.scope.only || entry.scope.only === 'planner')) {
      verifyArgs.push('--planner-graph', plannerGraphPath)
    }

    const leanVerify = runCommand(path.resolve(options.verifyBin), verifyArgs, path.join(REPO_ROOT, 'formal'))
    if (!leanVerify.ok) {
      return {
        id: entry.id,
        family: entry.family,
        file: entry.file,
        expected: entry.expected,
        actual: 'rejected',
        matchedExpectation: entry.expected === 'rejected',
        stage: 'lean-verify',
        diagnostic: extractLeanDiagnostic(verifyReportPath, leanVerify.stdout, leanVerify.stderr),
        durationMs: Date.now() - start,
      }
    }

    return {
      id: entry.id,
      family: entry.family,
      file: entry.file,
      expected: entry.expected,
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

function main(): void {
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

  const results: MutationCaseResult[] = []
  for (const entry of selected) {
    const result = runMutationCase(entry, { corpusPath: args.corpusPath, verifyBin: args.verifyBin })
    results.push(result)
    const statusLabel = result.matchedExpectation ? 'OK' : 'MISMATCH'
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
      `${summary.knownGaps} known-gap, ${summary.unexpectedPasses} unexpected-pass, ${summary.unexpectedRejections} unexpected-rejection.`,
  )

  if (summary.unexpectedPasses > 0 || summary.unexpectedRejections > 0) {
    process.exit(1)
  }
}

const selfUrl = new URL(import.meta.url)
selfUrl.search = ''
if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(selfUrl)) {
  main()
}
