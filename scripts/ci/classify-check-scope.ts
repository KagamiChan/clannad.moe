import { execFileSync } from 'node:child_process'
import { appendFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

export type CheckScopeResult = {
  runWeb: boolean
  runNonWebChecks: boolean
  warning?: string
}

export const DOCS_ONLY_PREFIXES: readonly string[] = ['docs/']

export const NON_WEB_CHECK_PREFIXES: readonly string[] = ['formal/', 'tools/', 'scripts/verify/']

export const NON_WEB_CHECK_FILES: ReadonlySet<string> = new Set([
  '.github/workflows/verify-lean.yml',
  'vitest.mutations.config.ts',
])

function normalizePath(file: string): string {
  return file.replaceAll('\\', '/').trim()
}

function isSafeRepoRelativePath(file: string): boolean {
  return Boolean(file) && !file.startsWith('../') && !file.includes('/../')
}

export function isDocsOnlyFile(rawFile: string): boolean {
  const file = normalizePath(rawFile)
  if (!isSafeRepoRelativePath(file)) return false
  return DOCS_ONLY_PREFIXES.some((prefix) => file.startsWith(prefix))
}

export function isNonWebFile(rawFile: string): boolean {
  const file = normalizePath(rawFile)
  if (!isSafeRepoRelativePath(file)) return false
  if (isDocsOnlyFile(file)) return true
  if (NON_WEB_CHECK_FILES.has(file)) return true
  return NON_WEB_CHECK_PREFIXES.some((prefix) => file.startsWith(prefix))
}

export function classifyCheckScope(options: {
  eventName: string
  changedFiles: readonly string[] | null
}): CheckScopeResult {
  if (options.eventName !== 'pull_request') {
    return { runWeb: true, runNonWebChecks: false }
  }

  if (options.changedFiles === null) {
    return {
      runWeb: true,
      runNonWebChecks: false,
      warning: 'PR merge parents unavailable; running full web checks.',
    }
  }

  if (options.changedFiles.length === 0) {
    return {
      runWeb: true,
      runNonWebChecks: false,
      warning: 'No changed files detected; running full web checks.',
    }
  }

  const allNonWeb = options.changedFiles.every((file) => isNonWebFile(file))
  if (!allNonWeb) {
    return { runWeb: true, runNonWebChecks: false }
  }

  const allDocsOnly = options.changedFiles.every((file) => isDocsOnlyFile(file))
  return { runWeb: false, runNonWebChecks: !allDocsOnly }
}

function gitRefExists(ref: string): boolean {
  try {
    execFileSync('git', ['rev-parse', '--verify', '-q', ref], { stdio: 'ignore' })
    return true
  } catch {
    return false
  }
}

function gitDiffFiles(baseRef: string, headRef: string): string[] | null {
  try {
    const stdout = execFileSync(
      'git',
      ['-c', 'core.quotePath=false', 'diff', '--name-only', '--no-renames', baseRef, headRef],
      { encoding: 'utf8' },
    )
    return stdout
      .split(/\r?\n/)
      .map((line) => line.trim())
      .filter(Boolean)
  } catch {
    return null
  }
}

function readPullRequestChangedFiles(): string[] | null {
  if (!gitRefExists('HEAD^1') || !gitRefExists('HEAD^2')) return null
  return gitDiffFiles('HEAD^1', 'HEAD')
}

function main(): void {
  const eventName = process.env.EVENT_NAME ?? ''
  const changedFiles = eventName === 'pull_request' ? readPullRequestChangedFiles() : null
  const result = classifyCheckScope({ eventName, changedFiles })

  if (result.warning) {
    console.log(`::warning::${result.warning}`)
  }

  const lines = `run-web=${result.runWeb}\nrun-non-web-checks=${result.runNonWebChecks}\n`
  const outputPath = process.env.GITHUB_OUTPUT
  if (outputPath) {
    appendFileSync(outputPath, lines, 'utf8')
  } else {
    process.stdout.write(lines)
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main()
}
