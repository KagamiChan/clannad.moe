import { execFileSync } from 'node:child_process'
import { appendFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

export type CheckScopeResult = {
  runWeb: boolean
  warning?: string
}

export const NON_WEB_PREFIXES: readonly string[] = ['formal/', 'tools/', 'docs/', 'scripts/verify/']

export const NON_WEB_FILES: ReadonlySet<string> = new Set(['.github/workflows/verify-lean.yml'])

function normalizePath(file: string): string {
  return file.replaceAll('\\', '/').trim()
}

export function isNonWebFile(rawFile: string): boolean {
  const file = normalizePath(rawFile)
  if (!file || file.startsWith('../') || file.includes('/../')) return false
  if (NON_WEB_FILES.has(file)) return true
  return NON_WEB_PREFIXES.some((prefix) => file.startsWith(prefix))
}

export function classifyCheckScope(options: {
  eventName: string
  changedFiles: readonly string[] | null
}): CheckScopeResult {
  if (options.eventName !== 'pull_request' && options.eventName !== 'push') {
    return { runWeb: true }
  }

  if (options.changedFiles === null) {
    return {
      runWeb: true,
      warning: 'Git diff parents unavailable; running full web checks.',
    }
  }

  if (options.changedFiles.length === 0) {
    return {
      runWeb: true,
      warning: 'No changed files detected; running full web checks.',
    }
  }

  const allNonWeb = options.changedFiles.every((file) => isNonWebFile(file))
  return { runWeb: !allNonWeb }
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

function readChangedFiles(eventName: string, beforeSha: string | undefined): string[] | null {
  if (eventName === 'pull_request') {
    if (!gitRefExists('HEAD^1') || !gitRefExists('HEAD^2')) return null
    return gitDiffFiles('HEAD^1', 'HEAD')
  }

  if (eventName === 'push') {
    const base = beforeSha?.trim() ?? ''
    if (!base || /^0+$/.test(base) || !gitRefExists(base)) return null
    return gitDiffFiles(base, 'HEAD')
  }

  return null
}

function main(): void {
  const eventName = process.env.EVENT_NAME ?? ''
  const beforeSha = process.env.BEFORE_SHA
  const changedFiles =
    eventName === 'pull_request' || eventName === 'push' ? readChangedFiles(eventName, beforeSha) : null
  const result = classifyCheckScope({ eventName, changedFiles })

  if (result.warning) {
    console.log(`::warning::${result.warning}`)
  }

  const line = `run-web=${result.runWeb}\n`
  const outputPath = process.env.GITHUB_OUTPUT
  if (outputPath) {
    appendFileSync(outputPath, line, 'utf8')
  } else {
    process.stdout.write(line)
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main()
}
