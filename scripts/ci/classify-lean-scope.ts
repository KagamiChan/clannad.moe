import { execFileSync } from 'node:child_process'
import { appendFileSync } from 'node:fs'
import { matchesGlob, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

export type VerificationDomain = 'steam' | 'clannad' | 'both'

export type ScopeResult = {
  runSteam: boolean
  runClannad: boolean
  warning?: string
}

export const VERIFICATION_INPUT_PATTERNS: readonly string[] = [
  'formal/**',
  'tools/*.py',
  'packages/core/**',
  'scripts/planner/**',
  'scripts/verify/**',
  'scripts/web/validate.ts',
  'scripts/web/validate-*.ts',
  'scripts/ci/classify-lean-scope.ts',
  'data/manifest.json',
  'data/menus.json',
  'data/planner-preferences.json',
  'data/save-bindings.json',
  'data/steam-achievements.json',
  'data/sections/**/*.json',
  'data/locales/*/menus.json',
  'data/locales/*/sections/**/*.json',
  'data/steam/*/*.json',
  '.github/workflows/verify-lean.yml',
]

export const CLANNAD_PACKAGE_FILES: ReadonlySet<string> = new Set([
  'package.json',
  'pnpm-lock.yaml',
  'pnpm-workspace.yaml',
])

export const CLANNAD_ROOT_DATA_FILES: ReadonlySet<string> = new Set([
  'data/manifest.json',
  'data/menus.json',
  'data/planner-preferences.json',
  'data/save-bindings.json',
  'data/steam-achievements.json',
])

export const SHARED_CLANNAD_MODULES: ReadonlySet<string> = new Set([
  'formal/Clannad/Certificate.lean',
  'formal/Clannad/PackedReplay.lean',
  'formal/Clannad/ReadFlow.lean',
  'formal/Clannad/Replay.lean',
  'formal/Clannad/SearchState.lean',
  'formal/Clannad/Semantics.lean',
  'formal/Clannad/Solver.lean',
  'formal/Clannad/Syntax.lean',
])

export const STEAM_CHECK_MODULES: ReadonlySet<string> = new Set([
  'formal/Checks/AirCarry.lean',
  'formal/Checks/AirCatalog.lean',
  'formal/Checks/Diagram.lean',
  'formal/Checks/Kanon.lean',
  'formal/Checks/Opportunities.lean',
  'formal/Checks/Reduction.lean',
  'formal/Checks/Required.lean',
  'formal/Checks/Steam.lean',
  'formal/Checks/SteamCatalog.lean',
  'formal/Checks/SteamCatalogReduction.lean',
  'formal/Checks/SteamTerminal.lean',
])

export const STEAM_TOOL_SCRIPTS: ReadonlySet<string> = new Set([
  'tools/air_graph.py',
  'tools/kanon_graph.py',
  'tools/pak_search.py',
  'tools/steam_anchors.py',
  'tools/steam_audit.py',
  'tools/steam_catalog.py',
  'tools/steam_diagram.py',
  'tools/steam_events.py',
  'tools/steam_goals.py',
  'tools/steam_model.py',
  'tools/steam_opportunities.py',
  'tools/steam_paths.py',
  'tools/steam_records.py',
  'tools/steam_references.py',
  'tools/steam_render.py',
  'tools/steam_routes.py',
  'tools/steam_witnesses.py',
  'tools/test_air_graph.py',
  'tools/test_kanon_graph.py',
  'tools/test_pak_search.py',
  'tools/test_steam_air_advice.py',
  'tools/test_steam_air_events.py',
  'tools/test_steam_anchors.py',
  'tools/test_steam_audit.py',
  'tools/test_steam_catalog.py',
  'tools/test_steam_diagram.py',
  'tools/test_steam_editorial.py',
  'tools/test_steam_event_closure.py',
  'tools/test_steam_event_history.py',
  'tools/test_steam_goals.py',
  'tools/test_steam_kanon_advice.py',
  'tools/test_steam_kanon_recovery.py',
  'tools/test_steam_model.py',
  'tools/test_steam_opportunities.py',
  'tools/test_steam_paths.py',
  'tools/test_steam_records.py',
  'tools/test_steam_render.py',
])

export const CLANNAD_TOOL_SCRIPTS: ReadonlySet<string> = new Set([
  'tools/ending_segments.py',
  'tools/quotient_explorer.py',
  'tools/segment_search.py',
  'tools/symbolic_reachability.py',
])

export const CLANNAD_FORMAL_ROOT_FILES: ReadonlySet<string> = new Set([
  'formal/Clannad.lean',
  'formal/Compile.lean',
  'formal/EndingCertificate.lean',
  'formal/ExportModel.lean',
  'formal/TestEngine.lean',
  'formal/VerifyMain.lean',
  'formal/VerifyTestsMain.lean',
])

export const SHARED_VERIFICATION_FILES: ReadonlySet<string> = new Set([
  ...SHARED_CLANNAD_MODULES,
  'formal/Axioms.lean',
  'formal/lakefile.toml',
  'formal/lean-toolchain',
  '.github/workflows/verify-lean.yml',
  'scripts/ci/classify-lean-scope.ts',
])

function normalizePath(file: string): string {
  return file.replaceAll('\\', '/').trim()
}

export function isVerificationInput(rawFile: string): boolean {
  const file = normalizePath(rawFile)
  if (!file) return false
  if (CLANNAD_PACKAGE_FILES.has(file)) return true
  return VERIFICATION_INPUT_PATTERNS.some((pattern) => matchesGlob(file, pattern))
}

export function classifyVerificationFile(rawFile: string): VerificationDomain {
  const file = normalizePath(rawFile)

  if (SHARED_VERIFICATION_FILES.has(file)) return 'both'

  if (
    matchesGlob(file, 'data/steam/*/*.json') ||
    file.startsWith('formal/Steam/') ||
    file.startsWith('formal/Kanon/') ||
    file.startsWith('formal/Air/') ||
    file === 'formal/SteamVerify.lean' ||
    STEAM_CHECK_MODULES.has(file) ||
    STEAM_TOOL_SCRIPTS.has(file)
  ) {
    return 'steam'
  }

  if (
    file.startsWith('packages/core/') ||
    file.startsWith('scripts/planner/') ||
    file.startsWith('scripts/verify/') ||
    file === 'scripts/web/validate.ts' ||
    matchesGlob(file, 'scripts/web/validate-*.ts') ||
    CLANNAD_PACKAGE_FILES.has(file) ||
    CLANNAD_ROOT_DATA_FILES.has(file) ||
    matchesGlob(file, 'data/sections/**/*.json') ||
    matchesGlob(file, 'data/locales/*/menus.json') ||
    matchesGlob(file, 'data/locales/*/sections/**/*.json') ||
    CLANNAD_TOOL_SCRIPTS.has(file) ||
    CLANNAD_FORMAL_ROOT_FILES.has(file) ||
    file.startsWith('formal/Clannad/') ||
    file.startsWith('formal/Compiler/') ||
    file.startsWith('formal/Checks/')
  ) {
    return 'clannad'
  }

  return 'both'
}

export function classifyScope(options: { eventName: string; changedFiles: readonly string[] | null }): ScopeResult {
  if (options.eventName !== 'pull_request') {
    return { runSteam: true, runClannad: true }
  }

  if (options.changedFiles === null) {
    return {
      runSteam: true,
      runClannad: true,
      warning: 'PR merge parents unavailable; running both Steam and CLANNAD verification.',
    }
  }

  let runSteam = false
  let runClannad = false

  for (const rawFile of options.changedFiles) {
    if (!isVerificationInput(rawFile)) continue
    const domain = classifyVerificationFile(rawFile)
    if (domain === 'steam') runSteam = true
    else if (domain === 'clannad') runClannad = true
    else {
      runSteam = true
      runClannad = true
      break
    }
  }

  if (!runSteam && !runClannad) {
    return {
      runSteam: true,
      runClannad: true,
      warning: 'No domain-specific verification path matched; running both Steam and CLANNAD verification.',
    }
  }

  return { runSteam, runClannad }
}

function gitRefExists(ref: string): boolean {
  try {
    execFileSync('git', ['rev-parse', '--verify', '-q', ref], { stdio: 'ignore' })
    return true
  } catch {
    return false
  }
}

function readPullRequestChangedFiles(): string[] | null {
  if (!gitRefExists('HEAD^1') || !gitRefExists('HEAD^2')) return null
  const stdout = execFileSync('git', ['-c', 'core.quotePath=false', 'diff', '--name-only', 'HEAD^1', 'HEAD'], {
    encoding: 'utf8',
  })
  return stdout
    .split(/\r?\n/)
    .map((line) => line.trim())
    .filter(Boolean)
}

function main(): void {
  const eventName = process.env.EVENT_NAME ?? ''
  const changedFiles = eventName === 'pull_request' ? readPullRequestChangedFiles() : []
  const result = classifyScope({ eventName, changedFiles })

  if (result.warning) {
    console.log(`::warning::${result.warning}`)
  }

  const lines = `run-steam=${result.runSteam}\nrun-clannad=${result.runClannad}\n`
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
