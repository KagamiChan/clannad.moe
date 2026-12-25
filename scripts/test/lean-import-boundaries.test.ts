import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import fs from 'node:fs'
import { matchesGlob } from 'node:path'
import { test } from 'vitest'
import { SHARED_CLANNAD_MODULES, STEAM_TOOL_SCRIPTS, classifyVerificationFile } from '../ci/classify-lean-scope.ts'

function normalizePath(file: string): string {
  return file.replaceAll('\\', '/')
}

function leanModuleName(file: string): string {
  return normalizePath(file)
    .replace(/^formal\//, '')
    .replace(/\.lean$/, '')
    .replaceAll('/', '.')
}

function parseLeanImports(source: string, knownModules: ReadonlySet<string>): string[] {
  const found: string[] = []
  for (const line of source.split(/\r?\n/)) {
    const match = line.match(/^\s*(?:public\s+|meta\s+)*import\s+([A-Za-z0-9_.]+)/)
    if (match && knownModules.has(match[1])) {
      found.push(match[1])
    }
  }
  return found
}

function buildLeanImportGraph(): {
  moduleToFile: Map<string, string>
  importsByModule: Map<string, string[]>
} {
  const leanFiles = fs.globSync('formal/**/*.lean').map(normalizePath).sort()
  const moduleToFile = new Map(leanFiles.map((file) => [leanModuleName(file), file]))
  const knownModules = new Set(moduleToFile.keys())
  const importsByModule = new Map<string, string[]>()
  for (const [mod, file] of moduleToFile) {
    importsByModule.set(mod, parseLeanImports(fs.readFileSync(file, 'utf8'), knownModules))
  }
  return { moduleToFile, importsByModule }
}

function reachableModules(
  roots: readonly string[],
  importsByModule: ReadonlyMap<string, readonly string[]>,
): Set<string> {
  const seen = new Set<string>()
  const stack = [...roots]
  while (stack.length > 0) {
    const current = stack.pop()!
    if (seen.has(current)) continue
    seen.add(current)
    for (const next of importsByModule.get(current) ?? []) {
      if (!seen.has(next)) stack.push(next)
    }
  }
  return seen
}

function assertLeanDomainBoundaries(
  moduleToFile: ReadonlyMap<string, string>,
  importsByModule: ReadonlyMap<string, readonly string[]>,
): void {
  const steamReachable = reachableModules(['SteamVerify'], importsByModule)
  const clannadReachable = reachableModules(['VerifyMain', 'VerifyTestsMain'], importsByModule)

  const sharedFiles = [...steamReachable]
    .filter((mod) => clannadReachable.has(mod))
    .map((mod) => moduleToFile.get(mod)!)
    .sort()
  assert.deepEqual(
    sharedFiles,
    [...SHARED_CLANNAD_MODULES].sort(),
    'Shared Lean modules between SteamVerify and VerifyMain drifted from SHARED_CLANNAD_MODULES',
  )

  for (const mod of steamReachable) {
    const file = moduleToFile.get(mod)!
    const expected = SHARED_CLANNAD_MODULES.has(file) ? 'both' : 'steam'
    assert.equal(
      classifyVerificationFile(file),
      expected,
      `SteamVerify-reachable module ${file} must classify as ${expected}`,
    )
  }

  for (const mod of clannadReachable) {
    const file = moduleToFile.get(mod)!
    const expected = SHARED_CLANNAD_MODULES.has(file) ? 'both' : 'clannad'
    assert.equal(
      classifyVerificationFile(file),
      expected,
      `VerifyMain-reachable module ${file} must classify as ${expected}`,
    )
  }

  for (const [mod, file] of moduleToFile) {
    const domain = classifyVerificationFile(file)
    const deps = reachableModules([mod], importsByModule)
    if (domain === 'steam') {
      for (const dep of deps) {
        const depFile = moduleToFile.get(dep)!
        assert.notEqual(
          classifyVerificationFile(depFile),
          'clannad',
          `Steam-only module ${file} transitively imports CLANNAD-only module ${depFile}`,
        )
      }
    } else if (domain === 'clannad') {
      for (const dep of deps) {
        const depFile = moduleToFile.get(dep)!
        assert.notEqual(
          classifyVerificationFile(depFile),
          'steam',
          `CLANNAD-only module ${file} transitively imports Steam-only module ${depFile}`,
        )
      }
    }
  }
}

function parsePythonLocalImports(source: string, knownModules: ReadonlySet<string>): string[] {
  const found = new Set<string>()
  for (const rawLine of source.split(/\r?\n/)) {
    const line = rawLine.replace(/#.*$/, '')
    const fromMatch = line.match(/^\s*from\s+([A-Za-z_][A-Za-z0-9_]*)(?:\.[A-Za-z0-9_]+)*\s+import\b/)
    if (fromMatch && knownModules.has(fromMatch[1])) {
      found.add(fromMatch[1])
      continue
    }
    const importMatch = line.match(/^\s*import\s+(.+)$/)
    if (importMatch) {
      for (const part of importMatch[1].split(',')) {
        const modMatch = part.trim().match(/^([A-Za-z_][A-Za-z0-9_]*)/)
        if (modMatch && knownModules.has(modMatch[1])) {
          found.add(modMatch[1])
        }
      }
    }
  }
  return [...found].sort()
}

function assertSteamPythonClosure(
  moduleToFile: ReadonlyMap<string, string>,
  importsByModule: ReadonlyMap<string, readonly string[]>,
  rootModules: readonly string[],
): void {
  const closureFiles = [...reachableModules(rootModules, importsByModule)].map((mod) => moduleToFile.get(mod)!).sort()
  for (const file of closureFiles) {
    assert.equal(
      classifyVerificationFile(file),
      'steam',
      `Steam Python dependency ${file} must classify as steam (run-steam=true)`,
    )
  }
  assert.deepEqual(
    closureFiles,
    [...STEAM_TOOL_SCRIPTS].sort(),
    'STEAM_TOOL_SCRIPTS drifted from tools/steam_witnesses.py and its unit test imports',
  )
}

test('formal/**/*.lean import graph respects Steam/CLANNAD domain boundaries and shared module list', () => {
  const { moduleToFile, importsByModule } = buildLeanImportGraph()
  assertLeanDomainBoundaries(moduleToFile, importsByModule)
})

test('tools/steam_witnesses.py and its unit test imports stay covered by STEAM_TOOL_SCRIPTS', () => {
  const expectedPatterns = ['test_steam*.py', 'test_pak_search.py', 'test_air_graph.py', 'test_kanon_graph.py']
  const actualPatterns = JSON.parse(
    execFileSync('python3', ['-B', 'tools/steam_witnesses.py', '--list-test-patterns'], { encoding: 'utf8' }),
  ) as string[]
  assert.deepEqual(actualPatterns, expectedPatterns)

  const pyFiles = fs.globSync('tools/*.py').map(normalizePath).sort()
  const moduleToFile = new Map(pyFiles.map((file) => [file.replace(/^tools\//, '').replace(/\.py$/, ''), file]))
  const knownModules = new Set(moduleToFile.keys())
  const importsByModule = new Map<string, string[]>()
  for (const [mod, file] of moduleToFile) {
    importsByModule.set(mod, parsePythonLocalImports(fs.readFileSync(file, 'utf8'), knownModules))
  }

  const rootModules = [
    'steam_witnesses',
    ...pyFiles
      .filter((file) => expectedPatterns.some((pattern) => matchesGlob(file.replace(/^tools\//, ''), pattern)))
      .map((file) => file.replace(/^tools\//, '').replace(/\.py$/, '')),
  ]

  assertSteamPythonClosure(moduleToFile, importsByModule, rootModules)
})
