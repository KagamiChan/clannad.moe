import assert from 'node:assert/strict'
import fs from 'node:fs'
import { matchesGlob } from 'node:path'
import { test } from 'vitest'
import {
  CLANNAD_FORMAL_ROOT_FILES,
  CLANNAD_PACKAGE_FILES,
  CLANNAD_ROOT_DATA_FILES,
  CLANNAD_TOOL_SCRIPTS,
  SHARED_CLANNAD_MODULES,
  STEAM_CHECK_MODULES,
  STEAM_TOOL_SCRIPTS,
  VERIFICATION_INPUT_PATTERNS,
  classifyScope,
  classifyVerificationFile,
  isVerificationInput,
} from '../ci/classify-lean-scope.ts'

function normalizePath(file: string): string {
  return file.replaceAll('\\', '/')
}

function readWorkflowInputs(): { workflow: string; patterns: string[] } {
  const workflow = fs.readFileSync('.github/workflows/verify-lean.yml', 'utf8')
  const match = workflow.match(/paths: &verification-inputs\n((?: +-[^\n]+\n)+)/)
  assert.ok(match, 'Missing &verification-inputs block in verify-lean.yml')
  const patterns = match[1]
    .trimEnd()
    .split('\n')
    .map((line) => line.trim().slice(2))
  return { workflow, patterns }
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

test('verify-lean.yml trigger patterns and scope step stay in sync with classify-lean-scope.ts', () => {
  const { workflow, patterns } = readWorkflowInputs()
  assert.deepEqual(patterns, [...VERIFICATION_INPUT_PATTERNS])
  assert.match(workflow, /run:\s*node scripts\/ci\/classify-lean-scope\.ts/)
  assert.match(
    workflow,
    /concurrency:\n(?:\s*#[^\n]*\n)*\s*group:[^\n]*github\.event_name == 'push' && github\.run_id[^\n]*\n\s*cancel-in-progress:\s*\$\{\{\s*github\.event_name == 'pull_request'\s*\}\}/,
  )
  assert.doesNotMatch(workflow, /^\s*-\s*data\/\*\.json\s*$/m)
  assert.doesNotMatch(workflow, /^\s*-\s*data\/locales\/\*\*\/\*\.json\s*$/m)
  assert.doesNotMatch(workflow, /^\s*build-tests:\s*$/m)
  assert.doesNotMatch(workflow, /lean-build-tests-/)
  assert.match(workflow, /clannad-tests-corpus-free:\n\s+needs:\s*\[scope,\s*build-proofs\]/)
  assert.match(workflow, /clannad-tests:\n\s+needs:\s*\[scope,\s*build-proofs,\s*clannad-strict-gaps\]/)
  assert.match(workflow, /shard:\s*\['1\/4',\s*'2\/4',\s*'3\/4',\s*'4\/4'\]/)

  for (const modFile of STEAM_CHECK_MODULES) {
    const modName = leanModuleName(modFile)
    assert.ok(workflow.includes(modName), `verify-lean.yml Steam-only build is missing ${modName}`)
  }
})

test('formal/SteamAxioms.lean audits all Steam/Kanon/Air roots from Axioms.lean without importing Clannad', () => {
  const fullAxioms = fs.readFileSync('formal/Axioms.lean', 'utf8')
  const steamAxioms = fs.readFileSync('formal/SteamAxioms.lean', 'utf8')
  const extractRoots = (src: string) => [...src.matchAll(/``([A-Za-z0-9_.]+)/g)].map((m) => m[1])

  const expectedSteamRoots = extractRoots(fullAxioms)
    .filter((root) => root.startsWith('Steam.') || root.startsWith('Kanon.') || root.startsWith('Air.'))
    .sort()
  const actualSteamRoots = extractRoots(steamAxioms)
    .filter((root) => root.startsWith('Steam.') || root.startsWith('Kanon.') || root.startsWith('Air.'))
    .sort()

  assert.ok(expectedSteamRoots.length > 0, 'Expected Steam/Kanon/Air roots in formal/Axioms.lean')
  assert.deepEqual(actualSteamRoots, expectedSteamRoots)
  assert.doesNotMatch(steamAxioms, /^\s*import\s+Clannad\b/m)
})

test('unrelated copy and UI changes do not match verification-inputs', () => {
  const { patterns } = readWorkflowInputs()
  const unrelatedFiles = [
    'data/locales/en/catalog.json',
    'data/locales/zh/core.json',
    'data/locales/ja/manual.json',
    'data/manual.json',
    'data/search-aliases.json',
    'data/skip-causes.json',
    'docs/content-conventions.md',
    'e2e/chart.spec.ts',
    'scripts/test/guide-core-invariants.test.ts',
    'scripts/web/generate-guide.ts',
  ]
  for (const file of unrelatedFiles) {
    assert.equal(
      patterns.some((pattern) => matchesGlob(file, pattern)),
      false,
      `Pure copy/UI file should not trigger verify-lean.yml: ${file}`,
    )
    assert.equal(isVerificationInput(file), false, `Companion file should be filtered out: ${file}`)
  }
})

test('CLANNAD-only PR #540 diff plus companion test edit runs CLANNAD only', () => {
  const result = classifyScope({
    eventName: 'pull_request',
    changedFiles: [
      'formal/Clannad/Verify/Diagnose.lean',
      'formal/Clannad/Verify/Worklist.lean',
      'formal/Checks/Diagnostics.lean',
      'formal/Clannad/Report.lean',
      'formal/VerifyMain.lean',
      'scripts/test/lean-scope-classifier.test.ts',
      'docs/architecture.md',
      'packages/web/src/SiteShell.tsx',
      'e2e/chart.spec.ts',
      'data/manual.json',
      'data/search-aliases.json',
      'data/skip-causes.json',
      'data/locales/en/sections/public/apr-14.json',
    ],
  })
  assert.deepEqual(result, { runSteam: false, runClannad: true })
})

test('Steam-only paths route to run-steam=true and run-clannad=false', () => {
  const steamFiles = [
    'data/steam/Kanon/graph.json',
    'data/steam/AIR/verification.json',
    'formal/Steam/Catalog.lean',
    'formal/Steam/Kanon.json',
    'formal/Kanon/Catalog.lean',
    'formal/Air/Carry.lean',
    'formal/SteamVerify.lean',
    'formal/SteamAxioms.lean',
    'tools/conftest.py',
    'tools/requirements-test.txt',
    'pytest.ini',
    ...STEAM_CHECK_MODULES,
    ...STEAM_TOOL_SCRIPTS,
  ]
  for (const file of steamFiles) {
    assert.equal(isVerificationInput(file), true, `Expected verification input: ${file}`)
    assert.equal(classifyVerificationFile(file), 'steam', `Expected steam domain for ${file}`)
    assert.deepEqual(
      classifyScope({ eventName: 'pull_request', changedFiles: [file, 'docs/steam-script-audit.md'] }),
      { runSteam: true, runClannad: false },
      `Expected steam-only scope for ${file}`,
    )
  }
})

test('CLANNAD-only paths route to run-clannad=true and run-steam=false', () => {
  const clannadFiles = [
    'packages/core/src/path-planner.ts',
    'scripts/planner/export-planner-graph.ts',
    'scripts/verify/guide-mutations-engine.ts',
    'scripts/verify/guide-mutations.spec.ts',
    'scripts/verify/guide-mutations.json',
    'vitest.mutations.config.ts',
    'scripts/web/validate.ts',
    'scripts/web/validate-guide.ts',
    'scripts/web/validate-skip-causes.ts',
    'scripts/web/validate-ui.ts',
    ...CLANNAD_PACKAGE_FILES,
    ...CLANNAD_ROOT_DATA_FILES,
    'data/sections/public/apr-14.json',
    'data/sections/nagisa.json',
    'data/locales/zh/menus.json',
    'data/locales/en/menus.json',
    'data/locales/ja/menus.json',
    'data/locales/zh/sections/public/apr-14.json',
    'data/locales/en/sections/public/apr-14.json',
    'data/locales/ja/sections/nagisa.json',
    'formal/Clannad/Report.lean',
    'formal/Clannad/Verify/Planner.lean',
    'formal/Compiler/Emit.lean',
    'formal/Checks/Planner.lean',
    'formal/Checks/fixtures/april-history.json',
    ...CLANNAD_FORMAL_ROOT_FILES,
    ...CLANNAD_TOOL_SCRIPTS,
  ]
  for (const file of clannadFiles) {
    assert.equal(isVerificationInput(file), true, `Expected verification input: ${file}`)
    assert.equal(classifyVerificationFile(file), 'clannad', `Expected clannad domain for ${file}`)
    assert.deepEqual(
      classifyScope({ eventName: 'pull_request', changedFiles: [file, 'scripts/test/boundaries.test.ts'] }),
      { runSteam: false, runClannad: true },
      `Expected clannad-only scope for ${file}`,
    )
  }
})

test('shared and unrecognized verification paths route to both domains', () => {
  const bothFiles = [
    ...SHARED_CLANNAD_MODULES,
    'formal/Axioms.lean',
    'formal/lakefile.toml',
    'formal/lean-toolchain',
    'formal/lake-manifest.json',
    '.github/workflows/verify-lean.yml',
    'scripts/ci/classify-lean-scope.ts',
    'formal/Unknown.lean',
    'formal/NewDomain/Module.lean',
    'tools/new_unmapped_helper.py',
  ]
  for (const file of bothFiles) {
    assert.equal(isVerificationInput(file), true, `Expected verification input: ${file}`)
    assert.equal(classifyVerificationFile(file), 'both', `Expected both domains for ${file}`)
    assert.deepEqual(classifyScope({ eventName: 'pull_request', changedFiles: [file] }), {
      runSteam: true,
      runClannad: true,
    })
  }

  assert.deepEqual(
    classifyScope({
      eventName: 'pull_request',
      changedFiles: ['formal/Steam/Source.lean', 'formal/Clannad/Report.lean'],
    }),
    { runSteam: true, runClannad: true },
  )
})

test('on.push routes CLANNAD-only, Steam-only, and shared diffs to the appropriate domains', () => {
  const validBefore = '1111111111111111111111111111111111111111'
  const validAfter = '2222222222222222222222222222222222222222'

  assert.deepEqual(
    classifyScope({
      eventName: 'push',
      changedFiles: ['formal/Clannad/Report.lean', 'docs/architecture.md'],
      pushForced: false,
      pushBefore: validBefore,
      pushAfter: validAfter,
    }),
    { runSteam: false, runClannad: true },
  )

  assert.deepEqual(
    classifyScope({
      eventName: 'push',
      changedFiles: ['tools/steam_model.py', 'tools/conftest.py'],
      pushForced: false,
      pushBefore: validBefore,
      pushAfter: validAfter,
    }),
    { runSteam: true, runClannad: false },
  )

  assert.deepEqual(
    classifyScope({
      eventName: 'push',
      changedFiles: ['formal/Clannad/Semantics.lean'],
      pushForced: false,
      pushBefore: validBefore,
      pushAfter: validAfter,
    }),
    { runSteam: true, runClannad: true },
  )

  assert.deepEqual(
    classifyScope({
      eventName: 'push',
      changedFiles: ['formal/Steam/Source.lean', 'formal/Clannad/Report.lean'],
      pushForced: false,
      pushBefore: validBefore,
      pushAfter: validAfter,
    }),
    { runSteam: true, runClannad: true },
  )
})

test('fail-closed fallbacks run both domains on force-push, zero SHA, dispatch, missing parents, or empty matches', () => {
  const forcedPush = classifyScope({
    eventName: 'push',
    changedFiles: ['formal/Clannad/Report.lean'],
    pushForced: true,
    pushBefore: '1111111111111111111111111111111111111111',
    pushAfter: '2222222222222222222222222222222222222222',
  })
  assert.equal(forcedPush.runSteam, true)
  assert.equal(forcedPush.runClannad, true)
  assert.match(forcedPush.warning ?? '', /Force push detected/i)

  const zeroBefore = classifyScope({
    eventName: 'push',
    changedFiles: ['formal/Clannad/Report.lean'],
    pushForced: false,
    pushBefore: '0000000000000000000000000000000000000000',
    pushAfter: '2222222222222222222222222222222222222222',
  })
  assert.equal(zeroBefore.runSteam, true)
  assert.equal(zeroBefore.runClannad, true)
  assert.match(zeroBefore.warning ?? '', /zero/i)

  const missingPushRange = classifyScope({
    eventName: 'push',
    changedFiles: null,
    pushForced: false,
    pushBefore: '1111111111111111111111111111111111111111',
    pushAfter: '2222222222222222222222222222222222222222',
  })
  assert.equal(missingPushRange.runSteam, true)
  assert.equal(missingPushRange.runClannad, true)
  assert.match(missingPushRange.warning ?? '', /diff range unavailable/i)

  const dispatch = classifyScope({ eventName: 'workflow_dispatch', changedFiles: [] })
  assert.equal(dispatch.runSteam, true)
  assert.equal(dispatch.runClannad, true)
  assert.match(dispatch.warning ?? '', /workflow_dispatch/i)

  const missingParents = classifyScope({ eventName: 'pull_request', changedFiles: null })
  assert.equal(missingParents.runSteam, true)
  assert.equal(missingParents.runClannad, true)
  assert.match(missingParents.warning ?? '', /merge parents unavailable/i)

  const emptyMatches = classifyScope({
    eventName: 'pull_request',
    changedFiles: ['docs/glossary.md', 'data/manual.json'],
  })
  assert.equal(emptyMatches.runSteam, true)
  assert.equal(emptyMatches.runClannad, true)
  assert.match(emptyMatches.warning ?? '', /No domain-specific verification path matched/i)
})

test('formal/**/*.lean import graph respects Steam/CLANNAD domain boundaries and shared module list', () => {
  const { moduleToFile, importsByModule } = buildLeanImportGraph()
  assertLeanDomainBoundaries(moduleToFile, importsByModule)

  // Synthetic cross-domain import: SteamVerify -> CLANNAD-only Clannad.Report must fail.
  const steamCross = new Map(importsByModule)
  steamCross.set('SteamVerify', [...(importsByModule.get('SteamVerify') ?? []), 'Clannad.Report'])
  assert.throws(
    () => assertLeanDomainBoundaries(moduleToFile, steamCross),
    /Shared Lean modules between SteamVerify and VerifyMain drifted|must classify as/,
  )

  // Synthetic cross-domain import: CLANNAD-only Clannad.Report -> Steam-only Steam.Source must fail.
  const clannadCross = new Map(importsByModule)
  clannadCross.set('Clannad.Report', [...(importsByModule.get('Clannad.Report') ?? []), 'Steam.Source'])
  assert.throws(
    () => assertLeanDomainBoundaries(moduleToFile, clannadCross),
    /Shared Lean modules between SteamVerify and VerifyMain drifted/,
  )

  // Synthetic cross-domain import from a non-VerifyMain CLANNAD check module to a Steam-only module must fail.
  const checkCross = new Map(importsByModule)
  checkCross.set('Checks.Compiler', [...(importsByModule.get('Checks.Compiler') ?? []), 'Steam.Source'])
  assert.throws(() => assertLeanDomainBoundaries(moduleToFile, checkCross), /transitively imports Steam-only module/)
})

test('tools/steam_witnesses.py and its unit test imports stay covered by STEAM_TOOL_SCRIPTS', () => {
  const expectedPatterns = ['test_steam*.py', 'test_pak_search.py', 'test_air_graph.py', 'test_kanon_graph.py']
  const witnessesSource = fs.readFileSync('tools/steam_witnesses.py', 'utf8')
  const patternMatch = witnessesSource.match(/for pattern in \(([^)]+)\):/)
  assert.ok(patternMatch, 'Could not find unit test patterns in tools/steam_witnesses.py')
  const actualPatterns = [...patternMatch[1].matchAll(/"([^"]+)"/g)].map((m) => m[1])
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

  // Synthetic newly imported Steam helper script must fail if not classified as steam.
  const extendedModules = new Map(moduleToFile)
  extendedModules.set('new_steam_helper', 'tools/new_steam_helper.py')
  const extendedImports = new Map(importsByModule)
  extendedImports.set('steam_witnesses', [...(importsByModule.get('steam_witnesses') ?? []), 'new_steam_helper'])
  assert.throws(
    () => assertSteamPythonClosure(extendedModules, extendedImports, rootModules),
    /Steam Python dependency tools\/new_steam_helper\.py must classify as steam/,
  )
})
