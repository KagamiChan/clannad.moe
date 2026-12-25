import assert from 'node:assert/strict'
import { test } from 'vitest'
import {
  CLANNAD_FORMAL_ROOT_FILES,
  CLANNAD_PACKAGE_FILES,
  CLANNAD_ROOT_DATA_FILES,
  CLANNAD_TOOL_SCRIPTS,
  SHARED_CLANNAD_MODULES,
  STEAM_CHECK_MODULES,
  STEAM_TOOL_SCRIPTS,
  classifyScope,
  classifyVerificationFile,
  isVerificationInput,
} from '../ci/classify-lean-scope.ts'

test('unrelated copy and UI paths are filtered out by isVerificationInput', () => {
  for (const file of [
    'data/locales/en/catalog.json',
    'data/manual.json',
    'docs/content-conventions.md',
    'e2e/chart.spec.ts',
    'scripts/web/generate-guide.ts',
  ]) {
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
    'formal/Checks/AxiomAudit.lean',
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
