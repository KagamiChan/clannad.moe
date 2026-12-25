import assert from 'node:assert/strict'
import { test } from 'vitest'
import { classifyCheckScope, isDocsOnlyFile, isNonWebFile } from '../ci/classify-check-scope.ts'

test('non-web allowlist separates docs-only paths from non-web paths requiring static/invariant checks', () => {
  const docsFiles = ['docs/architecture.md', 'docs/archive/old-note.md']
  for (const file of docsFiles) {
    assert.equal(isDocsOnlyFile(file), true, `Expected docs-only path: ${file}`)
    assert.equal(isNonWebFile(file), true, `Expected non-web path: ${file}`)
  }

  const nonWebCheckFiles = [
    'formal/Clannad.lean',
    'formal/Clannad/Verify/Worklist.lean',
    'formal/lakefile.toml',
    'formal/.gitignore',
    'tools/steam_audit.py',
    'tools/nested/helper.py',
    'scripts/verify/guide-mutations-engine.ts',
    'scripts/verify/guide-mutations.spec.ts',
    'scripts/verify/guide-mutations.json',
    'vitest.mutations.config.ts',
    '.github/workflows/verify-lean.yml',
  ]
  for (const file of nonWebCheckFiles) {
    assert.equal(isDocsOnlyFile(file), false, `Expected non-docs path: ${file}`)
    assert.equal(isNonWebFile(file), true, `Expected non-web path: ${file}`)
  }

  const webFiles = [
    'packages/web/src/SiteShell.tsx',
    'packages/core/src/path-planner.ts',
    'data/manifest.json',
    'data/sections/public/apr-14.json',
    'e2e/http.spec.ts',
    'playwright.config.ts',
    'scripts/web/validate.ts',
    'scripts/planner/guide-loader.ts',
    'scripts/ci/classify-check-scope.ts',
    'scripts/ci/classify-lean-scope.ts',
    'scripts/test/check-scope-classifier.test.ts',
    '.github/workflows/check.yml',
    'package.json',
    'pnpm-lock.yaml',
    'pnpm-workspace.yaml',
    'formal-extra/file.ts',
    'docs.md',
    'tools-extra/script.py',
    '../formal/Clannad.lean',
    '../docs/architecture.md',
    '',
  ]
  for (const file of webFiles) {
    assert.equal(isDocsOnlyFile(file), false, `Expected non-docs path: ${file}`)
    assert.equal(isNonWebFile(file), false, `Expected web-affecting path: ${file}`)
  }
})

test('PR classification skips everything for docs-only, runs non-web-checks for Lean/tools/verify diffs, and runs web for mixed/web diffs', () => {
  assert.deepEqual(
    classifyCheckScope({
      eventName: 'pull_request',
      changedFiles: ['docs/architecture.md', 'docs/archive/old-note.md'],
    }),
    { runWeb: false, runNonWebChecks: false },
  )

  for (const file of [
    'formal/Clannad/Report.lean',
    'tools/steam_audit.py',
    'scripts/verify/guide-mutations-engine.ts',
    'scripts/verify/guide-mutations.spec.ts',
    'scripts/verify/guide-mutations.json',
    'vitest.mutations.config.ts',
    '.github/workflows/verify-lean.yml',
  ]) {
    assert.deepEqual(
      classifyCheckScope({
        eventName: 'pull_request',
        changedFiles: [file, 'docs/architecture.md'],
      }),
      { runWeb: false, runNonWebChecks: true },
      `Expected non-web-checks only for ${file}`,
    )
  }

  assert.deepEqual(
    classifyCheckScope({
      eventName: 'pull_request',
      changedFiles: ['formal/Clannad/Report.lean', 'data/sections/public/apr-14.json'],
    }),
    { runWeb: true, runNonWebChecks: false },
  )

  assert.deepEqual(
    classifyCheckScope({
      eventName: 'pull_request',
      changedFiles: ['.github/workflows/check.yml'],
    }),
    { runWeb: true, runNonWebChecks: false },
  )
})

test('push to master and fail-open fallbacks always run full web checks', () => {
  assert.deepEqual(classifyCheckScope({ eventName: 'push', changedFiles: ['docs/architecture.md'] }), {
    runWeb: true,
    runNonWebChecks: false,
  })
  assert.deepEqual(classifyCheckScope({ eventName: 'push', changedFiles: ['formal/Clannad/Report.lean'] }), {
    runWeb: true,
    runNonWebChecks: false,
  })
  assert.deepEqual(classifyCheckScope({ eventName: 'workflow_dispatch', changedFiles: ['docs/architecture.md'] }), {
    runWeb: true,
    runNonWebChecks: false,
  })

  const missingParents = classifyCheckScope({ eventName: 'pull_request', changedFiles: null })
  assert.equal(missingParents.runWeb, true)
  assert.equal(missingParents.runNonWebChecks, false)
  assert.match(missingParents.warning ?? '', /merge parents unavailable/i)

  const emptyDiff = classifyCheckScope({ eventName: 'pull_request', changedFiles: [] })
  assert.equal(emptyDiff.runWeb, true)
  assert.equal(emptyDiff.runNonWebChecks, false)
  assert.match(emptyDiff.warning ?? '', /No changed files detected/i)
})
