import assert from 'node:assert/strict'
import fs from 'node:fs'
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

test('check.yml wires scope gate, non-web-checks, build-once dist artifact, browser cache, and balanced E2E shards', () => {
  const workflow = fs.readFileSync('.github/workflows/check.yml', 'utf8')

  assert.match(workflow, /run:\s*node scripts\/ci\/classify-check-scope\.ts/)
  assert.match(workflow, /fetch-depth:\s*\$\{\{\s*github\.event_name == 'pull_request' && 2 \|\| 1\s*\}\}/)
  assert.match(workflow, /run-non-web-checks:\s*\$\{\{\s*steps\.scope\.outputs\.run-non-web-checks\s*\}\}/)
  assert.match(workflow, /if:\s*\$\{\{\s*needs\.scope\.outputs\.run-non-web-checks == 'true'\s*\}\}/)
  assert.match(workflow, /run:\s*pnpm exec tsc -p tsconfig\.scripts\.json --noEmit/)
  assert.match(
    workflow,
    /run:\s*pnpm exec vitest run scripts\/test\/boundaries\.test\.ts scripts\/test\/lean-boundaries\.test\.ts scripts\/test\/lean-scope-classifier\.test\.ts scripts\/test\/guide-mutations-corpus\.test\.ts scripts\/test\/guide-mutations-engine\.test\.ts/,
  )
  assert.match(workflow, /run:\s*pnpm --filter web exec vite build/)
  assert.doesNotMatch(workflow, /run:\s*pnpm build\b/)

  const generateMatches = workflow.match(/node scripts\/web\/generate-guide\.ts/g) ?? []
  assert.equal(generateMatches.length, 1, 'check.yml should run generate-guide.ts exactly once')

  const checkBundleIndex = workflow.indexOf('node scripts/web/check-bundle.ts')
  const uploadDistIndex = workflow.indexOf('name: Upload web dist')
  assert.ok(checkBundleIndex > 0 && uploadDistIndex > checkBundleIndex, 'web-dist must upload after check-bundle.ts')
  assert.doesNotMatch(workflow, /--project=http\b/)
  assert.doesNotMatch(workflow, /name:\s*playwright-results-http\b/)

  assert.match(workflow, /name:\s*web-dist/)
  assert.match(workflow, /packages\/web\/dist/)
  assert.match(workflow, /packages\/web\/\.wrangler\/deploy/)
  assert.match(workflow, /include-hidden-files:\s*true/)
  assert.match(workflow, /name:\s*web-dist\n\s+path:\s*packages\/web\b/)
  assert.match(workflow, /retention-days:\s*1/)
  assert.match(workflow, /needs:\s*\[scope,\s*lint-build\]/)
  assert.match(workflow, /shard:\s*\['1\/3',\s*'2\/3',\s*'3\/3'\]/)
  assert.match(workflow, /for project in http browser chart save; do/)
  assert.match(workflow, /PLAYWRIGHT_BLOB_OUTPUT_DIR="blob-report-parts\/\$\{project\}"/)
  assert.match(workflow, /--project="\$\{project\}"/)
  assert.match(workflow, /--shard=\$\{\{\s*matrix\.shard\s*\}\}/)
  assert.match(workflow, /--reporter=dot,blob/)
  assert.match(workflow, /--output="test-results\/\$\{project\}"/)
  assert.match(workflow, /playwright merge-reports --reporter=html blob-report/)
  assert.match(workflow, /path:\s*~\/\.cache\/ms-playwright/)
  assert.match(workflow, /ldd "\$CHROME_BIN"/)
  assert.match(workflow, /grep -q "not found"/)
  assert.match(workflow, /pnpm exec playwright install-deps chromium/)
  assert.match(workflow, /run:\s*pnpm exec playwright install --with-deps chromium/)
  assert.match(workflow, /needs:\s*\[scope,\s*lint-build,\s*unit-test,\s*e2e,\s*non-web-checks\]/)

  const usesLines = [...workflow.matchAll(/uses:\s*([^\s#]+)/g)].map((m) => m[1])
  assert.ok(usesLines.length > 0)
  for (const ref of usesLines) {
    assert.match(ref, /@[0-9a-f]{40}$/, `Action must be pinned to a full 40-char commit SHA: ${ref}`)
  }
})
