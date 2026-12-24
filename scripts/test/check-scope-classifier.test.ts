import assert from 'node:assert/strict'
import fs from 'node:fs'
import { test } from 'vitest'
import { classifyCheckScope, isNonWebFile } from '../ci/classify-check-scope.ts'

test('non-web allowlist matches formal, tools, docs, scripts/verify, and verify-lean.yml only', () => {
  const nonWebFiles = [
    'formal/Clannad.lean',
    'formal/Clannad/Verify/Worklist.lean',
    'formal/lakefile.toml',
    'formal/.gitignore',
    'tools/steam_audit.py',
    'tools/nested/helper.py',
    'docs/architecture.md',
    'docs/archive/old-note.md',
    'scripts/verify/run-guide-mutations.ts',
    'scripts/verify/guide-mutations.json',
    '.github/workflows/verify-lean.yml',
  ]
  for (const file of nonWebFiles) {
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
    '',
  ]
  for (const file of webFiles) {
    assert.equal(isNonWebFile(file), false, `Expected web-affecting path: ${file}`)
  }
})

test('non-web-only PRs and pushes skip web checks while mixed or web diffs run them', () => {
  for (const eventName of ['pull_request', 'push']) {
    assert.deepEqual(
      classifyCheckScope({
        eventName,
        changedFiles: [
          'formal/Clannad/Report.lean',
          'docs/architecture.md',
          'tools/steam_audit.py',
          'scripts/verify/run-guide-mutations.ts',
          '.github/workflows/verify-lean.yml',
        ],
      }),
      { runWeb: false },
    )

    assert.deepEqual(
      classifyCheckScope({
        eventName,
        changedFiles: ['formal/Clannad/Report.lean', 'data/sections/public/apr-14.json'],
      }),
      { runWeb: true },
    )

    assert.deepEqual(
      classifyCheckScope({
        eventName,
        changedFiles: ['.github/workflows/check.yml'],
      }),
      { runWeb: true },
    )
  }
})

test('fail-open fallbacks run full web checks when parents are missing, diff is empty, or event is unknown', () => {
  for (const eventName of ['pull_request', 'push']) {
    const missingParents = classifyCheckScope({ eventName, changedFiles: null })
    assert.equal(missingParents.runWeb, true)
    assert.match(missingParents.warning ?? '', /parents unavailable/i)

    const emptyDiff = classifyCheckScope({ eventName, changedFiles: [] })
    assert.equal(emptyDiff.runWeb, true)
    assert.match(emptyDiff.warning ?? '', /No changed files detected/i)
  }

  assert.deepEqual(classifyCheckScope({ eventName: 'workflow_dispatch', changedFiles: ['docs/architecture.md'] }), {
    runWeb: true,
  })
})

test('check.yml wires scope gate, build-once dist artifact, browser cache, and balanced E2E shards', () => {
  const workflow = fs.readFileSync('.github/workflows/check.yml', 'utf8')

  assert.match(workflow, /run:\s*node scripts\/ci\/classify-check-scope\.ts/)
  assert.match(workflow, /fetch-depth:\s*2/)
  assert.match(workflow, /run:\s*pnpm --filter web exec vite build/)
  assert.doesNotMatch(workflow, /run:\s*pnpm build\b/)

  const generateMatches = workflow.match(/node scripts\/web\/generate-guide\.ts/g) ?? []
  assert.equal(generateMatches.length, 1, 'check.yml should run generate-guide.ts exactly once')

  const checkBundleIndex = workflow.indexOf('node scripts/web/check-bundle.ts')
  const httpE2eIndex = workflow.indexOf('pnpm test:e2e --project=http')
  assert.ok(checkBundleIndex > 0 && httpE2eIndex > checkBundleIndex, 'http E2E must run after check-bundle.ts')

  assert.match(workflow, /name:\s*web-dist/)
  assert.match(workflow, /packages\/web\/dist/)
  assert.match(workflow, /packages\/web\/\.wrangler\/deploy/)
  assert.match(workflow, /include-hidden-files:\s*true/)
  assert.match(workflow, /name:\s*web-dist\n\s+path:\s*packages\/web\b/)
  assert.match(workflow, /retention-days:\s*1/)
  assert.match(workflow, /needs:\s*\[scope,\s*lint-build\]/)
  assert.match(workflow, /shard:\s*\['1\/3',\s*'2\/3',\s*'3\/3'\]/)
  assert.match(
    workflow,
    /run:\s*pnpm test:e2e --project=browser --project=chart --project=save --shard=\$\{\{\s*matrix\.shard\s*\}\}/,
  )
  assert.match(workflow, /path:\s*~\/\.cache\/ms-playwright/)
  assert.match(workflow, /run:\s*pnpm exec playwright install-deps chromium/)
  assert.match(workflow, /run:\s*pnpm exec playwright install --with-deps chromium/)
  assert.match(workflow, /needs:\s*\[scope,\s*lint-build,\s*unit-test,\s*e2e\]/)

  const usesLines = [...workflow.matchAll(/uses:\s*([^\s#]+)/g)].map((m) => m[1])
  assert.ok(usesLines.length > 0)
  for (const ref of usesLines) {
    assert.match(ref, /@[0-9a-f]{40}$/, `Action must be pinned to a full 40-char commit SHA: ${ref}`)
  }
})
