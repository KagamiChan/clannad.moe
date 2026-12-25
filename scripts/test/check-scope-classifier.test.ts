import { load as parseYaml } from 'js-yaml'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { test } from 'vitest'
import { classifyCheckScope, isDocsOnlyFile, isNonWebFile } from '../ci/classify-check-scope.ts'

interface WorkflowStep {
  id?: string
  name?: string
  if?: string
  uses?: string
  run?: string
  with?: Record<string, unknown>
}

interface WorkflowJob {
  needs?: string | string[]
  if?: string
  uses?: string
  outputs?: Record<string, string>
  strategy?: { matrix?: Record<string, unknown[]> }
  steps?: WorkflowStep[]
}

interface WorkflowDoc {
  jobs?: Record<string, WorkflowJob>
}

function jobNeeds(job: WorkflowJob | undefined): Set<string> {
  if (!job?.needs) return new Set()
  return new Set(Array.isArray(job.needs) ? job.needs : [job.needs])
}

function collectUses(doc: WorkflowDoc): string[] {
  const refs: string[] = []
  for (const job of Object.values(doc.jobs ?? {})) {
    if (job.uses) refs.push(job.uses)
    for (const step of job.steps ?? []) {
      if (step.uses) refs.push(step.uses)
    }
  }
  return refs
}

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
  const workflow = parseYaml(fs.readFileSync('.github/workflows/check.yml', 'utf8')) as WorkflowDoc
  const jobs = workflow.jobs ?? {}

  // Scope job
  const scopeJob = jobs.scope
  assert.ok(scopeJob, 'Missing scope job')
  const scopeSteps = scopeJob.steps ?? []
  const checkoutStep = scopeSteps.find((step) => step.uses?.startsWith('actions/checkout@'))
  assert.ok(checkoutStep, 'scope job must check out repository')
  assert.match(
    String(checkoutStep.with?.['fetch-depth'] ?? ''),
    /github\.event_name == 'pull_request'\s*&&\s*2\s*\|\|\s*1/,
    'scope checkout must fetch 2 commits on pull_request for merge diff',
  )
  const classifyStep = scopeSteps.find((step) => step.run?.includes('scripts/ci/classify-check-scope.ts'))
  assert.ok(classifyStep, 'scope job must run scripts/ci/classify-check-scope.ts')
  assert.equal(classifyStep.id, 'scope', 'classify-check-scope step must have id "scope"')
  assert.ok(
    String(scopeJob.outputs?.['run-web'] ?? '').includes('steps.scope.outputs.run-web'),
    'scope job run-web output must map to steps.scope.outputs.run-web',
  )
  assert.ok(
    String(scopeJob.outputs?.['run-non-web-checks'] ?? '').includes('steps.scope.outputs.run-non-web-checks'),
    'scope job run-non-web-checks output must map to steps.scope.outputs.run-non-web-checks',
  )

  // non-web-checks job
  const nonWebChecks = jobs['non-web-checks']
  assert.ok(nonWebChecks, 'Missing non-web-checks job')
  assert.deepEqual(jobNeeds(nonWebChecks), new Set(['scope']))
  assert.ok(
    nonWebChecks.if?.includes("needs.scope.outputs.run-non-web-checks == 'true'"),
    'non-web-checks must be gated on run-non-web-checks',
  )
  const nonWebSteps = nonWebChecks.steps ?? []
  assert.ok(
    nonWebSteps.some((step) => step.run?.includes('tsc -p tsconfig.scripts.json --noEmit')),
    'non-web-checks must typecheck scripts',
  )
  const nonWebVitestRun = nonWebSteps
    .map((step) => step.run ?? '')
    .filter((run) => run.includes('vitest run'))
    .join('\n')
  assert.ok(nonWebVitestRun.length > 0, 'non-web-checks must run script invariant tests')
  const expectedNonWebTests = [
    'scripts/test/boundaries.test.ts',
    'scripts/test/lean-boundaries.test.ts',
    'scripts/test/lean-scope-classifier.test.ts',
    'scripts/test/guide-mutations-corpus.test.ts',
    'scripts/test/guide-mutations-engine.test.ts',
  ]
  for (const testPath of expectedNonWebTests) {
    assert.ok(nonWebVitestRun.includes(testPath), `non-web-checks vitest run must include ${testPath}`)
  }

  // lint-build job: build once, check bundle before uploading web-dist
  const lintBuild = jobs['lint-build']
  assert.ok(lintBuild, 'Missing lint-build job')
  assert.deepEqual(jobNeeds(lintBuild), new Set(['scope']))
  assert.ok(lintBuild.if?.includes("needs.scope.outputs.run-web == 'true'"))
  const lintBuildSteps = lintBuild.steps ?? []
  assert.ok(
    lintBuildSteps.some((step) => step.run?.includes('vite build')),
    'lint-build must run vite build',
  )
  assert.ok(
    !Object.values(jobs).some((job) => (job.steps ?? []).some((step) => /\bpnpm build\b/.test(step.run ?? ''))),
    'check.yml should invoke vite build directly rather than pnpm build to avoid duplicate generate-guide runs',
  )

  const generateRuns = Object.values(jobs)
    .flatMap((job) => job.steps ?? [])
    .filter((step) => step.run?.includes('scripts/web/generate-guide.ts'))
  assert.equal(generateRuns.length, 1, 'check.yml should run generate-guide.ts exactly once')

  const checkBundleIndex = lintBuildSteps.findIndex((step) => step.run?.includes('scripts/web/check-bundle.ts'))
  const uploadDistIndex = lintBuildSteps.findIndex((step) => step.name === 'Upload web dist')
  assert.ok(checkBundleIndex >= 0 && uploadDistIndex > checkBundleIndex, 'web-dist must upload after check-bundle.ts')

  const uploadDistStep = lintBuildSteps[uploadDistIndex]
  assert.equal(uploadDistStep.with?.name, 'web-dist')
  const uploadPath = String(uploadDistStep.with?.path ?? '')
  assert.ok(uploadPath.includes('packages/web/dist'), 'web-dist must include packages/web/dist')
  assert.ok(uploadPath.includes('packages/web/.wrangler/deploy'), 'web-dist must include packages/web/.wrangler/deploy')
  assert.equal(uploadDistStep.with?.['include-hidden-files'], true)
  assert.equal(uploadDistStep.with?.['retention-days'], 1)

  // e2e job: depends on scope + lint-build, reuses web-dist, caches Playwright browser, runs sharded
  const e2e = jobs.e2e
  assert.ok(e2e, 'Missing e2e job')
  assert.deepEqual(jobNeeds(e2e), new Set(['scope', 'lint-build']))
  const shards = e2e.strategy?.matrix?.shard
  assert.deepEqual(shards, ['1/3', '2/3', '3/3'], 'e2e job must define complete 3-way shard matrix 1/3..3/3')
  const e2eSteps = e2e.steps ?? []
  const downloadDist = e2eSteps.find(
    (step) => step.uses?.startsWith('actions/download-artifact@') && step.with?.name === 'web-dist',
  )
  assert.ok(downloadDist, 'e2e job must download web-dist artifact')
  assert.equal(downloadDist.with?.path, 'packages/web')
  const browserCache = e2eSteps.find(
    (step) => step.uses?.startsWith('actions/cache@') && String(step.with?.path ?? '').includes('.cache/ms-playwright'),
  )
  assert.ok(browserCache, 'e2e job must cache ~/.cache/ms-playwright')
  assert.ok(
    e2eSteps.some((step) => step.run?.includes('playwright install')),
    'e2e job must install Playwright Chromium when needed',
  )
  const e2eRunStep = e2eSteps.find((step) => step.run?.includes('pnpm test:e2e'))
  assert.ok(e2eRunStep?.run, 'e2e job must run sharded Playwright E2E tests')
  const e2eRun = e2eRunStep.run
  const loopMatch = e2eRun.match(/\bfor\s+(\w+)\s+in\s+([^;\n]+?)\s*(?:;|\n)\s*do\b/)
  assert.ok(loopMatch, 'e2e run step must iterate over E2E projects in a shell loop')
  const [, loopVar, loopList] = loopMatch
  assert.deepEqual(
    new Set(loopList.trim().split(/\s+/)),
    new Set(['http', 'browser', 'chart', 'save']),
    'e2e run step loop must cover all four E2E projects (http, browser, chart, save)',
  )
  assert.match(
    e2eRun,
    new RegExp(`--project(?:=|\\s+)["']?\\$(?:\\{${loopVar}\\}|${loopVar}\\b)["']?`),
    `e2e run step must pass --project using loop variable $${loopVar}`,
  )
  assert.match(e2eRun, /--shard=["']?\$\{\{\s*matrix\.shard\s*\}\}["']?/, 'e2e run step must shard by matrix.shard')
  assert.ok(
    e2eRun.includes('PLAYWRIGHT_BLOB_OUTPUT_DIR'),
    'e2e run step must set PLAYWRIGHT_BLOB_OUTPUT_DIR for per-project blob collection',
  )
  assert.match(e2eRun, /--reporter=[^\s]*blob/, 'e2e run step must emit Playwright blob reports')
  assert.ok(
    e2eRun.includes('playwright merge-reports') && e2eRun.includes('blob-report'),
    'e2e run step must merge blob reports on failure',
  )

  // Aggregate check job
  const checkJob = jobs.check
  assert.ok(checkJob, 'Missing aggregate check job')
  assert.deepEqual(jobNeeds(checkJob), new Set(['scope', 'lint-build', 'unit-test', 'e2e', 'non-web-checks']))

  // Every action reference must be pinned to a full 40-char commit SHA
  const usesRefs = collectUses(workflow)
  assert.ok(usesRefs.length > 0)
  for (const ref of usesRefs) {
    assert.match(ref, /@[0-9a-f]{40}$/, `Action must be pinned to a full 40-char commit SHA: ${ref}`)
  }
})
