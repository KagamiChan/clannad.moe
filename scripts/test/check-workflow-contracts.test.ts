import assert from 'node:assert/strict'
import { test } from 'vitest'
import { assertCompleteShardMatrix, collectUses, jobNeeds, loadWorkflow } from './helpers/workflow-yaml.ts'

function extractInvokedE2eProjects(script: string): Set<string> {
  const projects = new Set<string>()
  for (const match of script.matchAll(/--project(?:=|\s+)(?:"([^"]+)"|'([^']+)'|(\S+))/g)) {
    const value = match[1] ?? match[2] ?? match[3]
    const varMatch = value.match(/^\$(?:\{(\w+)\}|(\w+))$/)
    if (!varMatch) {
      projects.add(value)
      continue
    }
    const varName = varMatch[1] ?? varMatch[2]
    const listMatch = script.match(new RegExp(`\\bfor\\s+${varName}\\s+in\\s+([^;\\n]+)`))
    if (listMatch) {
      for (const token of listMatch[1].trim().split(/\s+/)) {
        const cleaned = token.replace(/^['"]|['"]$/g, '')
        if (cleaned) projects.add(cleaned)
      }
    }
  }
  return projects
}

test('check.yml wires scope gate, non-web-checks, build-once dist artifact, browser cache, and balanced E2E shards', () => {
  const workflow = loadWorkflow('.github/workflows/check.yml')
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
    'scripts/test/lean-workflow-contracts.test.ts',
    'scripts/test/lean-import-boundaries.test.ts',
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
  assertCompleteShardMatrix(e2e.strategy?.matrix?.shard, 'e2e job')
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
  const e2eRunSteps = e2eSteps.filter((step) => step.run?.includes('pnpm test:e2e'))
  assert.ok(e2eRunSteps.length > 0, 'e2e job must run sharded Playwright E2E tests')
  const e2eRun = e2eRunSteps.map((step) => step.run ?? '').join('\n')
  assert.match(e2eRun, /--shard=["']?\$\{\{\s*matrix\.shard\s*\}\}["']?/, 'e2e run step must shard by matrix.shard')
  assert.deepEqual(
    extractInvokedE2eProjects(e2eRun),
    new Set(['http', 'browser', 'chart', 'save']),
    'e2e run step must pass all four E2E projects (http, browser, chart, save) to --project',
  )
  assert.ok(
    e2eRun.includes('PLAYWRIGHT_BLOB_OUTPUT_DIR'),
    'e2e run step must set PLAYWRIGHT_BLOB_OUTPUT_DIR for per-project blob collection',
  )
  assert.match(e2eRun, /--reporter(?:=|\s+)[^\s]*blob/, 'e2e run step must emit Playwright blob reports')
  const allWorkflowRuns = Object.values(jobs)
    .flatMap((job) => job.steps ?? [])
    .map((step) => step.run ?? '')
    .join('\n')
  assert.ok(
    allWorkflowRuns.includes('playwright merge-reports') && allWorkflowRuns.includes('blob-report'),
    'check.yml must merge blob-report artifacts via playwright merge-reports',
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
