import assert from 'node:assert/strict'
import fs from 'node:fs'
import { test } from 'vitest'
import { STEAM_CHECK_MODULES, VERIFICATION_INPUT_PATTERNS } from '../ci/classify-lean-scope.ts'
import { collectUses, jobNeeds, readVerifyLeanInputs } from './helpers/workflow-yaml.ts'

function leanModuleName(file: string): string {
  return file
    .replaceAll('\\', '/')
    .replace(/^formal\//, '')
    .replace(/\.lean$/, '')
    .replaceAll('/', '.')
}

test('verify-lean.yml trigger patterns and scope step stay in sync with classify-lean-scope.ts', () => {
  const { workflow, patterns } = readVerifyLeanInputs()
  assert.deepEqual(patterns, [...VERIFICATION_INPUT_PATTERNS])

  assert.ok(
    String(workflow.concurrency?.group ?? '').includes("github.event_name == 'push' && github.run_id"),
    'concurrency.group must key push runs by run_id',
  )
  assert.ok(
    String(workflow.concurrency?.['cancel-in-progress'] ?? '').includes("github.event_name == 'pull_request'"),
    'concurrency.cancel-in-progress must only cancel pull_request runs',
  )

  const jobs = workflow.jobs ?? {}
  assert.ok(
    (jobs.scope?.steps ?? []).some((step) => step.run?.includes('scripts/ci/classify-lean-scope.ts')),
    'scope job must run scripts/ci/classify-lean-scope.ts',
  )

  assert.deepEqual(jobNeeds(jobs['clannad-tests-corpus-free']), new Set(['scope', 'build-proofs']))
  assert.deepEqual(jobNeeds(jobs['clannad-tests']), new Set(['scope', 'build-proofs', 'clannad-strict-gaps']))
  assert.equal(
    jobs['clannad-tests']?.strategy?.matrix?.shard,
    undefined,
    'clannad-tests must run as a single unsharded job',
  )
  assert.ok(
    (jobs['clannad-tests']?.steps ?? []).some(
      (step) => step.run?.includes('--corpus-only') && !step.run?.includes('--shard'),
    ),
    'clannad-tests must run --corpus-only without --shard',
  )

  const buildProofsRun = (jobs['build-proofs']?.steps ?? [])
    .map((step) => step.run ?? '')
    .filter((run) => run.includes('lake build'))
    .join('\n')
  assert.ok(buildProofsRun.length > 0, 'build-proofs must contain a lake build step')
  for (const modFile of STEAM_CHECK_MODULES) {
    const modName = leanModuleName(modFile)
    assert.ok(buildProofsRun.includes(modName), `verify-lean.yml Steam-only build is missing ${modName}`)
  }

  const usesRefs = collectUses(workflow)
  assert.ok(usesRefs.length > 0)
  for (const ref of usesRefs) {
    assert.match(ref, /@[0-9a-f]{40}$/, `Action must be pinned to a full 40-char commit SHA: ${ref}`)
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
