import { load as parseYaml } from 'js-yaml'
import assert from 'node:assert/strict'
import fs from 'node:fs'

export interface WorkflowStep {
  id?: string
  name?: string
  if?: string
  uses?: string
  run?: string
  with?: Record<string, unknown>
}

export interface WorkflowJob {
  needs?: string | string[]
  if?: string
  uses?: string
  outputs?: Record<string, string>
  strategy?: { matrix?: Record<string, unknown[]> }
  steps?: WorkflowStep[]
}

export interface WorkflowDoc {
  on?: {
    push?: { paths?: string[] }
    pull_request?: { paths?: string[] }
  }
  concurrency?: {
    group?: string
    'cancel-in-progress'?: boolean | string
  }
  jobs?: Record<string, WorkflowJob>
}

export function jobNeeds(job: WorkflowJob | undefined): Set<string> {
  if (!job?.needs) return new Set()
  return new Set(Array.isArray(job.needs) ? job.needs : [job.needs])
}

export function collectUses(doc: WorkflowDoc): string[] {
  const refs: string[] = []
  for (const job of Object.values(doc.jobs ?? {})) {
    if (job.uses) refs.push(job.uses)
    for (const step of job.steps ?? []) {
      if (step.uses) refs.push(step.uses)
    }
  }
  return refs
}

export function loadWorkflow(path: string): WorkflowDoc {
  return parseYaml(fs.readFileSync(path, 'utf8')) as WorkflowDoc
}

export function readVerifyLeanInputs(): { workflow: WorkflowDoc; patterns: string[] } {
  const workflow = loadWorkflow('.github/workflows/verify-lean.yml')
  const pushPaths = workflow.on?.push?.paths
  const prPaths = workflow.on?.pull_request?.paths
  assert.ok(Array.isArray(pushPaths) && pushPaths.length > 0, 'Missing on.push.paths in verify-lean.yml')
  assert.deepEqual(prPaths, pushPaths, 'on.pull_request.paths must match on.push.paths')
  return { workflow, patterns: pushPaths }
}

export function assertCompleteShardMatrix(shards: unknown, jobLabel: string): void {
  assert.ok(Array.isArray(shards) && shards.length > 0, `${jobLabel} must define a non-empty shard matrix`)
  const expected = Array.from({ length: shards.length }, (_, index) => `${index + 1}/${shards.length}`)
  assert.deepEqual(shards, expected, `${jobLabel} must define a contiguous 1/N..N/N shard matrix`)
}
