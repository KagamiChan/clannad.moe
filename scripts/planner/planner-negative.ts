// Load faulty compiler modules in-process via query-keyed registerHooks imports.
// Keep the checked source tree intact and run full graph export per fault.
import assert from 'node:assert/strict'
import { readFileSync, writeFileSync } from 'node:fs'
import { registerHooks } from 'node:module'
import { availableParallelism } from 'node:os'
import { isMainThread, parentPort, Worker, workerData } from 'node:worker_threads'
import type { PlannerData } from '@clannad/core/planner-types'
import { loadGuide } from './guide-loader.ts'

const COMPILER_FILE = 'generate-planner.ts'

const cases: Record<string, readonly [string, string, string]> = {
  fork: [
    'generate-planner.ts',
    'if (targets.length) approved.push',
    "if (a.choice === 'after_story_1700') targets.push('after_story_1760'); if (targets.length) approved.push",
  ],
  polarity: [
    'generate-planner.ts',
    'const paths = guide.branches.get(to) ?',
    "const paths = (node.id === 'tomoyo_0900' ? !guide.branches.get(to) : guide.branches.get(to)) ?",
  ],
  repeat: [
    'generate-planner.ts',
    'const graph = {',
    "nodes.find((n) => n.id === 'tomoyo_0923')!.edges = []; const graph = {",
  ],
  // Use a flag still clear on the witnessed repeat, so the update really increments.
  'repeat-orb': [
    'generate-planner.ts',
    'const graph = {',
    "nodes.find((n) => n.id === 'tomoyo_0923')!.award = { flag: replayClear, orbs: 1 }; const graph = {",
  ],
  scope: [
    'generate-planner.ts',
    'choices.set(choice.nodeId, [first.parentId, option])',
    `const { menu: physical } = live.find(({ menu: m }) => m.scriptMenuId === menu.scriptMenuId)!
      choices.set(choice.nodeId, [physical.parentId, physical.choiceNodes[choice.index] ?? option])`,
  ],
  resume: [
    'path-planner.ts',
    '.filter(([key]) => !after || sectionOf(key) === sectionOf(start))',
    '.filter(([key, value]) => value !== null && (!after || sectionOf(key) === sectionOf(start)))',
  ],
  'fuuko-exclude': [
    'generate-planner.ts',
    'const excluded = (rule.exclude ?? []).flatMap((id) => not(picked(id))(true)[0])',
    "const excluded = target.id === 'fuuko_0850' ? [] : (rule.exclude ?? []).flatMap((id) => not(picked(id))(true)[0])",
  ],
  'tomoyo-clear': [
    'generate-planner.ts',
    'const flag = rule.clear',
    "const flag = target.id === 'tomoyo_0520' ? undefined : rule.clear",
  ],
  'tomoyo-group': [
    'generate-planner.ts',
    'const tests = rule.groups.map((group) => any(...group.map(picked)))',
    "const tests = (target.id === 'tomoyo_0520' ? rule.groups.slice(1) : rule.groups).map((group) => any(...group.map(picked)))",
  ],
  'apr22-exactly-one': [
    'generate-planner.ts',
    'if (rule.exactlyOne) {',
    "if (rule.exactlyOne && target.id !== 'apr22_0870') {",
  ],
  'apr22-exclude': [
    'generate-planner.ts',
    'for (const id of rule.exclude ?? []) tests.push(not(picked(id)))',
    "for (const id of target.id === 'apr22_0870' ? [] : (rule.exclude ?? [])) tests.push(not(picked(id)))",
  ],
  'event-key': ['export-planner-graph.ts', 'key: e.key,', "key: e.target === 'fuuko_0850' ? '64HIT' : e.key,"],
  'event-register': [
    'export-planner-graph.ts',
    'flag: (e.both ?? e.realLive)![0],',
    "flag: e.target === 'tomoyo_0520' ? 22 : (e.both ?? e.realLive)![0],",
  ],
}

// Compiler faults mutate generate-planner.ts and must recompute generatePlanner(guide).
// Non-compiler faults (resume, event-key, event-register) reuse the precomputed baseline graph.
function isCompilerFault(fault: string): boolean {
  return cases[fault][0] === COMPILER_FILE
}

function installHooks() {
  registerHooks({
    resolve(specifier, context, next) {
      const resolved = next(specifier, context)
      const parentFault = context.parentURL ? new URL(context.parentURL).searchParams.get('fault') : null
      if (!parentFault) return resolved
      const entry = cases[parentFault]
      if (!entry) throw Error('Unknown planner fault: ' + parentFault)
      const [file] = entry
      const url = new URL(resolved.url)
      if (
        url.protocol === 'file:' &&
        (url.pathname.endsWith('/' + file) ||
          url.pathname.endsWith('/export-planner-graph.ts') ||
          url.pathname.endsWith('/generate-planner.ts'))
      ) {
        url.searchParams.set('fault', parentFault)
        return { ...resolved, url: url.href }
      }
      return resolved
    },
    load(url, context, next) {
      const parsed = new URL(url)
      const fault = parsed.searchParams.get('fault')
      if (!fault) return next(url, context)
      const entry = cases[fault]
      if (!entry) throw Error('Unknown planner fault: ' + fault)
      const [file, original, replacement] = entry
      if (!parsed.pathname.endsWith('/' + file)) return next(url, context)
      parsed.search = ''
      const source = readFileSync(parsed, 'utf8')
      if (source.split(original).length !== 2) throw Error('Expected one mutation site in ' + file)
      return { format: 'module-typescript', shortCircuit: true, source: source.replace(original, replacement) }
    },
  })
}

function compiled(data: Record<string, unknown>) {
  const { nodes, targets, events, questions, forks, resumes, clears } = data
  return { nodes, targets, events, questions, forks, resumes, clears }
}

type Guide = ReturnType<typeof loadGuide>
type Job = [fault: string, output: string]
type WorkerInput = { baselineFile: string }
type WorkerMessage = { ok: true } | { ok: false; error: string }

function parseJobs(argv: string[]): { baselineFile: string; jobs: Job[] } {
  if (argv[2] === '--batch') {
    const baselineFile = argv[3]
    const rest = argv.slice(4)
    if (!baselineFile || rest.length === 0 || rest.length % 2 !== 0) {
      throw Error('Usage: node scripts/planner/planner-negative.ts --batch BASELINE FAULT OUTPUT [FAULT OUTPUT ...]')
    }
    const jobs: Job[] = []
    for (let i = 0; i < rest.length; i += 2) jobs.push([rest[i], rest[i + 1]])
    return { baselineFile, jobs }
  }
  const [, , output, fault, baselineFile] = argv
  if (!output || !fault || !baselineFile) {
    throw Error('Usage: node scripts/planner/planner-negative.ts OUTPUT FAULT BASELINE')
  }
  return { baselineFile, jobs: [[fault, output]] }
}

async function runFault(
  fault: string,
  output: string,
  guide: Guide,
  baseline: ReturnType<typeof compiled>,
  baseGraph: PlannerData,
) {
  if (!cases[fault]) throw Error('Unknown planner fault: ' + fault)
  const exporterUrl = new URL('./export-planner-graph.ts', import.meta.url)
  exporterUrl.searchParams.set('fault', fault)
  const { buildPlannerExport } = (await import(exporterUrl.href)) as typeof import('./export-planner-graph.ts')
  const exported = isCompilerFault(fault) ? buildPlannerExport(guide) : buildPlannerExport(guide, baseGraph)
  const json = JSON.stringify(exported) + '\n'
  assert.notDeepEqual(compiled(JSON.parse(json)), baseline, `Compiler mutation (${fault}) had no effect`)
  writeFileSync(output, json)
}

async function runWithWorkers(baselineFile: string, jobs: Job[], workerCount: number) {
  // Schedule compiler faults first so fast non-compiler faults fill tail gaps across workers.
  const queue: Job[] = [
    ...jobs.filter(([fault]) => isCompilerFault(fault)),
    ...jobs.filter(([fault]) => !isCompilerFault(fault)),
  ]
  let nextIndex = 0
  let remaining = queue.length
  const workers: Worker[] = []

  await new Promise<void>((resolve, reject) => {
    let settled = false
    const fail = (err: Error) => {
      if (settled) return
      settled = true
      for (const w of workers) void w.terminate()
      reject(err)
    }
    const dispatch = (worker: Worker) => {
      if (settled) return
      if (nextIndex < queue.length) {
        worker.postMessage(queue[nextIndex++])
      } else {
        worker.postMessage(null)
      }
    }

    for (let i = 0; i < workerCount; i++) {
      const worker = new Worker(new URL(import.meta.url), {
        workerData: { baselineFile } satisfies WorkerInput,
      })
      workers.push(worker)

      worker.on('message', (msg: WorkerMessage) => {
        if (settled) return
        if (!msg.ok) {
          fail(new Error(msg.error))
          return
        }
        remaining--
        if (remaining === 0) {
          settled = true
          worker.postMessage(null)
          resolve()
          return
        }
        dispatch(worker)
      })

      worker.on('error', (err) => {
        fail(err instanceof Error ? err : new Error(String(err)))
      })

      worker.on('exit', (code) => {
        if (!settled && code !== 0) {
          fail(new Error(`Planner negative worker exited with code ${code}`))
        }
      })

      dispatch(worker)
    }
  })
}

if (isMainThread) {
  const { baselineFile, jobs } = parseJobs(process.argv)
  for (const [fault] of jobs) {
    if (!cases[fault]) throw Error('Unknown planner fault: ' + fault)
  }
  const workerCount = Math.min(availableParallelism(), 4, jobs.length)
  if (workerCount <= 1) {
    installHooks()
    const guide = loadGuide()
    const baselineRaw = JSON.parse(readFileSync(baselineFile, 'utf8')) as Record<string, unknown>
    const baseline = compiled(baselineRaw)
    const baseGraph = baselineRaw as unknown as PlannerData
    for (const [fault, output] of jobs) {
      await runFault(fault, output, guide, baseline, baseGraph)
    }
  } else {
    await runWithWorkers(baselineFile, jobs, workerCount)
  }
} else {
  const port = parentPort!
  const { baselineFile } = workerData as WorkerInput
  installHooks()
  const guide = loadGuide()
  const baselineRaw = JSON.parse(readFileSync(baselineFile, 'utf8')) as Record<string, unknown>
  const baseline = compiled(baselineRaw)
  const baseGraph = baselineRaw as unknown as PlannerData

  port.on('message', async (job: Job | null) => {
    if (job === null) {
      port.close()
      return
    }
    try {
      await runFault(job[0], job[1], guide, baseline, baseGraph)
      port.postMessage({ ok: true } satisfies WorkerMessage)
    } catch (err) {
      const message = err instanceof Error ? (err.stack ?? err.message) : String(err)
      port.postMessage({ ok: false, error: message } satisfies WorkerMessage)
    }
  })
}
