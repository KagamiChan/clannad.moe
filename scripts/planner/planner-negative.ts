// Load faulty compiler modules in-process via query-keyed registerHooks imports.
// Keep the checked source tree intact and run full graph export per fault.
import assert from 'node:assert/strict'
import { readFileSync, writeFileSync } from 'node:fs'
import { registerHooks } from 'node:module'
import { loadGuide } from './guide-loader.ts'

const cases: Record<string, [string, string, string]> = {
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
}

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

function compiled(data: Record<string, unknown>) {
  const { nodes, targets, questions, forks, resumes, clears } = data
  return { nodes, targets, questions, forks, resumes, clears }
}

function parseJobs(argv: string[]): { baselineFile: string; jobs: [string, string][] } {
  if (argv[2] === '--batch') {
    const baselineFile = argv[3]
    const rest = argv.slice(4)
    if (!baselineFile || rest.length === 0 || rest.length % 2 !== 0) {
      throw Error('Usage: node scripts/planner/planner-negative.ts --batch BASELINE FAULT OUTPUT [FAULT OUTPUT ...]')
    }
    const jobs: [string, string][] = []
    for (let i = 0; i < rest.length; i += 2) jobs.push([rest[i], rest[i + 1]])
    return { baselineFile, jobs }
  }
  const [, , output, fault, baselineFile] = argv
  if (!output || !fault || !baselineFile) {
    throw Error('Usage: node scripts/planner/planner-negative.ts OUTPUT FAULT BASELINE')
  }
  return { baselineFile, jobs: [[fault, output]] }
}

const { baselineFile, jobs } = parseJobs(process.argv)
const guide = loadGuide()
const baseline = compiled(JSON.parse(readFileSync(baselineFile, 'utf8')))

for (const [fault, output] of jobs) {
  if (!cases[fault]) throw Error('Unknown planner fault: ' + fault)
  const exporterUrl = new URL('./export-planner-graph.ts', import.meta.url)
  exporterUrl.searchParams.set('fault', fault)
  const { buildPlannerExport } = (await import(exporterUrl.href)) as typeof import('./export-planner-graph.ts')
  const json = JSON.stringify(buildPlannerExport(guide)) + '\n'
  assert.notDeepEqual(compiled(JSON.parse(json)), baseline, `Compiler mutation (${fault}) had no effect`)
  writeFileSync(output, json)
}
