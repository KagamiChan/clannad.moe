// Load one faulty compiler in an isolated Node process. Keep the checked
// source tree intact and run the normal exporter, including fork discovery.
import assert from 'node:assert/strict'
import { registerHooks } from 'node:module'
import { readFileSync } from 'node:fs'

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
    'else gates.push(clear(award.flag, false))',
    "else if (node.id !== 'tomoyo_0930') gates.push(clear(award.flag, false))",
  ],
  // Use a flag still clear on the witnessed repeat, so the update really increments.
  'repeat-orb': [
    'generate-planner.ts',
    'const graph = {',
    "byId.get('tomoyo_0931')!.award = { flag: replayClear, orbs: 1 }; const graph = {",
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
const [file, original, replacement] = cases[process.argv[3]]
registerHooks({
  load(url, context, next) {
    if (!url.endsWith('/' + file)) return next(url, context)
    const source = readFileSync(new URL(url), 'utf8')
    if (source.split(original).length !== 2) throw Error('Expected one mutation site in ' + file)
    return { format: 'module-typescript', shortCircuit: true, source: source.replace(original, replacement) }
  },
})
await import('./export-planner-graph.ts')

function compiled(file: string) {
  const { nodes, targets, questions, forks, resumes, clears } = JSON.parse(readFileSync(file, 'utf8'))
  return { nodes, targets, questions, forks, resumes, clears }
}
assert.notDeepEqual(compiled(process.argv[2]), compiled(process.argv[4]), 'Compiler mutation had no effect')
