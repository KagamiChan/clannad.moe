import { writeFileSync } from 'node:fs'
import { createPathPlanner } from '../web/src/path-planner.ts'
import { generateGraph, historySets } from './generate-planner.ts'
import { loadGuide } from './guide-loader.ts'

const output = process.argv[2]
if (!output) throw Error('Usage: node scripts/export-planner-graph.ts OUTPUT')
const guide = loadGuide()
const { graph } = generateGraph(guide)
const transfers = historySets(graph).schoolTransfers()

// Probe both an ordinary and a scoped physical menu at a join. The rest
// of each prefix is unspecified. Lean checks the observations independently.
const joins = [
  { start: 'apr15_0290', trigger: 'apr15_0140', menu: 'apr15_0260' },
  { start: 'apr22_0630', trigger: 'apr16_0080', menu: 'apr22_0600' },
]
const planner = createPathPlanner({ ...graph, transfers, targets: joins.map(({ start }) => ({ id: start, kind: 'event' })) })
const domain = (id: string) => [...graph.questions[id], null]
const resumes = joins.flatMap(({ start, trigger, menu }) =>
  domain(trigger).flatMap(answer => domain(menu).map(choice => {
    const current = { [trigger]: answer, [menu]: choice }
    const { status } = planner.resume(start, [], { start, current })
    return { start, current: Object.entries(current), accepted: status === 'reachable' || status === 'conditional' }
  })))

const endings = guide.saves.clears.flatMap(c => c.kind === 'clear' ? c.endings.map(id => [id, c.flag]) : [])
writeFileSync(output, JSON.stringify({ ...graph, transfers, school: guide.saves.school, endings, resumes }) + '\n')
