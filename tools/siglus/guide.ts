// This process is the player. Only the on-screen option names and their
// guide identifiers leave this module. No predicted states, conditions,
// jump destinations or endings are passed into the engine.
import { readFileSync } from 'node:fs'
import { generatePlanner } from '../../scripts/generate-planner.ts'
import type { HistoryGate } from '../../web/src/planner-types.ts'
import { createPathPlanner } from '../../web/src/path-planner.ts'
import { localizeMenus } from '../../web/src/localize-guide.ts'

function read(file: string) {
  return JSON.parse(readFileSync(new URL('../../data/' + file, import.meta.url), 'utf8'))
}
const nodes = new Map<string, { text: string }>(Object.entries(read('locales/zh/node-index.json')))
const { menus } = localizeMenus(read('menus.json'), read('locales/zh/menus.json').values, nodes)
const data = generatePlanner()
const planner = createPathPlanner(data)
const options = new Map<string, Set<string>>()
const exits = new Map<string, Set<string>>()
for (const menu of menus) {
  for (const item of menu.choices) {
    if (item.outcome?.kind !== 'exit' || !item.nodeId) continue
    const ids = exits.get(menu.parentId) ?? new Set<string>()
    ids.add(item.nodeId)
    exits.set(menu.parentId, ids)
  }
  for (const item of [...menu.choices, ...(menu.variants ?? []).flatMap(v => v.choices)]) {
    if (!item.nodeId || !item.text) continue
    const values = options.get(item.nodeId) ?? new Set<string>()
    values.add(item.text)
    options.set(item.nodeId, values)
  }
}

// Prepare a whole sequence offline. These are the walkthrough's own
// assumptions for choosing later inputs. They never count as evidence
// that the engine has completed a route, or even taken a given branch.
const model = new Map(data.nodes.map(node => [node.id, node]))
const checked = new Set<string>()
let school: Record<string, string> = {}
let orbCount = 0

function actions(course: string, until?: string) {
  const current: Record<string, string> = {}
  const choices: string[] = []
  const waypoints = course.split('+')
  const targets = waypoints.filter(id => !model.get(id)?.pick || data.targets.some(t => t.id === id))
  if (!targets.length || targets.at(-1) !== waypoints.at(-1)) throw new Error('Missing goal in ' + course)
  const untilSection = until ? data.sections.indexOf(until) : -1
  let stopped = false
  let cursor = 0
  const after = planner.sectionOf(targets[0]) === planner.sectionOf(data.roots.after)
  for (const [i, target] of targets.entries()) {
    const progress = [...checked, ...Array.from({ length: orbCount }, (_, i) => 'orb:' + (i + 1))]
    // An explicit choice before a goal constrains the plan for the whole
    // segment. Planning only up to the choice can miss earlier prerequisites.
    const required: HistoryGate[] = []
    while (waypoints[cursor] !== target) {
      const [key, answer] = model.get(waypoints[cursor++])!.pick!
      required.push({ kind: 'history', key, accepts: [answer] })
    }
    cursor++
    const player = required.length ? createPathPlanner({
      ...data,
      targets: data.targets.map(t => t.id === target
        ? { ...t, routes: (t.routes ?? [[]]).map(route => [...route, ...required]) } : t),
    }) : planner
    const part = player.plan(target, progress, { start: targets[i - 1], current, school })
    if (!part.path.length || required.some(gate => !part.choices.some(c => {
      const pick = model.get(c.choice)?.pick
      return pick && pick[0] === gate.key && pick[1] === gate.accepts[0]
    }))) {
      throw new Error(`No walkthrough for ${target} (${part.status}) ${JSON.stringify(part.missing)}`)
    }
    const stopIdx = until
      ? part.path.findIndex(id => id === until || (untilSection >= 0 && model.get(id)?.section === untilSection))
      : -1
    if (stopIdx >= 0 && !part.choices.some(step => part.path.indexOf(step.menu) >= stopIdx)) {
      throw new Error(`Stop target ${until} has no remaining menu on ${course}`)
    }
    // A waypoint is also the start of the next segment. Count it only once.
    const path = stopIdx >= 0 ? part.path.slice(0, stopIdx) : i + 1 === targets.length ? part.path : part.path.slice(0, -1)
    for (const id of path) {
      const node = model.get(id)!
      if (node.seen) current[id] = id
      if (node.pick) current[node.pick[0]] = node.pick[1]
      if (node.award) {
        checked.add('clear:' + node.award.flag)
        orbCount += node.award.orbs
      }
      if (data.targets.some(t => t.id === id && t.kind === 'ending')) checked.add(id)
    }
    for (const step of part.choices) {
      if (stopIdx >= 0) {
        const menuIdx = part.path.indexOf(step.menu)
        if (menuIdx < 0 || menuIdx >= stopIdx) break
      }
      // The companion displays a menu exit when there is no separate
      // card. A menu title is never a player-facing button label.
      if (step.menu !== step.choice) {
        choices.push(step.choice)
      } else {
        const ids = exits.get(step.menu)
        if (ids?.size !== 1) throw new Error('Missing or ambiguous exit for ' + step.menu)
        choices.push(...ids)
      }
    }
    if (stopIdx >= 0) {
      stopped = true
      break
    }
  }
  if (until && !stopped) throw new Error(`Stop target ${until} not visited on ${course}`)
  if (!after) school = current
  if (!until && !choices.length) throw new Error('No player actions for ' + course)
  return choices.map(choice => {
    const labels = options.get(choice) ?? new Set<string>()
    const node = nodes.get(choice)
    if (!labels.size && node?.text) labels.add(node.text)
    if (!labels.size) throw new Error('No player-facing option for ' + choice)
    return { choice, labels: [...labels] }
  })
}

const args = process.argv.slice(2)
if (args[0] === '--targets') {
  console.log(JSON.stringify(data.targets.map(({ id, kind }) => ({ id, kind }))))
} else {
  let until: string | undefined
  let courses = args
  if (args[0] === '--until') {
    if (args.length < 3) throw new Error('Usage: guide.ts --until NODE_OR_SECTION COURSE...')
    until = args[1]
    courses = args.slice(2)
  }
  console.log(JSON.stringify(courses.map((course, i) => actions(course, i + 1 === courses.length ? until : undefined))))
}
