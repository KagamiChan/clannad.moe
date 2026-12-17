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

function actions(course: string, statuses?: string[]) {
  const current: Record<string, string> = {}
  const choices: string[] = []
  const waypoints = course.split('+')
  const targets = waypoints.filter(id => !model.get(id)?.pick || data.targets.some(t => t.id === id))
  if (!targets.length || targets.at(-1) !== waypoints.at(-1)) throw new Error('Missing goal in ' + course)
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
    statuses?.push(part.status)
    if (!part.path.length || required.some(gate => !part.choices.some(c => {
      const pick = model.get(c.choice)?.pick
      return pick && pick[0] === gate.key && pick[1] === gate.accepts[0]
    }))) {
      throw new Error(`No walkthrough for ${target} (${part.status}) ${JSON.stringify(part.missing)}`)
    }
    // A waypoint is also the start of the next segment. Count it only once.
    const path = i + 1 === targets.length ? part.path : part.path.slice(0, -1)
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
  }
  if (!after) school = current
  if (!choices.length) throw new Error('No player actions for ' + course)
  return choices.map(choice => {
    const labels = options.get(choice) ?? new Set<string>()
    const node = nodes.get(choice)
    if (!labels.size && node?.text) labels.add(node.text)
    if (!labels.size) throw new Error('No player-facing option for ' + choice)
    return { choice, labels: [...labels] }
  })
}

function campaign(runs: string[], finalStatuses?: string[]) {
  checked.clear()
  school = {}
  orbCount = 0
  return runs.map((course, i) => actions(course, i + 1 === runs.length ? finalStatuses : undefined))
}

// Try the same explicit player constraint accepted by --guide. The
// original planner chooses every preceding and subsequent answer. Only
// an exact planned choice ID is a candidate for a new execution.
function choiceRequests(prefix: string[], ids: string[]) {
  const initial = campaign(prefix)
  const progress = [...checked]
  const previousSchool = school
  const orbs = orbCount
  const after = planner.sectionOf(data.roots.after)
  const results = ids.map(choice => {
    const node = model.get(choice)
    if (!node?.pick) return { choice, error: 'No planner pick for this guide ID' }
    const section = planner.sectionOf(choice)
    const targets = data.targets.filter(t => (planner.sectionOf(t.id) === after) === (section === after))
    targets.sort((a, b) => Number(planner.sectionOf(b.id) === section) -
                           Number(planner.sectionOf(a.id) === section))
    const rejected: Record<string, string> = {}
    for (const target of targets) {
      checked.clear()
      for (const item of progress) checked.add(item)
      school = previousSchool
      orbCount = orbs
      const name = target.id === choice ? choice : choice + '+' + target.id
      const statuses: string[] = []
      try {
        const picks = actions(name, statuses)
        if (picks.some(p => p.choice === choice)) {
          return { choice, name, actions: picks, statuses, after: section === after }
        }
        rejected[target.id] = 'The requested ID did not occur'
      } catch (error) {
        if (!(error instanceof Error) || !error.message.startsWith('No walkthrough for ')) throw error
        rejected[target.id] = String(error)
      }
    }
    return { choice, error: 'No matching plan for the tested endpoints', rejected }
  })
  return { initial, results }
}

const args = process.argv.slice(2)
if (args[0] === '--targets') {
  console.log(JSON.stringify(data.targets.map(({ id, kind }) => ({ id, kind }))))
} else if (args[0] === '--catalog') {
  const after = planner.sectionOf(data.roots.after)
  // Expected outcomes and menu bindings are for the checker only.
  console.log(JSON.stringify({
    targets: data.targets.map(({ id, kind, eventKey }) => ({
      id, kind, eventKey, after: planner.sectionOf(id) === after, award: model.get(id)?.award,
    })),
    scenes: data.nodes.filter(n => n.sideTarget).map(({ id }) => ({
      id, kind: 'scene', after: planner.sectionOf(id) === after,
    })),
    menus: menus.filter(m => m.role === 'live-choice').map(m => ({
      parent: m.parentId, id: m.scriptMenuId,
      variants: [m.choices, ...(m.variants ?? []).map(v => v.choices)]
        .map(items => items.map(c => ({ node: c.nodeId, text: c.text }))),
    })),
  }))
} else if (args[0] === '--choices') {
  const request: { prefix: string[], ids: string[] } = JSON.parse(readFileSync(0, 'utf8'))
  console.log(JSON.stringify(choiceRequests(request.prefix, request.ids)))
} else if (args[0] === '--batch') {
  const plans: string[][] = JSON.parse(readFileSync(0, 'utf8'))
  console.log(JSON.stringify(plans.map(runs => {
    try {
      const statuses: string[] = []
      return { actions: campaign(runs, statuses), statuses }
    } catch (error) {
      return { error: String(error) }
    }
  })))
} else {
  console.log(JSON.stringify(campaign(args)))
}
