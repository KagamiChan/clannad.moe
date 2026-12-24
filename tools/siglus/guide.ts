// This process is the player. Only the on-screen option names and their
// guide identifiers leave this module. No predicted states, conditions,
// jump destinations or endings are passed into the engine.
import { writeFileSync } from 'node:fs'
import { loadGuide } from '../../scripts/planner/guide-loader.ts'
import { generatePlanner } from '../../scripts/planner/generate-planner.ts'
import type { HistoryGate } from '@clannad/core/planner-types'
import { createPathPlanner } from '@clannad/core/path-planner'
import type { LangKey } from '@clannad/core/language'
import { localizeMenus } from '../../packages/web/src/localize-guide.ts'

const guide = loadGuide()
const args = process.argv.slice(2)
const langIndex = args.indexOf('--lang')
const lang = (langIndex < 0 ? 'zh' : args.splice(langIndex, 2)[1]) as LangKey
if (!['zh', 'ja', 'en'].includes(lang)) throw new Error('Expected --lang zh|ja|en')
const table = guide.menuTable
function locale(language: LangKey) {
  const nodes = new Map(Object.entries(guide.buildNodeIndex(language)))
  const { menus } = localizeMenus(
    table,
    guide.chunkValues(language, 'menus'),
    nodes,
    guide.exits,
    guide.chunkValues(language, 'core'),
    language,
  )
  const items = menus.flatMap((menu) =>
    [...menu.choices, ...(menu.variants ?? []).flatMap((v) => v.choices)].map((item) => ({
      scene: menu.scene,
      line: menu.menuLine,
      serial: item.serial,
      index: item.index,
      node: item.nodeId,
      text: item.text,
    })),
  )
  const options = new Map<string, Set<string>>()
  for (const { node, text } of items) {
    if (!node || !text) continue
    const values = options.get(node) ?? new Set<string>()
    values.add(text)
    options.set(node, values)
  }
  function labels(choice: string) {
    const values = options.get(choice)
    if (values) return [...values]
    const text = nodes.get(choice)?.text
    if (!text) throw new Error('No player-facing option for ' + choice)
    return [text]
  }
  return { labels, menus, items }
}
const zh = locale('zh')
const display = lang === 'zh' ? zh : locale(lang)
if (args[0] === '--catalog') {
  writeFileSync(1, JSON.stringify(display.items.map((item, i) => ({ ...item, zh: zh.items[i].text }))))
  process.exit(0)
}
const data = generatePlanner(guide)
const planner = createPathPlanner(data)
const exits = new Map<string, Set<string>>()
for (const menu of zh.menus) {
  for (const item of menu.choices) {
    if (item.outcome?.kind !== 'exit' || !item.nodeId) continue
    const ids = exits.get(menu.parentId) ?? new Set<string>()
    ids.add(item.nodeId)
    exits.set(menu.parentId, ids)
  }
}

// Prepare a whole sequence offline. These are the walkthrough's own
// assumptions for choosing later inputs. They never count as evidence
// that the engine has completed a route, or even taken a given branch.
const model = new Map(data.nodes.map((node) => [node.id, node]))
const checked = new Set<string>()
let school: Record<string, string> = {}
let orbCount = 0

function actions(course: string, until?: string) {
  const current: Record<string, string> = {}
  const choices: string[] = []
  const waypoints = course.split('+')
  // A replay can ask whether to replace the stored School Life choices.
  const confirmation = waypoints.at(-1) === 'dialog-left' ? waypoints.pop() : undefined
  const targets = waypoints.filter((id) => !model.get(id)?.pick || data.targets.some((t) => t.id === id))
  if (!targets.length || targets.at(-1) !== waypoints.at(-1)) throw new Error('Missing goal in ' + course)
  let stopped = false
  let cursor = 0
  const after = planner.sectionOf(targets[0]) === planner.sectionOf(data.roots.after)
  for (const [i, target] of targets.entries()) {
    const progress = [...checked, ...Array.from({ length: orbCount }, (_, i) => 'orb:' + (i + 1))]
    // An explicit choice before a goal constrains the plan for the whole
    // segment. Planning only up to the choice can miss earlier prerequisites.
    const required: HistoryGate[] = []
    while (waypoints[cursor] !== target) {
      const option = model.get(waypoints[cursor++])!
      const [key, answer] = option.pick!
      required.push(
        option.seen
          ? { kind: 'history', key: option.id, accepts: [option.id] }
          : { kind: 'history', key, accepts: [answer] },
      )
    }
    cursor++
    const player = required.length
      ? createPathPlanner({
          ...data,
          targets: data.targets.map((t) =>
            t.id === target ? { ...t, routes: (t.routes ?? [[]]).map((route) => [...route, ...required]) } : t,
          ),
        })
      : planner
    const part = player.plan(target, progress, { start: targets[i - 1], current, school })
    if (
      !part.path.length ||
      required.some(
        (gate) =>
          !part.choices.some((c) => {
            const pick = model.get(c.choice)?.pick
            return c.choice === gate.key || (pick && pick[0] === gate.key && pick[1] === gate.accepts[0])
          }),
      )
    ) {
      throw new Error(`No walkthrough for ${target} (${part.status}) ${JSON.stringify(part.missing)}`)
    }
    const cut = until ? part.choices.findIndex((step) => step.menu === until) : -1
    const stopIdx = cut >= 0 ? part.path.indexOf(until!) : -1
    // A waypoint is also the start of the next segment. Count it only once.
    const path =
      stopIdx >= 0 ? part.path.slice(0, stopIdx) : i + 1 === targets.length ? part.path : part.path.slice(0, -1)
    for (const id of path) {
      const node = model.get(id)!
      // seen0415:313 records the tape before the first morning choice.
      if (id === 'apr15_0020' && current.apr14_0020 === 'apr14_0030') checked.add('clear:20')
      if (node.seen) current[id] = id
      if (node.pick) current[node.pick[0]] = node.pick[1]
      if (node.award) {
        checked.add('clear:' + node.award.flag)
        orbCount += node.award.orbs
      }
      if (data.targets.some((t) => t.id === id && t.kind === 'ending')) checked.add(id)
    }
    const planned = cut >= 0 ? part.choices.slice(0, cut) : part.choices
    for (const step of planned) {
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
    if (cut >= 0) {
      stopped = true
      break
    }
  }
  if (until && !stopped) throw new Error(`Stop target ${until} is not a planned menu on ${course}`)
  if (!after) school = current
  if (!until && !choices.length) throw new Error('No player actions for ' + course)
  const inputs = choices.map((choice) => ({
    choice,
    labels: zh.labels(choice),
    ...(lang === 'zh' ? {} : { displayLabels: display.labels(choice) }),
  }))
  if (confirmation && !stopped) inputs.push({ choice: confirmation, labels: [confirmation] })
  return inputs
}

if (args[0] === '--targets') {
  console.log(JSON.stringify(data.targets.map(({ id, kind }) => ({ id, kind }))))
} else {
  let until: string | undefined
  let courses = args
  if (args[0] === '--until') {
    if (args.length < 3) throw new Error('Usage: guide.ts --until MENU_ID COURSE...')
    until = args[1]
    courses = args.slice(2)
  }
  console.log(JSON.stringify(courses.map((course, i) => actions(course, i + 1 === courses.length ? until : undefined))))
}
