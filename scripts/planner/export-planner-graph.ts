import { writeFileSync } from 'node:fs'
import { resolve, sep } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { createPathPlanner } from '@clannad/core/path-planner'
import type { History } from '@clannad/core/planner-transition'
import { plannerClearKey, setOrbCount } from '@clannad/core/progress-keys'
import { generatePlanner } from './generate-planner.ts'
import { loadGuide } from './guide-loader.ts'

type Probe = { start: string; current: History; school?: History; orbs?: number; clears?: number[] }

export interface PlannerExportOptions {
  skipHintsAndResumes?: boolean
}

export function buildPlannerExport(
  guide = loadGuide(),
  graph = generatePlanner(guide),
  options: PlannerExportOptions = {},
) {
  const menus = guide.menuTable.bindings.filter((m) => m.role === 'live-choice')
  const endings = guide.saves.clears.flatMap((c) => (c.kind === 'clear' ? c.endings.map((id) => [id, c.flag]) : []))

  let resumes: Array<{
    start: string
    current: [string, string | null][]
    school: [string, string | null][]
    orbs: number
    clears: number[]
    accepted: boolean
  }> = []
  let hints: string[][] = []

  if (!options.skipHintsAndResumes) {
    // Keep probe inputs fixed even if compilation merges distinct occurrences.
    const domain = (id: string) => [...menus.find((m) => m.parentId === id)!.choiceNodes, null]
    // These School Life witnesses have already set the April 15 counter (G[20]).
    const joins = (start: string, trigger: string, menu: string): Probe[] =>
      domain(trigger).flatMap((answer) =>
        domain(menu).map((choice) => ({ start, clears: [20], current: { [trigger]: answer, [menu]: choice } })),
      )
    const unlocked = guide.saves.clears.flatMap((c) => ('unlock' in c && c.unlock ? [c.flag] : []))
    const probes: Probe[] = [
      ...joins('apr15_0290', 'apr15_0140', 'apr15_0260'),
      ...joins('apr22_0630', 'apr16_0080', 'apr22_0600'),
      {
        start: 'apr16_0410',
        clears: [20],
        current: { apr15_0020: 'apr15_0030', apr15_0050: 'apr15_0060', apr15_0140: 'apr15_0160' },
      },
      {
        start: 'fujibayashi_0200',
        clears: [20],
        current: { fujibayashi_0020: 'fujibayashi_0040', fujibayashi_0110: 'fujibayashi_0120' },
      },
      { start: 'tomoyo_0330', current: { tomoyo_0170: 'tomoyo_0180', tomoyo_0300: null } },
      { start: 'tomoyo_0330', clears: [20], current: { tomoyo_0170: 'tomoyo_0190', tomoyo_0300: null } },
      { start: 'apr15_0020', current: {}, orbs: 1, clears: [1, 2, 3, 20] },
      { start: 'apr15_0020', current: {}, orbs: 2, clears: [1, 2, 3, 4, 20] },
      ...[7, 8].map((orbs) => ({
        start: 'after_story_0430',
        current: { after_story_0390: 'after_story_0400' },
        school: { nagisa_1780: 'nagisa_1790', apr22_0310: 'apr22_0320' },
        orbs,
        clears: [...unlocked, 20, 32, ...(orbs === 8 ? [8] : [])],
      })),
    ]
    // Ask only about reaching the join, independently of any later target.
    const targets = [...new Set(probes.map((p) => p.start))].map((id) => ({ id, kind: 'event' as const }))
    const planner = createPathPlanner({ ...graph, targets })
    resumes = probes.map(({ start, current, school = {}, orbs = 0, clears = [] }) => {
      const progress = setOrbCount(clears.map(plannerClearKey), orbs)
      const { status } = planner.resume(start, progress, { start, current, school })
      return {
        start,
        current: Object.entries(current),
        school: Object.entries(school),
        orbs,
        clears,
        accepted: status === 'reachable' || status === 'conditional',
      }
    })
    // Untrusted input suggestions for School Life visits absent from the corpus.
    const search = createPathPlanner(graph)
    const goals = new Set(
      Object.values(graph.forks!).flatMap((entries) =>
        Object.entries(entries).flatMap(([goal, alternatives]) => (alternatives.length ? [goal] : [])),
      ),
    )
    const picks = new Set(graph.nodes.filter((n) => n.pick).map((n) => n.id))
    hints = [...goals]
      .filter((id) => search.sectionOf(id) !== 'after-story')
      .map((id) => search.plan(id, []).path.filter((step) => picks.has(step)))
      .filter((path) => path.length)
  }
  const events = guide.saves.events.map((e) => ({
    key: e.key,
    target: e.target,
    flag: (e.both ?? e.realLive)![0],
  }))
  const achievementFlags = new Map(
    guide.achievements.flatMap((a) => (a.kind === 'target' ? [[a.targetId, a.flag] as const] : [])),
  )
  const exportTargets = graph.targets.map((t) => ({
    ...t,
    ...(t.flag === undefined && t.kind === 'achievement' && achievementFlags.has(t.id)
      ? { flag: achievementFlags.get(t.id) }
      : {}),
  }))
  return {
    ...graph,
    safeTags: guide.safeTags,
    targets: exportTargets,
    events,
    hints,
    menus,
    school: guide.saves.school,
    endings,
    resumes,
  }
}

const selfUrl = new URL(import.meta.url)
selfUrl.search = ''
if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(selfUrl)) {
  const args = process.argv.slice(2)
  let output: string | undefined
  let dataDir: string | undefined
  for (let i = 0; i < args.length; i++) {
    const arg = args[i]
    if (arg === '--data') {
      const value = args[++i]
      if (!value) throw Error('Usage: node scripts/planner/export-planner-graph.ts [--data DIR] OUTPUT')
      dataDir = value
      continue
    }
    if (!output && !arg.startsWith('-')) {
      output = arg
      continue
    }
    throw Error(`Unknown argument: ${arg}`)
  }
  if (!output) throw Error('Usage: node scripts/planner/export-planner-graph.ts [--data DIR] OUTPUT')
  const guide = dataDir ? loadGuide(pathToFileURL(resolve(dataDir) + sep)) : loadGuide()
  writeFileSync(output, JSON.stringify(buildPlannerExport(guide)) + '\n')
}
