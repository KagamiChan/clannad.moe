import assert from 'node:assert/strict'
import type { History } from '@clannad/core/planner-transition'
import { createPathPlanner, isKeyChoice, type Plan, type RunHistory } from '@clannad/core/path-planner'
import type { PlannerNode, PlannerGraph } from '@clannad/core/planner-types'
import { plannerClearKey, setOrbCount } from '@clannad/core/progress-keys'
import { activeSavePoints } from '../../packages/web/src/save-points.ts'
import { historySets } from '../planner/generate-planner.ts'
import { readGuideJson } from '../planner/guide-loader.ts'
import { data } from './planner-snapshot.ts'

export const planner = createPathPlanner(data)
let cachedHistorySets: ReturnType<typeof historySets> | undefined
export function sharedHistorySets() {
  return (cachedHistorySets ??= historySets(data))
}

export function saveHints(history: RunHistory = {}, plan?: Pick<Plan, 'choices'>) {
  assert.ok(plan || !history.current, 'current history requires a planned visit')
  const points = activeSavePoints(
    data,
    () => false,
    (id, route) => route ?? id,
    JSON.stringify,
    String,
    plan ? { choices: plan.choices, current: history.current } : planner.requirements([], history.school),
  )
  return new Map(
    [...points].map(([menu, point]) => [
      menu,
      {
        ...point,
        arms: point.arms.map((arm) => ({
          ...arm,
          destinations: arm.destinations.map((d) => ({
            ...d,
            prior: d.prior.map((r) => r.label),
            outcome: d.prior.filter((r) => r.outcome).map((r) => r.label),
          })),
        })),
      },
    ]),
  )
}
const saves = readGuideJson('save-bindings.json') as { clears: { flag: number; unlock?: boolean }[] }
export const unlocked = saves.clears.flatMap((c) => ('unlock' in c && c.unlock ? [plannerClearKey(c.flag)] : []))

export function prerequisites(id: string) {
  const school = {
    nagisa_1780: 'nagisa_1790',
    apr20_0210: 'apr20_0220',
    apr22_0180: 'apr22_0190',
    nagisa_0520: 'nagisa_0520',
    apr22_0310: 'apr22_0320',
    apr23_1100: 'apr23_1110',
    nagisa_0110: 'nagisa_0120',
  }
  const after = planner.sectionOf(id) === 'after-story'
  const progress = after ? [...unlocked] : []
  if (id === 'tomoyo_0520') progress.push(plannerClearKey(15))
  if (id === 'nagisa_1330' || id === 'nagisa_1360') progress.push(plannerClearKey(2))
  if (id === 'tomoyo_0930') progress.push(plannerClearKey(13))
  if (id === 'sunohara_0570') progress.push(plannerClearKey(9))
  if (['after_story_1830', 'after_story_1840'].includes(id)) progress.push(plannerClearKey(32))
  const orbs = ['after_story_0560', 'after_story_0590', 'after_story_1740'].includes(id) ? 11 : after ? 8 : 1
  return { progress: setOrbCount(progress, orbs), school }
}

const plans = new Map<string, ReturnType<typeof planner.plan>>()
export function planWithPrerequisites(id: string) {
  const cached = plans.get(id)
  if (cached) return cached
  const { progress, school } = prerequisites(id)
  const plan = planner.plan(id, progress, { school })
  plans.set(id, plan)
  return plan
}

export function fixture(nodes: PlannerNode[]): PlannerGraph {
  return {
    schoolClear: 1,
    replayClear: 43,
    spend: { flag: 32, enables: [33, 10] },
    nodes,
    questions: { X: ['A', 'B'] },
    clears: { 1: 'step' },
    sections: ['school', 'after-story'],
    roots: { school: 'X', after: 'after' },
    targets: [{ id: 'end', kind: 'ending' }],
  }
}

export function fragment(target: string, start: string, current: History = {}) {
  const inputs = Object.entries(current).filter(([, value]) => value !== null)
  const prefix: PlannerNode[] = inputs.map(([key, value], i) => ({
    id: 'input' + i,
    section: 0,
    pick: [key, value!],
    edges: [{ to: i + 1 < inputs.length ? 'input' + (i + 1) : start }],
  }))
  const root = { id: 'fixture', section: 0, edges: [{ to: prefix[0]?.id ?? start }] }
  return createPathPlanner({
    ...data,
    roots: { ...data.roots, school: root.id },
    nodes: [root, ...prefix, ...data.nodes],
    targets: [{ id: target, kind: 'ending' }],
  }).plan(target, [], { start, current })
}

export function withTarget(id: string) {
  return createPathPlanner({ ...data, targets: [{ id, kind: 'ending' }] })
}

export function checklist(id: string) {
  const plan = planWithPrerequisites(id)
  assert.equal(plan.path.at(-1), id)
  return new Map(plan.choices.filter(isKeyChoice).map((step) => [step.choice, step]))
}
