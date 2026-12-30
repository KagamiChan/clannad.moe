import { localeParens, localeSeparator, localeSlash, type Lang, type LangKey } from '@clannad/core/language'
import {
  matchesSavePrefix,
  type ChoiceStep,
  type Plan,
  type RunHistory,
  type createPathPlanner,
} from '@clannad/core/path-planner'
import type { PersistentGate, PlannerData, SavePoint } from '@clannad/core/planner-types'

export type SaveReason = { alternatives: [question: string, choice: string][][]; label: string; outcome: boolean }

type RecoveryArm = {
  choice: string
  label: string
  destinations: {
    id: string
    section: string
    label: string
    missing: string[]
    prior: SaveReason[]
    followUp: boolean
  }[]
}
export type ActiveSavePoint = Omit<SavePoint, 'arms' | 'tests'> & { arms: RecoveryArm[]; missing: string[] } & (
    | { kind: 'reference' }
    | { kind: 'reminder'; step: ChoiceStep }
    | { kind: 'return'; step: ChoiceStep }
  )
export type ActiveSavePoints = ReadonlyMap<string, ActiveSavePoint> & { returns: ActiveSavePoint[] }
type Requirements = ReturnType<ReturnType<typeof createPathPlanner>['requirements']>

export function activeSavePoints(
  {
    nodes,
    savePoints,
    saveChoices,
    saveDates,
  }: Pick<PlannerData, 'nodes' | 'savePoints' | 'saveChoices' | 'saveDates'>,
  completed: (id: string) => boolean,
  title: (id: string, route?: string) => string,
  requirementLabel: (gate: PersistentGate) => string,
  unlockLabel: (done: number) => string,
  source: Requirements | (Pick<Plan, 'choices'> & { replay?: boolean; current?: RunHistory['current'] }),
  full = true,
  schoolLabel = 'School Life',
  lang: Lang | LangKey = 'en',
): ActiveSavePoints {
  const sep = localeSeparator(lang)
  const slash = localeSlash(lang)
  const requirements = 'choices' in source ? undefined : source
  const current = 'choices' in source ? source.current : undefined
  const visits = new Map<string, number>()
  const returns: ActiveSavePoint[] = []
  const active = Object.assign(new Map<string, ActiveSavePoint>(), { returns })
  const labels = new Map<string, Set<string>>()
  const base = (id: string) =>
    [saveDates[id], id]
      .filter(Boolean)
      .map((key) => title(key))
      .join(' ')
  function register(id: string, question: string) {
    const label = base(id)
    const menus = labels.get(label) ?? new Set()
    menus.add(question)
    labels.set(label, menus)
  }
  // A same-day alternative can share a label without appearing in any save path.
  for (const { id, pick } of nodes) if (pick) register(id, pick[0])
  for (const gates of requirements?.earlier.values() ?? []) {
    for (const { question, choices } of gates) for (const id of choices) register(id, question)
  }
  function dated(option: string, question: string) {
    const label = base(option)
    return (labels.get(label)?.size ?? 0) > 1 ? label + localeParens(lang, title(question)) : label
  }
  const persistent = (id: string) => requirements?.missing.get(id) ?? []

  function project(point: SavePoint, step?: ChoiceStep, fork?: ChoiceStep['fork']) {
    const { menu, section: chapter, scope, replay } = point
    const info = { menu, section: chapter, scope, replay }
    // A compiled visit also knows forced picks missing from the UI list.
    const prefix = {
      has(choice: string) {
        const pick = saveChoices[choice]?.pick
        if (fork?.current && pick) return fork.current[pick[0]] === pick[1]
        return visits.has(choice) || Boolean(current && pick && current[pick[0]] === pick[1])
      },
    }
    const menuGates = persistent(point.menu)
    const missing = menuGates.map(requirementLabel)
    if (!step && point.section === 'after-story' && requirements?.locked !== undefined) {
      missing.unshift(unlockLabel(requirements.locked))
    }
    const arms: RecoveryArm[] = []
    for (const { choice, targets, paths } of point.arms) {
      const selected = choice === step?.choice
      const alternative = fork?.alternatives.find((arm) => arm.choice === choice)
      const ids = !fork ? targets : selected ? [fork.target] : (alternative?.targets ?? [])
      const grouped = new Map<string, RecoveryArm['destinations'][number]>()
      for (const id of ids) {
        if (!point.replay && !(selected && 'replay' in source && source.replay) && completed(id)) continue
        if (!step && requirements?.excluded.has(id)) continue
        const path = paths[id]
        const { section, individual, prior, alternatives, outcome, followUp, example } = path
        if (alternative?.conditional?.includes(id) && !matchesSavePrefix(path, prefix)) continue
        const route = point.scope === 'cross-route' && !individual ? section : undefined
        const key = route ?? id
        const needs = persistent(id)
          .filter(
            (gate) =>
              gate.kind !== 'clear' ||
              !menuGates.some((g) => g.kind === 'clear' && g.flag === gate.flag && g.matches === gate.matches),
          )
          .map(requirementLabel)
        const existing = grouped.get(key)
        if (existing && existing.missing.length <= needs.length) continue
        // A reference can illustrate any witness. A live plan should
        // never describe a different witness as the player's prefix.
        const shown = step && example ? example.filter((id) => prefix.has(id)) : (example ?? prior)
        const reasons = shown.map((c) => [[c]])
        if (step) {
          if (!alternatives.some((group) => group.every((c) => shown.includes(c)))) {
            const actual = alternatives.find((group) => group.every((c) => prefix.has(c)))
            for (const c of actual ?? []) if (!shown.includes(c)) reasons.push([[c]])
          }
          if (selected) for (const c of path.implied) if (!shown.includes(c)) reasons.push([[c]])
          // A resumed plan can omit the prefix, or follow another example.
          // Never compare path offsets and graph ranks on the same scale.
          const complete = reasons.every(([[id]]) => visits.has(id))
          const order = (id: string) => (complete ? visits.get(id)! : saveChoices[id].order)
          reasons.sort((a, b) => order(a[0][0]) - order(b[0][0]))
        }
        // Keep alternate ways to satisfy a later check separate from the
        // ordered example. Do not mix their upstream decisions into it.
        const showAlternatives =
          alternatives.length > 1 &&
          (point.scope === 'in-route' || alternatives.flat().every((c) => outcome.includes(c)))
        if (showAlternatives) reasons.push(alternatives)
        const earlier: SaveReason[] = reasons.map((groups) => ({
          alternatives: groups.map((group) => group.map((c) => saveChoices[c].pick)),
          outcome:
            groups === alternatives ||
            groups.every((group) =>
              group.every((c) => outcome.includes(c) && !(showAlternatives && alternatives.flat().includes(c))),
            ),
          label: groups.map((group) => group.map((c) => dated(c, saveChoices[c].pick[0])).join(' + ')).join(slash),
        }))
        if (!step)
          for (const { question, choices, school } of requirements?.earlier.get(id) ?? []) {
            const label = choices.map((c) => dated(c, question)).join(slash)
            earlier.push({
              alternatives: choices.map((c) => [[question, c]]),
              outcome: false,
              label: school ? schoolLabel + sep + label : label,
            })
          }
        grouped.set(key, { id, section, label: title(id, route), missing: needs, followUp, prior: earlier })
      }
      if (grouped.size) arms.push({ choice, label: title(choice), destinations: [...grouped.values()] })
    }
    if (step) {
      const current = arms.find((arm) => arm.choice === step.choice)
      if (!current) return
      if (full) returns.unshift({ ...info, arms: [current], missing, kind: 'return', step })
      if (arms.length >= 2) active.set(point.menu, { ...info, arms, missing, kind: 'reminder', step })
    } else if (arms.length >= 2) active.set(point.menu, { ...info, arms, missing, kind: 'reference' })
  }
  if ('choices' in source) {
    for (const step of source.choices) {
      visits.set(step.choice, step.visit)
      const fork = step.fork
      if (!fork) continue
      const point = savePoints.find((p) => p.menu === step.menu)
      if (point) project(point, step, fork)
    }
  } else for (const point of savePoints) project(point)
  return active
}

export function activeSavePointsBySection(points?: ActiveSavePoints) {
  const counts = new Map<string, number>()
  points?.forEach(({ section }) => counts.set(section, (counts.get(section) ?? 0) + 1))
  return counts
}

export function resolveSavePointForMenu(points: ActiveSavePoints | undefined, menu: string) {
  return points?.get(menu) ?? points?.returns.find((entry) => entry.menu === menu)
}

export function alternativeRecoveryForStep(points: ActiveSavePoints | undefined, step: ChoiceStep) {
  const point = points?.get(step.menu)
  return point?.kind === 'reminder' && point.step === step ? point.arms.filter((a) => a.choice !== step.choice) : []
}

type SaveArmDestination = ActiveSavePoint['arms'][number]['destinations'][number]

type PriorDestinationGroup = {
  key: string
  earlier: SaveReason[]
  outcome: SaveReason[]
  destinations: SaveArmDestination[]
}

function groupDestinationsByPrior(destinations: SaveArmDestination[]): PriorDestinationGroup[] {
  const groups = new Map<string, PriorDestinationGroup>()
  for (const dest of destinations) {
    const earlier = dest.prior.filter((item) => item.alternatives.length === 1 || !item.outcome)
    const outcome = dest.prior.filter((item) => item.outcome)
    const key = JSON.stringify([
      earlier.map((item) => [item.label, item.alternatives]),
      outcome.map((item) => [item.label, item.alternatives]),
    ])
    const existing = groups.get(key)
    if (existing) {
      existing.destinations.push(dest)
    } else {
      groups.set(key, { key, earlier, outcome, destinations: [dest] })
    }
  }
  return [...groups.values()]
}

export function projectSavePointCard(point: ActiveSavePoint) {
  const returning = point.kind === 'return'
  return {
    scope: point.scope,
    heading: returning ? 'ui_save_return_heading' : 'ui_save_heading',
    intro: returning
      ? 'ui_save_return_intro'
      : point.replay
        ? 'ui_save_replay'
        : point.scope === 'cross-route'
          ? 'ui_save_cross'
          : 'ui_save_inside',
    followUp: point.arms.some((arm) => arm.destinations.some((d) => d.followUp)),
    missing: point.missing,
    arms: point.arms.map((arm) => ({ ...arm, groups: groupDestinationsByPrior(arm.destinations) })),
  } as const
}
