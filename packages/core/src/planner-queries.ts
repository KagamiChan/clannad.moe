import { guard, updates, type History } from './planner-transition.ts'
import { countOrbs, MAX_ORBS, plannerClearKey } from './progress-keys.ts'
import type { prepare, Workspace } from './planner-analysis.ts'
import type { Plan, PlannerIndex, RunHistory, Visit } from './planner-index.ts'
import { absences, recordedGates, type SchoolRunFn } from './planner-join.ts'
import type { SearchFn } from './planner-solver.ts'
import type { HistoryGate, PersistentGate } from './planner-types.ts'

// Report unmet catalog prerequisites separately from any goal search.
export function computeRequirements(index: PlannerIndex, progress: string[], school: History = {}) {
  const { data, nodes } = index
  const keys = new Set(progress)
  const missing = new Map<string, PersistentGate[]>()
  const earlier = new Map<string, { question: string; choices: string[]; school?: boolean }[]>()
  const excluded = new Set<string>()
  const full = countOrbs(progress) === MAX_ORBS
  const reqs = full ? { ...data.saveRequirements, ...data.fullOrbRequirements } : data.saveRequirements
  for (const [id, gates] of Object.entries(reqs ?? {})) {
    missing.set(
      id,
      gates.filter((g): g is PersistentGate => {
        const { key, accepts } = guard(g)
        if (g.kind === 'history') {
          const inherited = g.school ? school[key] : undefined
          if (inherited !== undefined) {
            if (!accepts.includes(inherited)) excluded.add(id)
            return false
          }
          const choices = accepts.filter((c) => c !== null)
          if (choices.length) {
            const list = earlier.get(id) ?? []
            list.push({ question: key, choices, school: g.school })
            earlier.set(id, list)
          }
          return false
        }
        return !accepts.includes(key === 'orbs' ? String(countOrbs(progress)) : keys.has(key) ? 'yes' : null)
      }),
    )
  }
  const unlock = nodes.get(data.roots.after)?.gates ?? []
  const done = unlock.filter((g) => g.kind === 'clear' && keys.has(plannerClearKey(g.flag))).length
  return { missing, earlier, excluded, locked: done < unlock.length ? done : undefined }
}

export function wishForFuko(index: PlannerIndex, progress: readonly string[]) {
  const { data, targets } = index
  const { spend } = data
  if (progress.includes(plannerClearKey(spend.flag))) return
  if (spend.enables.some((flag) => !progress.includes(plannerClearKey(flag))))
    return targets.get(data.clears[spend.flag])
}

// An answer can rule out the goal, but must still admit a single run
// through the resume point, including the transferred School Life answers.
function canRecordHistoryImpl(
  index: PlannerIndex,
  search: SearchFn,
  schoolRun: SchoolRunFn,
  gate: HistoryGate,
  answer: string | null,
  start: string | undefined,
  progress: readonly string[],
  history: RunHistory = {},
  workspace?: Workspace,
  witness?: (visit: Visit) => void,
) {
  const { data, sectionOf } = index
  const school = gate.school ? { ...history.school, [gate.key]: answer } : history.school
  const current = gate.school ? history.current : { ...history.current, [gate.key]: answer }
  const after = start && sectionOf(start) === sectionOf(data.roots.after)
  if (gate.school && !after) return schoolRun(school!, {})
  if (!start) return false
  return (
    search(start, progress, { school }, false, {
      forbidden: absences(index, current),
      workspace,
      witness,
      resumeRoutes: [recordedGates(current ?? {})],
      join: (entry) => !after || schoolRun(entry.school, entry.evidence),
    }).status === 'reachable'
  )
}

// Infer only facts forced by the prefix, never by the desired outcome.
// Keep inferred answers local so changing the start cannot carry them over.
function resolveImpl(
  index: PlannerIndex,
  search: SearchFn,
  schoolRun: SchoolRunFn,
  target: string,
  progress: readonly string[],
  history: RunHistory,
  replay: boolean,
  feasibilityOnly: boolean,
) {
  const { data } = index
  const workspace = new Map<string, ReturnType<typeof prepare>>()
  const inferred: NonNullable<Plan['inferred']> = []
  for (;;) {
    const result = search(target, progress, history, replay, { workspace, feasibilityOnly })
    if (inferred.length && !feasibilityOnly && result.status !== 'unavailable') result.inferred = inferred
    if (!history.start || result.status !== 'blocked' || !result.missing.every((g) => g.kind === 'history'))
      return result
    let changed = false
    for (const gate of result.missing) {
      if (gate.kind !== 'history') continue
      const scope = gate.school ? 'school' : 'current'
      if (history[scope]?.[gate.key] !== undefined) continue
      let only: string | null | undefined
      for (const answer of [...(data.questions[gate.key] ?? [gate.key]), null]) {
        if (!canRecordHistoryImpl(index, search, schoolRun, gate, answer, history.start, progress, history, workspace))
          continue
        if (only !== undefined) {
          only = undefined
          break
        }
        only = answer
      }
      if (only === undefined) continue
      // A unique prefix can prove a choice without asking the player.
      // Keep that prerequisite visible separately from recorded answers.
      if (!gate.school && only !== null && data.questions[gate.key]) inferred.push([gate.key, only])
      history = { ...history, [scope]: { ...history[scope], [gate.key]: only } }
      changed = true
    }
    if (!changed) return result
  }
}

function recoveryQuestionsImpl(
  index: PlannerIndex,
  search: SearchFn,
  schoolRun: SchoolRunFn,
  plan: Plan,
  id: string,
  progress: string[],
  history: RunHistory,
  replay = false,
) {
  const { data, sitesOf } = index
  const workspace: Workspace = new Map()
  const witnesses = new Map<string, Set<string | null>>()
  const historyOnly = plan.missing.filter((g) => g.kind === 'history')
  function remember(first: Visit) {
    const answers = new Map<string, string>()
    const visited = new Set<string>()
    for (let visit: Visit | undefined = first; visit; visit = visit.next) {
      visited.add(visit.node.id)
      if (!visit.next) break
      for (const op of updates(visit.node)) if (op.kind !== 'award') answers.set(op.key, op.value)
    }
    for (const gate of historyOnly) {
      if (gate.school || (!answers.has(gate.key) && sitesOf(gate.key).some((site) => visited.has(site)))) continue
      const values = witnesses.get(gate.key) ?? new Set()
      values.add(answers.get(gate.key) ?? null)
      witnesses.set(gate.key, values)
    }
  }
  return historyOnly.length !== plan.missing.length
    ? []
    : historyOnly.map((gate) => {
        const { key, school, accepts } = gate
        const scope: 'school' | 'current' = school ? 'school' : 'current'
        function record(answer: string | null) {
          if (!school && witnesses.get(key)?.has(answer)) return true
          return canRecordHistoryImpl(
            index,
            search,
            schoolRun,
            gate,
            answer,
            history.start,
            progress,
            history,
            workspace,
            school ? undefined : remember,
          )
        }
        const options = (data.questions[key] ?? [key]).filter(record)
        const possible = (answer: string | null) => {
          const trial = search(
            id,
            progress,
            {
              ...history,
              [scope]: { ...history[scope], [key]: answer },
            },
            replay,
            { workspace, feasibilityOnly: true },
          )
          return trial.status !== 'unavailable' && trial.missing.every((g) => g.kind === 'history')
        }
        const skip = record(null)
        const required =
          !options.some((opt) => !accepts.includes(opt) && possible(opt)) &&
          (!skip || accepts.includes(null) || !possible(null))
        return {
          key,
          scope,
          options,
          skip,
          required,
          accepts: accepts.filter((answer) => (answer === null ? skip : options.includes(answer))),
        }
      })
}

// Keep the longest compatible prefix of the recorded run. Removing later
// answers first also handles mutually exclusive paths through a guard.
function rewindImpl(
  index: PlannerIndex,
  search: SearchFn,
  target: string,
  progress: readonly string[],
  history: RunHistory,
  replay = false,
) {
  const {
    data,
    nodes,
    aliases,
    order,
    ancestorsOf,
    activeSites,
    activeSite,
    siteChoice,
    dominates,
    sectionOf,
    branchHistory,
  } = index
  const trial = { start: history.start, current: { ...history.current }, school: { ...history.school } }
  const prefix = ancestorsOf(history.start ?? target)
  for (const scope of ['current', 'school'] as const) {
    const keys = Object.keys(trial[scope]).filter((key) => order.has(key))
    const occurrences = new Map(keys.map((key) => [key, activeSites(key, prefix)]))
    const rank = (key: string) => Math.max(...occurrences.get(key)!.map((site) => order.get(site)!))
    const ancestors = new Map<string, Set<string>>()
    function precedes(a: string, b: string) {
      return occurrences.get(b)!.some((site) => {
        if (!ancestors.has(site)) ancestors.set(site, ancestorsOf(site))
        return occurrences.get(a)!.some((from) => ancestors.get(site)!.has(from))
      })
    }
    keys.sort((a, b) => rank(b) - rank(a))
    while (keys.length) {
      // Only move a concrete choice ahead of independent absences.
      const idx = keys.findIndex(
        (key, i) =>
          trial[scope][key] !== null &&
          keys.slice(0, i).every((other) => !precedes(key, other) && !precedes(other, key)),
      )
      const [key] = keys.splice(Math.max(idx, 0), 1)
      delete trial[scope][key]
      if (search(target, progress, trial, replay, { feasibilityOnly: true }).status === 'unavailable') continue
      const accepts = [...(data.questions[key] ?? [key]), null].filter(
        (answer) =>
          search(target, progress, { ...trial, [scope]: { ...trial[scope], [key]: answer } }, replay, {
            feasibilityOnly: true,
          }).status !== 'unavailable',
      )
      if (!accepts.length) return
      const conflict: HistoryGate & { before?: string[] } = {
        kind: 'history' as const,
        key,
        school: scope === 'school',
        accepts,
      }
      if (history[scope]?.[key] !== null || !data.questions[key] || accepts.includes(null)) return conflict

      // Walk back to a fork the player actually encountered. Both arms
      // may reach the resume point, but only one leads to the missed menu.
      const stop = scope === 'school' ? data.clears[data.schoolClear] : history.start
      if (!stop) return conflict
      const root = sectionOf(stop) === sectionOf(data.roots.after) ? data.roots.after : data.roots.school
      const upstream = ancestorsOf(activeSite(key, stop))
      for (const site of upstream) {
        const node = nodes.get(site)!
        const paths: [string, string][] = []
        if (site === key || !node.edges.some((edge) => !upstream.has(edge.to))) continue
        if (node.menu) {
          if (!dominates(root, site, stop)) continue
          for (const pair of aliases.get(site) ?? []) if (upstream.has(pair[1])) paths.push(pair)
        } else {
          // A later condition can test a choice whose arms already rejoined.
          for (const edge of node.edges) {
            if (!upstream.has(edge.to)) continue
            for (const gate of branchHistory(edge)) {
              if (gate.school || gate.accepts.includes(null) || !data.questions[gate.key]) continue
              const menu = activeSite(gate.key, site)
              for (const value of gate.accepts) if (value !== null) paths.push([value, siteChoice(menu, value)])
            }
          }
        }
        const enabled = paths.filter(([value, choice]) => {
          const parent = nodes.get(choice)!.pick![0]
          return accepts.some(
            (answer) =>
              search(
                target,
                progress,
                {
                  ...trial,
                  [scope]: { ...trial[scope], [parent]: value, [key]: answer },
                },
                replay,
                { feasibilityOnly: true },
              ).status !== 'unavailable',
          )
        })
        if (enabled.length) return { ...conflict, before: enabled.map(([, choice]) => choice) }
      }
      return conflict
    }
  }
}

export function createQueryHandlers(index: PlannerIndex, search: SearchFn, schoolRun: SchoolRunFn) {
  function requirements(progress: string[], school: History = {}) {
    return computeRequirements(index, progress, school)
  }

  function plan(targetId: string, progress: readonly string[], history: RunHistory = {}, replay = false): Plan {
    return resolveImpl(index, search, schoolRun, targetId, progress, history, replay, false)
  }

  // Feasibility queries omit checklist and overlay construction.
  function resume(target: string, progress: string[], history: RunHistory): Pick<Plan, 'status' | 'missing'> {
    return resolveImpl(index, search, schoolRun, target, progress, history, false, true)
  }

  function canRecordHistory(
    gate: HistoryGate,
    answer: string | null,
    start: string | undefined,
    progress: readonly string[],
    history: RunHistory = {},
    workspace?: Workspace,
    witness?: (visit: Visit) => void,
  ) {
    return canRecordHistoryImpl(index, search, schoolRun, gate, answer, start, progress, history, workspace, witness)
  }

  function canSkipHistory(
    gate: HistoryGate,
    start: string | undefined,
    progress: readonly string[],
    history?: RunHistory,
  ) {
    return canRecordHistoryImpl(index, search, schoolRun, gate, null, start, progress, history)
  }

  function recoveryQuestions(planResult: Plan, id: string, progress: string[], history: RunHistory, replay = false) {
    return recoveryQuestionsImpl(index, search, schoolRun, planResult, id, progress, history, replay)
  }

  function rewind(target: string, progress: readonly string[], history: RunHistory, replay = false) {
    return rewindImpl(index, search, target, progress, history, replay)
  }

  function wishForFukoForIndex(progress: readonly string[]) {
    return wishForFuko(index, progress)
  }

  return {
    requirements,
    plan,
    resume,
    canRecordHistory,
    canSkipHistory,
    recoveryQuestions,
    rewind,
    wishForFuko: wishForFukoForIndex,
  }
}
