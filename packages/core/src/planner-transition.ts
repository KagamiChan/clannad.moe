import type { Gate, PlannerNode, PlannerEdge } from './planner-types.ts'
import { MAX_ORBS, plannerClearKey } from './progress-keys.ts'

export type Value = string | null
export type History = Readonly<Record<string, Value>>
export const allCounts = Array.from({ length: MAX_ORBS + 1 }, (_, n) => n)
export const flagBit = (flag: number) => 1n << BigInt(flag)

export type Guard = { gate: Gate; key: string; accepts: Value[] }
const guards = new WeakMap<Gate, Guard>()
export function guard(gate: Gate): Guard {
  const cached = guards.get(gate)
  if (cached) return cached
  let result: Guard
  if (gate.kind === 'history') result = { gate, key: gate.key, accepts: gate.accepts }
  else if (gate.kind === 'clear')
    result = { gate, key: plannerClearKey(gate.flag), accepts: [gate.matches ? 'yes' : null] }
  else {
    const r = gate.requirement
    result =
      r.kind === 'event'
        ? { gate, key: r.key, accepts: [gate.matches ? 'yes' : null] }
        : {
            gate,
            key: 'orbs',
            accepts: allCounts
              .filter(
                (n) =>
                  ('exact' in r ? n === r.exact : 'minimum' in r ? n >= r.minimum : n <= r.maximum) === gate.matches,
              )
              .map(String),
          }
  }
  guards.set(gate, result)
  return result
}

// An award is a conditional counter substitution followed by a flag write.
// The counter reads the old flag, including when the shift is negative.
export type Update =
  | { kind: 'pick' | 'seen'; key: string; value: string }
  | { kind: 'award'; key: string; flag: number; value: 'yes'; counts: number[] }

const compiled = new WeakMap<PlannerNode, Update[]>()
export function updates(node: PlannerNode): Update[] {
  const cached = compiled.get(node)
  if (cached) return cached
  const result: Update[] = []
  if (node.pick) result.push({ kind: 'pick', key: node.pick[0], value: node.pick[1] })
  if (node.seen) result.push({ kind: 'seen', key: node.id, value: node.id })
  if (node.award) {
    const { flag, orbs } = node.award
    result.push({
      kind: 'award',
      key: plannerClearKey(flag),
      flag,
      value: 'yes',
      counts: allCounts.map((n) => Math.max(0, Math.min(MAX_ORBS, n + orbs))),
    })
  }
  compiled.set(node, result)
  return result
}

export type State = {
  current: History
  school: History
  orbs: number
  clears: bigint
  checked: bigint
  orbOptions: number[]
  // Each path keeps its own intersection of constraints on the resume state.
  evidence: Record<string, (string | null)[]>
}
export type Mode = 'strict' | 'history' | 'all'
export function initialState(orbs: number, clears: bigint, current: History = {}, school: History = {}): State {
  return { current, school, orbs, clears, checked: 0n, orbOptions: allCounts, evidence: {} }
}

export function forward(
  events: ReadonlySet<string>,
  read: (g: Extract<Gate, { kind: 'history' }>, s: State) => Value | undefined,
) {
  function permits(
    gates: readonly Gate[] | undefined,
    previous: State,
    missing: Gate[],
    mode: Mode,
  ): State | undefined {
    let state = previous
    for (const gate of gates ?? []) {
      const { accepts, key } = guard(gate)
      if (gate.kind === 'history') {
        const value = read(gate, state)
        if (value !== undefined) {
          if (!accepts.includes(value)) return
          continue
        }
        const name = (gate.school ? 's:' : 'r:') + key
        const prior = state.evidence[name]
        if (prior?.every((v) => accepts.includes(v))) continue
        if (mode === 'strict') return
        const possible = prior ? prior.filter((v) => accepts.includes(v)) : accepts
        if (!possible.length) return
        state = { ...state, evidence: { ...state.evidence, [name]: possible } }
        missing.push({ ...gate, accepts: possible })
      } else if (gate.kind === 'clear') {
        const bit = flagBit(gate.flag)
        if (!accepts.includes(state.clears & bit ? 'yes' : null)) {
          if (mode !== 'all' || state.checked & bit) return
          missing.push(gate)
          state = { ...state, clears: state.clears ^ bit }
        }
        if (mode === 'all') state = { ...state, checked: state.checked | bit }
      } else if (gate.requirement.kind === 'event') {
        // An event is immutable throughout a suffix, even in a relaxed plan.
        if (mode === 'all') {
          const name = 'e:' + key
          const prior = state.evidence[name]
          if (prior) {
            if (!accepts.includes(prior[0])) return
            continue
          }
          state = { ...state, evidence: { ...state.evidence, [name]: accepts } }
        }
        if (!accepts.includes(events.has(key) ? 'yes' : null)) {
          if (mode !== 'all') return
          missing.push(gate)
        }
      } else if (mode === 'all') {
        const orbOptions = state.orbOptions.map((n) => (accepts.includes(String(n)) ? n : -1))
        if (orbOptions.every((n) => n === -1)) return
        state = { ...state, orbOptions }
      } else if (!accepts.includes(String(state.orbs))) return
    }
    return state
  }

  function enter(node: PlannerNode, previous: State, missing: Gate[], mode: Mode, live?: (key: string) => boolean) {
    let state = permits(node.gates, previous, missing, mode)
    if (!state) return
    for (const op of updates(node)) {
      if (op.kind === 'award') {
        const bit = flagBit(op.flag)
        if (!(state.clears & bit))
          state = {
            ...state,
            clears: state.clears | bit,
            orbs: op.counts[state.orbs],
            orbOptions: state.orbOptions.map((n) => (n < 0 ? n : op.counts[n])),
          }
        state = { ...state, checked: state.checked | bit }
      } else if (!live || live(op.key)) {
        state = { ...state, current: { ...state.current, [op.key]: op.value } }
      }
    }
    return state
  }

  // The source declaration identifies the action (pick or automatic).
  // Each outgoing declaration names its destination and post-state checks.
  function leave(edge: PlannerEdge, state: State, missing: Gate[], mode: Mode) {
    return permits(edge.gates, state, missing, mode)
  }
  return { enter, leave, permits }
}
