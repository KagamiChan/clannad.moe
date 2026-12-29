import type { ProgressRequirement } from './progress.ts'
import type { ConditionBasis } from './types.ts'

export type { ConditionBasis }
export type BypassStatus = boolean | 'unknown'
type TargetKind = 'good' | 'true' | 'bad' | 'ending' | 'orb' | 'event' | 'achievement'
export type PlannerTarget = {
  id: string
  kind: TargetKind
  flag?: number
  eventKey?: string
  eventMark?: string
  routes?: Gate[][]
}

export type PersistentGate =
  | { kind: 'progress'; requirement: ProgressRequirement; matches: boolean }
  | { kind: 'clear'; flag: number; matches: boolean }

export type HistoryGate = {
  kind: 'history'
  key: string
  accepts: (string | null)[]
  school?: boolean
}

export type Gate = PersistentGate | HistoryGate
export type PlannerEdge = {
  to: string
  gates?: Gate[]
  basis?: ConditionBasis
  modeled?: true
  unresolved?: boolean
  prior?: boolean
}
export type PlannerNode = {
  id: string
  section: number
  edges: PlannerEdge[]
  sideTarget?: true
  menu?: true
  returnsToReducedMenu?: true
  routeEffects?: string
  pick?: [menu: string, value: string]
  seen?: true
  date?: true
  hidden?: true
  gates?: Gate[]
  award?: { flag: number; orbs: number }
}
type PlannerPreferences = { preferred: string[]; explore: string[] }
export type PlannerData = PlannerGraph & {
  endingSummaries: EndingSummaryProjection[]
  completionKeys: Record<string, string[]>
  campaignPolicy: {
    schoolOrder: number[]
    afterOrbOrder: number[]
    refresh: string
    wish: string
    trueEnd: string
    completionKey: string
  }
  preferences: PlannerPreferences
  saveDates: Record<string, string>
  savePoints: SavePoint[]
  saveRequirements: Record<string, Gate[]>
  saveChoices: Record<string, { pick: [string, string]; order: number }>
}
export type EndingSummaryKind = 'good' | 'true' | 'bad' | 'ending' | 'wish'

export type EndingSummaryGate =
  | { kind: 'choice'; menuId: string; choiceIds: (string | null)[]; school?: boolean }
  | { kind: 'observed'; nodeId: string; present: boolean; school?: boolean }
  | { kind: 'orbs'; minimum?: number; maximum?: number; exact?: number; matches: boolean }
  | { kind: 'clear'; flag: number; targetIds: string[]; matches: boolean }

export type EndingSummaryAward = {
  cardId: string
  flag: number
  orbs: number
  spend?: boolean
  firstClearOnly?: boolean
  conditional?: boolean
  requiredEnding?: string
  via?: [from: string, to: string][]
}

export type EndingSummaryConditionCard = {
  /** Zero-based alternative index. Omitted for conditions shared by every path. */
  alternative?: number
  cardId: string
  branchId: string
}

export type EndingSummaryProjection = {
  id: string
  sectionId: string
  endingKind: EndingSummaryKind
  gates: EndingSummaryGate[]
  alternatives?: EndingSummaryGate[][]
  conditionCards: EndingSummaryConditionCard[]
  awards: EndingSummaryAward[]
  repeatOnlyFlag?: number
  replayBranchFlag?: number
}

export type PlannerGraph = {
  preferences?: Pick<PlannerPreferences, 'preferred'>
  transfers?: { keys: string[]; runs: HistoryGate[][] }
  savePoints?: SavePoint[]
  forks?: Record<string, Record<string, ForkAlternative[]>>
  fullOrbRequirements?: Record<string, Gate[]>
  saveRequirements?: Record<string, Gate[]>
  endingSummaries?: EndingSummaryProjection[]
  sections: string[]
  roots: { school: string; after: string }
  nodes: PlannerNode[]
  targets: PlannerTarget[]
  questions: Record<string, string[]>
  schoolClear: number
  replayClear: number
  spend: { flag: number; enables: number[] }
  clears: Record<number, string>
  clearTargets?: Record<number, string[]>
}

export type PathOverlay = {
  nodes: ReadonlySet<string>
  edges: ReadonlySet<string>
  critical: ReadonlySet<string>
  free: ReadonlySet<string>
  traps: ReadonlySet<string>
  trapEdges: ReadonlySet<string>
}

export type ForkAlternative = { choice: string; targets: string[]; conditional?: string[] }

// Local decision DAG. Terminals 0/1 reject/accept. Each test can only
// refer to earlier rows, so one evaluation serves all destinations.
export type SaveTest = { gate: Gate; yes: number; no: number }

export type SavePoint = {
  tests: SaveTest[]
  menu: string
  section: string
  scope: 'cross-route' | 'in-route'
  replay?: boolean
  arms: { choice: string; targets: string[]; paths: Record<string, SavePath> }[]
}

export type SavePath = {
  root: number
  section: string
  individual: boolean
  example?: string[]
  prior: string[]
  // Each inner list is a conjunction in addition to prior. Any one list suffices.
  alternatives: string[][]
  outcome: string[]
  implied: string[]
  followUp: boolean
}
