import type { ProgressRequirement } from './progress.ts'

export type RetryRule = {
  kind: 'retry' | 'conditional-retry'
  text: string
}
type GuideJump = {
  kind: 'transition' | 'retry' | 'menuReturn'
  line?: number
  clickLine?: number
  internal?: boolean
}
export type NodeRef = { kind: 'node'; sectionId: string; nodeId: string }
export type ChoiceRef = { sectionId: string; nodeId: string }
export type ConditionBasis = 'counter' | 'aggregate' | 'routeState' | 'sourceGuard' | 'retired'
export type ConditionFormula =
  | { kind: 'picked'; ref: ChoiceRef }
  | { kind: 'observed'; ref: ChoiceRef }
  | { kind: 'flag'; flag: number }
  | { kind: 'orbs'; minimum: number }
  | { kind: 'orbs'; maximum: number }
  | { kind: 'orbs'; exact: number }
  | { kind: 'not'; expr: ConditionFormula }
  | { kind: 'all'; clauseId?: string; routes?: string[]; items: ConditionFormula[] }
  | { kind: 'any'; clauseId?: string; routes?: string[]; items: ConditionFormula[]; contextChoice?: string }
  | { kind: 'atLeast'; minimum: number; items: ConditionFormula[] }
export type CommentSelectRef = NodeRef | { kind: 'route'; routeId: string; effect: 'enter' }
export type CommentSelectSegment =
  | { kind: 'text'; text: string }
  | {
      kind: 'ref'
      text: string
      ref: NodeRef | { kind: 'route'; routeId: string }
    }
export type GuidanceRule = {
  kind: 'require' | 'exclude' | 'case' | 'checklist' | 'outcome'
  date?: string
  segments: CommentSelectSegment[]
}
export type RouteGuidance = {
  rules?: GuidanceRule[]
  retry?: RetryRule
  aside?: CommentSelectSegment[]
  summary?: CommentSelectSegment[]
  select?: CommentSelectSegment[]
  caution?: CommentSelectSegment[]
}
export type ShrinkingQuiz = {
  menus: [string, string, string]
  winningChoices: [string, string, string]
  wrongChoices: [string, string]
  goodEnding: string
  badEnding: string
}
export type RouteEffect = 'enter' | 'exit' | 'untrigger'

export type RouteDeadline = {
  kind: 'lastChance' | 'hasLaterChance'
  choiceId: string
  followUpId?: string
  route: string
  when?: ConditionFormula
  laterMenu?: ChoiceRef
  lockoutBranch?: ChoiceRef
}

export type EndingExclusion = {
  choiceId?: string
  excludedTargets: ChoiceRef[]
  reachableTargets: ChoiceRef[]
  route?: string
  when?: ConditionFormula
}

export type NodeIndexEntry = Pick<GraphNode, 'text' | 'endingMeta'> & {
  sectionId: string
}

export type GraphNode = {
  endingMeta?: { safeTag: string; guideNote: string; guideNoteSegments?: CommentSelectSegment[] }
  /** Physical Steam menu that omits this option and shares the original guide card. */
  returnsToReducedMenu?: string
  derivedRules?: GuidanceRule[]
  conditionBasis?: 'counter' | 'aggregate' | 'routeState' | 'sourceGuard' | 'retired'
  sourceKind?: 'ui_source_ending' | 'ui_condition_source' | 'ui_source_event'
  optionStyle?: 'event' | 'orb'
  visibility?: 'visible' | 'hidden'
  id: string
  kind: string
  text: string
  endingKind?: 'good' | 'true' | 'bad' | 'ending'
  progressRequirement?: ProgressRequirement
  dateRole?: string
  boardId?: string
  asideNotes?: string[]
  asideChoiceIds?: (string | undefined)[]
  asideNoteSegments?: (CommentSelectSegment[] | undefined)[]
  routeBadges: { side: string; key: string; label: string; effect: RouteEffect }[]
  routeDeadlines?: RouteDeadline[]
  endingExclusions?: EndingExclusion[]
  jumps: (GuideJump & { target: { sectionId: string; nodeId: string }; retry?: RetryRule })[]
  conditionFormula?: ConditionFormula
  conditionRef?: { sectionId: string; nodeId: string }
  formulaRef?: ChoiceRef
  choiceRef?: ChoiceRef
  skipBadge?: 'ui_includes_skipped' | 'ui_untrigger'
  includesSkipped?: boolean
  skippedOnly?: true
  terminal?: boolean
  comment?: {
    title: string
    summary: string
    summarySegments?: CommentSelectSegment[]
    caution: string
    cautionSegments?: CommentSelectSegment[]
    selectSegments: CommentSelectSegment[]
    events: boolean[]
    eventNote: string
    eventNoteSegments?: CommentSelectSegment[]
    optionGroups: {
      choices: { text: string; style: string; ref?: ChoiceRef }[]
      events: boolean[]
      eventNote: string
      eventNoteSegments?: CommentSelectSegment[]
    }[]
  }
}

export type Edge = {
  id: string
  from: string
  to: string
  source: string
}
export type Section = {
  liveMenuIds?: string[]
  visibleScriptNoteIds?: string[]
  externalLabels?: Record<string, NodeIndexEntry>
  sectionId: string
  route: string
  title: string
  subtitle: string
  nodes: GraphNode[]
  edges: Edge[]
  subgraphs: { boardId: string; label?: string; members: string[] }[]
}

export type OptionEventLinks = Record<'64HIT' | 'Spell' | 'Storage' | 'FakeGF' | 'Master' | 'Graduation', ChoiceRef>
export type EventRole =
  | { event: '64HIT' | 'Baseball' | 'Master' | 'Graduation'; role: 'required' }
  | { event: 'Baseball' | 'Master'; role: 'requiredIfVisited' }
  | { event: 'Graduation' | '64HIT'; role: 'alternative'; bypass: ChoiceRef }

// Stored graph nodes refer to text in the matching section locale.
export type NeutralComment = {
  titleId?: string
  summaryId?: string
  cautionId?: string
  eventNoteId?: string
  selectId?: string
  selectRefs?: CommentSelectRef[]
  events?: boolean[]
  optionGroups: {
    choices: { style: '+' | '-'; choiceRef?: ChoiceRef; textId?: string }[]
    events: boolean[]
    graduationGuest?: 'schoolTransfer' | 'tomoyo' | 'twins' | 'meiAndMisae' | 'misae' | 'koukoSchool' | 'koukoStory'
    eventRoles?: EventRole[]
    participants?: (
      | 'akio'
      | 'fuko'
      | 'koumura'
      | 'kyou'
      | 'misae'
      | 'nagisa'
      | 'ryou'
      | 'tomoyo'
      | 'yoshino'
      | 'yukine'
    )[]
    spellScene?: 'spell' | 'storage' | 'both'
    appearances?: ('64HIT' | 'Spell' | 'FakeGF' | 'Graduation')[]
    sistersScene?: 'standard' | 'special'
    /** Only the manual's example has a handwritten label. */
    eventNoteId?: string
  }[]
}
export type NeutralNode = Omit<
  GraphNode,
  | 'endingMeta'
  | 'derivedRules'
  | 'text'
  | 'asideNotes'
  | 'asideChoiceIds'
  | 'asideNoteSegments'
  | 'routeBadges'
  | 'comment'
  | 'skipBadge'
  | 'jumps'
> & {
  textId: string
  searchRooms?: string[]
  retryAfter?: string[]
  jumps: (GuideJump & { target: { sectionId: string; nodeId: string } })[]
  endingMeta?: { safeTagId: string }
  conditionMatch?: { kind: 'stage'; matched: string } | { kind: 'inverted' }
  scriptPoints?: {
    scene: string
    line: number
    branch?: boolean
    predicate?: { scene: string; line: number; taken: boolean }
    scope?: { scene: string; line: number; taken: boolean }
  }[]
  routeBadges: { side: string; effect: RouteEffect; key: string }[]
  asideNoteIds: string[]
  asideRefs?: CommentSelectRef[]
  comment?: NeutralComment
  targetRule?:
    | { kind: 'skills'; condition: string; referenceRoomAfter: ChoiceRef; exclude?: string[] }
    | { kind: 'choices'; groups: string[][]; clear?: number; exactlyOne?: [string, string]; exclude?: string[] }
  shrinkingQuiz?: ShrinkingQuiz
}
export type NeutralSection = Omit<Section, 'title' | 'nodes' | 'subgraphs'> & {
  clearAwards?: { cardId: string; flag: number; scene: string; line: number }[]
  lightOutcomes?: { cardId: string }[]
  schemaVersion: number
  nodes: NeutralNode[]
  subgraphs: { boardId: string; members: string[]; labelId: string }[]
}

export type Manifest = {
  schemaVersion?: number
  build?: {
    appId: string
    buildId: string
    sourceLocale: string
    japaneseSource?: string
    englishSource?: string
    note?: string
    coverage?: Record<string, unknown>
  }
  routes: {
    id: string
    label?: string
    labelId?: string
    sections: { sectionId: string; title?: string }[]
  }[]
  assets?: {
    eventMarks?: string[]
    optionLinks?: OptionEventLinks
  }
  counts?: Record<string, number>
}
