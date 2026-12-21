import type { ProgressRequirement } from './progress.ts'

export type GuideJump = {
  kind: 'transition' | 'retry' | 'menuReturn'
  line?: number
  clickLine?: number
  internal?: boolean
}
export type NodeRef = { kind: 'node'; sectionId: string; nodeId: string }
export type ChoiceRef = { sectionId: string; nodeId: string }
export type ConditionFormula =
  | { kind: 'picked'; ref: ChoiceRef }
  | { kind: 'observed'; ref: ChoiceRef }
  | { kind: 'not'; expr: ConditionFormula }
  | { kind: 'all'; clauseId?: string; routes?: string[]; items: ConditionFormula[] }
  | { kind: 'any'; clauseId?: string; routes?: string[]; items: ConditionFormula[]; contextChoice?: string }
export type CommentSelectRef =
  | { kind: 'node'; sectionId: string; nodeId: string; color: 'red' | 'blue' }
  | { kind: 'route'; routeId: string; effect: 'enter'; color: 'red' | 'blue' }
export type CommentSelectSegment =
  | { kind: 'text'; text: string }
  | {
      kind: 'ref'
      color: 'red' | 'blue'
      text: string
      spoiler?: true
      ref: { kind: 'node'; sectionId: string; nodeId: string } | { kind: 'route'; routeId: string }
    }
export type CommentRule = {
  kind: 'require' | 'exclude' | 'case' | 'checklist' | 'outcome'
  date?: string
  textId: string
}
export type RouteEffect = 'enter' | 'exit' | 'untrigger'

export type NodeIndexEntry = Pick<GraphNode, 'text' | 'spoiler' | 'endingMeta'> & {
  sectionId: string
  spoilerBadges?: string[]
}

export type GraphNode = {
  spoiler?: true
  endingMeta?: { safeTag: string; guideNote?: string; spoilerNote?: string }
  /** The next Steam menu omits this choice but shares the original guide card. */
  returnsToReducedMenu?: boolean
  formulaRules?: NonNullable<GraphNode['comment']>['rules']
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
  routeBadges: { side: string; key: string; label: string; spoiler?: true; effect: RouteEffect }[]
  jumps: (GuideJump & { target: { sectionId: string; nodeId: string } })[]
  conditionFormula?: ConditionFormula
  conditionRef?: { sectionId: string; nodeId: string }
  choiceRef?: ChoiceRef
  skipBadge?: 'ui_includes_skipped' | 'ui_untrigger'
  includesSkipped?: boolean
  skippedOnly?: true
  terminal?: boolean
  comment?: {
    title: string
    summary: string
    caution: string
    cautionSegments?: CommentSelectSegment[]
    selectSegments: CommentSelectSegment[]
    rules?: (Omit<CommentRule, 'textId'> & { segments: CommentSelectSegment[] })[]
    events: boolean[]
    eventNote: string
    eventNoteSegments?: CommentSelectSegment[]
    optionGroups: {
      choices: { text: string; spoiler?: true; style: string; ref?: ChoiceRef }[]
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
  externalLabels?: Record<string, NodeIndexEntry>
  sectionId: string
  route: string
  title: string
  subtitle: string
  nodes: GraphNode[]
  edges: Edge[]
  subgraphs: { boardId: string; label?: string; members: string[] }[]
}

// Stored graph nodes refer to text in the matching section locale.
export type NeutralComment = {
  titleId?: string
  summaryId: string
  cautionId: string
  eventNoteId: string
  selectId?: string
  rules?: CommentRule[]
  selectRefs?: CommentSelectRef[]
  events: boolean[]
  optionGroups: {
    choices: { style: '+' | '-'; choiceRef?: ChoiceRef; textId?: string }[]
    events: boolean[]
    eventNoteId: string
  }[]
}
export type NeutralNode = Omit<
  GraphNode,
  'endingMeta' | 'text' | 'asideNotes' | 'routeBadges' | 'comment' | 'skipBadge'
> & {
  textId: string
  endingMeta?: { safeTagId: string; guideNoteId: string } | { safeTagId: string; spoilerNoteId: string }
  stageRule?: { kind: 'reuse'; condition: string } | { kind: 'anyObserved'; nodes: string[] }
  conditionMatch?: { kind: 'stage'; matched: string } | { kind: 'inverted' }
  scriptPoints?: {
    scene: string
    line: number
    branch?: boolean
    predicate?: { scene: string; line: number; taken: boolean }
    scope?: { scene: string; line: number; taken: boolean }
  }[]
  routeBadges: { side: string; effect: RouteEffect; key: string; spoiler?: true }[]
  asideNoteIds: string[]
  comment?: NeutralComment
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
  }
  counts?: Record<string, number>
}
