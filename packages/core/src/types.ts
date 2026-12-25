import type { ProgressRequirement } from './progress.ts'

export type RetryRule = {
  kind: 'retry' | 'conditional-retry'
  text: string
}
export type NeutralRetryRule = {
  kind: 'retry' | 'conditional-retry'
  textId: string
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
export type CommentRule = {
  kind: 'require' | 'exclude' | 'case' | 'checklist' | 'outcome'
  date?: string
  textId: string
}
export type ShrinkingQuiz = {
  menus: [string, string, string]
  winningChoices: [string, string, string]
  wrongChoices: [string, string]
  goodEnding: string
  badEnding: string
}
export type RouteEffect = 'enter' | 'exit' | 'untrigger'

export type NodeIndexEntry = Pick<GraphNode, 'text' | 'endingMeta'> & {
  sectionId: string
}

export type GraphNode = {
  endingMeta?: { safeTag: string; guideNote: string; guideNoteSegments?: CommentSelectSegment[] }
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
  asideNoteSegments?: (CommentSelectSegment[] | undefined)[]
  routeBadges: { side: string; key: string; label: string; effect: RouteEffect }[]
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
    rules?: (Omit<CommentRule, 'textId'> & { segments: CommentSelectSegment[] })[]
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
  externalLabels?: Record<string, NodeIndexEntry>
  sectionId: string
  route: string
  title: string
  subtitle: string
  nodes: GraphNode[]
  edges: Edge[]
  subgraphs: { boardId: string; label?: string; members: string[] }[]
}

export type EventMarkKey =
  | '64HIT'
  | 'Spell'
  | 'Basketball'
  | 'FakeGF'
  | 'Master'
  | 'Impression'
  | 'Baseball'
  | 'Graduation'

export type EventCharacterKey =
  | 'tomoyo'
  | 'nagisa'
  | 'akio'
  | 'misae'
  | 'fuko'
  | 'yukine'
  | 'yoshino'
  | 'ryou'
  | 'kyou'
  | 'koumura'
  | 'kouko'
  | 'mei'

export type GraduationAttendanceKey = 'tomoyo' | 'twins' | 'meiAndMisae' | 'misae' | 'koukoSchool' | 'koukoStory'

export type OptionGroupEventClaim =
  | {
      kind: 'participates'
      event: EventMarkKey
      character?: EventCharacterKey
      attendance?: GraduationAttendanceKey
      mode: 'guaranteed' | 'conditional'
      role?: 'candidate' | 'adds8Hits' | 'startsEvent' | 'changesEvent' | 'unlocksChoice' | 'sceneA' | 'sceneB'
      eventRefs?: ChoiceRef[]
      conditionRef?: ChoiceRef
      conditionMenuRef?: ChoiceRef
      conditionDate?: string
      unlockMenuRef?: ChoiceRef
      unlockChoiceRef?: ChoiceRef
      followUpRef?: ChoiceRef
      routeExitIds?: string[]
      blockedByRef?: ChoiceRef
    }
  | {
      kind: 'necessity'
      event: EventMarkKey
      scope: 'always' | 'ifMenuVisited'
      prereqRef?: ChoiceRef
      prereqDate?: string
      prereqRouteExitIds?: string[]
      choiceRef?: ChoiceRef
      choiceDate?: string
      outcomeRef?: ChoiceRef
      blockedByRef?: ChoiceRef
      eventRef?: ChoiceRef
      role?: 'enter' | 'continue' | 'trigger' | 'startsEvent' | 'rejoin'
    }
  | {
      kind: 'bypass'
      event: EventMarkKey
      role: 'redundant' | 'alternative'
      bypassRef: ChoiceRef
      bypassMenuRef?: ChoiceRef
      bypassDate?: string
      preferred?: boolean
      attendance?: GraduationAttendanceKey
      keepChoiceRef?: ChoiceRef
      keepOutcomeRef?: ChoiceRef
      eventRef?: ChoiceRef
    }
  | {
      kind: 'priority'
      event: EventMarkKey
      higher: EventCharacterKey
      lower: EventCharacterKey
      lowerAlt?: EventCharacterKey
      conditionRef: ChoiceRef
      conditionDate?: string
      secondConditionRef?: ChoiceRef
      secondConditionDate?: string
      detailRef?: ChoiceRef
      defaultRef?: ChoiceRef
      skippedRef?: ChoiceRef
      eventRef?: ChoiceRef
    }
  | {
      kind: 'excludes'
      event: EventMarkKey
      character: EventCharacterKey
      eventRef?: ChoiceRef
    }

// Stored graph nodes refer to text in the matching section locale.
export type NeutralComment = {
  titleId?: string
  summaryId: string
  cautionId?: string
  eventNoteId?: string
  selectId?: string
  rules?: CommentRule[]
  selectRefs?: CommentSelectRef[]
  events?: boolean[]
  optionGroups: {
    choices: { style: '+' | '-'; choiceRef?: ChoiceRef; textId?: string }[]
    events: boolean[]
    eventNoteId?: string
    eventClaims?: OptionGroupEventClaim[]
  }[]
}
export type NeutralNode = Omit<
  GraphNode,
  'endingMeta' | 'text' | 'asideNotes' | 'asideNoteSegments' | 'routeBadges' | 'comment' | 'skipBadge' | 'jumps'
> & {
  textId: string
  jumps: (GuideJump & { target: { sectionId: string; nodeId: string }; retry?: NeutralRetryRule })[]
  endingMeta?: { safeTagId: string; guideNoteId: string; guideNoteRefs?: CommentSelectRef[] }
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
    | { kind: 'skills'; condition: string; exclude?: string[] }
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
  }
  counts?: Record<string, number>
}
