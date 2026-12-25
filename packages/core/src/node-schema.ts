import type { z } from 'zod'
import type { ChoiceRef, ConditionFormula, Edge } from './types.ts'

export function conditionFormulaSchema(zod: typeof z): z.ZodType<ConditionFormula> {
  const z = zod
  const id = z.string().min(1)
  const int = z.int().nonnegative()
  const ref = z.strictObject({ sectionId: id, nodeId: id })
  const formula: z.ZodType<ConditionFormula> = z.lazy(() =>
    z.discriminatedUnion('kind', [
      z.strictObject({ kind: z.enum(['picked', 'observed']), ref }),
      z.strictObject({ kind: z.literal('flag'), flag: int }),
      z
        .strictObject({
          kind: z.literal('orbs'),
          minimum: int.optional(),
          maximum: int.optional(),
          exact: int.optional(),
        })
        .refine(
          (o) =>
            Number(o.minimum !== undefined) + Number(o.maximum !== undefined) + Number(o.exact !== undefined) === 1,
          'Expected exactly one orb bound',
        ),
      z.strictObject({ kind: z.literal('not'), expr: formula }),
      z.strictObject({
        kind: z.literal('all'),
        clauseId: id.optional(),
        routes: z.array(id).optional(),
        items: z.array(formula).min(1),
      }),
      z
        .strictObject({
          kind: z.literal('any'),
          clauseId: id.optional(),
          routes: z.array(id).optional(),
          items: z.array(formula).min(1),
          contextChoice: id.optional(),
        })
        .refine(
          (group) =>
            !group.contextChoice ||
            group.items.some((item) => item.kind === 'picked' && item.ref.nodeId === group.contextChoice),
          'Context choice must be a direct alternative',
        ),
      z
        .strictObject({
          kind: z.literal('atLeast'),
          minimum: int.min(1),
          items: z.array(formula).min(1),
        })
        .refine((group) => group.minimum <= group.items.length, 'Minimum exceeds item count'),
    ]),
  ) as unknown as z.ZodType<ConditionFormula>
  return formula
}

// Only validation tools instantiate the schemas. The drawer needs the classifier alone.
export function nodeSchemas(zod: typeof z, options?: { commentRulesAllowlist?: Readonly<Record<string, number>> }) {
  const z = zod
  const commentRulesAllowlist = options?.commentRulesAllowlist
  const id = z.string().min(1)
  const int = z.int().nonnegative()
  const ref = z.strictObject({ sectionId: id, nodeId: id })
  const selectRef = z.discriminatedUnion('kind', [
    ref.extend({ kind: z.literal('node') }),
    z.strictObject({ kind: z.literal('route'), routeId: id, effect: z.literal('enter') }),
  ])
  const flags = z.array(z.boolean()).length(8)
  const eventMarkKey = z.enum([
    '64HIT',
    'Spell',
    'Basketball',
    'FakeGF',
    'Master',
    'Impression',
    'Baseball',
    'Graduation',
  ])
  const characterKey = z.enum([
    'tomoyo',
    'nagisa',
    'akio',
    'misae',
    'fuko',
    'yukine',
    'yoshino',
    'ryou',
    'kyou',
    'koumura',
    'kouko',
    'mei',
  ])
  const attendanceKey = z.enum(['tomoyo', 'twins', 'meiAndMisae', 'misae', 'koukoSchool', 'koukoStory'])
  const claimDate = z.string().regex(/^\d{1,2}\/\d{1,2}$/)
  const eventClaim = z.discriminatedUnion('kind', [
    z
      .strictObject({
        kind: z.literal('participates'),
        event: eventMarkKey,
        character: characterKey.optional(),
        attendance: attendanceKey.optional(),
        mode: z.enum(['guaranteed', 'conditional']),
        role: z
          .enum(['candidate', 'adds8Hits', 'startsEvent', 'changesEvent', 'unlocksChoice', 'sceneA', 'sceneB'])
          .optional(),
        eventRefs: z.array(ref).min(1).optional(),
        conditionRef: ref.optional(),
        conditionMenuRef: ref.optional(),
        conditionDate: claimDate.optional(),
        unlockMenuRef: ref.optional(),
        unlockChoiceRef: ref.optional(),
        followUpRef: ref.optional(),
        routeExitIds: z.array(id).min(1).optional(),
        blockedByRef: ref.optional(),
      })
      .refine(
        (claim) =>
          claim.event === 'Graduation'
            ? claim.attendance !== undefined && claim.character === undefined
            : claim.attendance === undefined && claim.character !== undefined,
        'Graduation participates claims must specify attendance; non-Graduation participates claims must specify character',
      ),
    z.strictObject({
      kind: z.literal('necessity'),
      event: eventMarkKey,
      scope: z.enum(['always', 'ifMenuVisited']),
      prereqRef: ref.optional(),
      prereqDate: claimDate.optional(),
      prereqRouteExitIds: z.array(id).min(1).optional(),
      choiceRef: ref.optional(),
      choiceDate: claimDate.optional(),
      outcomeRef: ref.optional(),
      blockedByRef: ref.optional(),
      eventRef: ref.optional(),
      role: z.enum(['enter', 'continue', 'trigger', 'startsEvent', 'rejoin']).optional(),
    }),
    z.strictObject({
      kind: z.literal('bypass'),
      event: eventMarkKey,
      role: z.enum(['redundant', 'alternative']),
      bypassRef: ref,
      bypassMenuRef: ref.optional(),
      bypassDate: claimDate.optional(),
      preferred: z.boolean().optional(),
      attendance: attendanceKey.optional(),
      keepChoiceRef: ref.optional(),
      keepOutcomeRef: ref.optional(),
      eventRef: ref.optional(),
    }),
    z.strictObject({
      kind: z.literal('priority'),
      event: eventMarkKey,
      higher: characterKey,
      lower: characterKey,
      lowerAlt: characterKey.optional(),
      conditionRef: ref,
      conditionDate: claimDate.optional(),
      secondConditionRef: ref.optional(),
      secondConditionDate: claimDate.optional(),
      detailRef: ref.optional(),
      defaultRef: ref.optional(),
      skippedRef: ref.optional(),
      eventRef: ref.optional(),
    }),
    z.strictObject({
      kind: z.literal('excludes'),
      event: eventMarkKey,
      character: characterKey,
      eventRef: ref.optional(),
    }),
  ])
  const comment = z.strictObject({
    titleId: id.optional(),
    summaryId: id,
    cautionId: id.optional(),
    eventNoteId: id.optional(),
    selectId: id.optional(),
    events: flags.optional(),
    selectRefs: z.array(selectRef).optional(),
    rules: z
      .array(
        z.strictObject({
          kind: z.enum(['require', 'exclude', 'case', 'checklist', 'outcome']),
          date: z
            .string()
            .regex(/^\d{1,2}\/\d{1,2}(?:–\d{1,2})?$/)
            .optional(),
          textId: id,
        }),
      )
      .min(1)
      .optional(),
    optionGroups: z.array(
      z.strictObject({
        choices: z.array(z.strictObject({ style: z.enum(['+', '-']), choiceRef: ref })).min(1),
        events: flags,
        eventNoteId: id.optional(),
        eventClaims: z.array(eventClaim).min(1).optional(),
      }),
    ),
  })
  const isDisplayableFormula = (expr: ConditionFormula): boolean => {
    switch (expr.kind) {
      case 'picked':
      case 'observed':
        return true
      case 'flag':
      case 'orbs':
        return false
      case 'not':
        return isDisplayableFormula(expr.expr)
      case 'all':
      case 'any':
      case 'atLeast':
        return expr.items.every(isDisplayableFormula)
    }
  }
  const formula = conditionFormulaSchema(z)
  const point = z.strictObject({ scene: id, line: int })
  const scope = point.extend({ taken: z.boolean() })
  const predicate = scope.extend({ disjunct: int.optional(), conjunct: int.optional() })
  const scriptPoint = point.extend({
    scope: predicate.optional(),
    predicate: predicate.optional(),
    additionalScope: z.array(predicate).optional(),
    stage: int.optional(),
    conjunct: int.optional(),
    ifConjuncts: z.array(int).optional(),
    branch: z.boolean().optional(),
  })
  const orbs = z.literal('orbs')
  const orbRequirement = z.union([
    z.strictObject({ kind: orbs, minimum: int }),
    z.strictObject({ kind: orbs, maximum: int }),
    z.strictObject({ kind: orbs, exact: int }),
  ])
  const eventRequirement = z.strictObject({ kind: z.literal('event'), key: id })
  const common = {
    id,
    textId: id,
    endingMeta: z
      .strictObject({ safeTagId: id, guideNoteId: id, guideNoteRefs: z.array(selectRef).min(1).optional() })
      .optional(),
    boardId: id.optional(),
    visibility: z.enum(['visible', 'hidden']).optional(),
    clicks: z.strictObject({ box: int, line: int }),
    asideNoteIds: z.array(id),
    asideRefs: z.array(selectRef).optional(),
    comment: comment.optional(),
    routeBadges: z.array(
      z.strictObject({
        side: z.enum(['left', 'right']),
        effect: z.enum(['enter', 'exit', 'untrigger']),
        key: id,
      }),
    ),
    jumps: z.array(
      z.discriminatedUnion('kind', [
        z.strictObject({
          kind: z.literal('retry'),
          target: ref,
          internal: z.boolean(),
          line: int.optional(),
          clickLine: int.optional(),
          retry: z
            .strictObject({
              kind: z.enum(['retry', 'conditional-retry']),
              textId: id,
            })
            .optional(),
        }),
        z.strictObject({
          kind: z.enum(['menuReturn', 'transition']),
          target: ref,
          internal: z.boolean(),
          line: int.optional(),
          clickLine: int.optional(),
        }),
      ]),
    ),
    targetRule: z
      .discriminatedUnion('kind', [
        z.strictObject({
          kind: z.literal('skills'),
          condition: id,
          exclude: z.array(id).min(1).optional(),
        }),
        z.strictObject({
          kind: z.literal('choices'),
          groups: z.array(z.array(id).min(1)).min(1),
          clear: int.optional(),
          exactlyOne: z.tuple([id, id]).optional(),
          exclude: z.array(id).min(1).optional(),
        }),
      ])
      .optional(),
    eventMark: id.optional(),
    eventTarget: z.literal(true).optional(),
    sideTarget: z.literal(true).optional(),
    scriptPoints: z.array(scriptPoint).optional(),
    scriptScopes: z.array(z.array(scope)).optional(),
  }
  const guard = { unlessChoice: z.union([ref, z.array(ref).min(1)]).optional() }
  const ids = z.array(id).min(1)
  const condition = {
    conditionMatch: z
      .discriminatedUnion('kind', [
        z.strictObject({ kind: z.literal('inverted') }),
        z.strictObject({ kind: z.literal('stage'), matched: id }),
      ])
      .optional(),
    persistentGuard: point
      .extend({ kind: z.literal('flag'), flag: int, absent: z.literal(true).optional() })
      .optional(),
    repeatObservation: id.optional(),
    requiresVisit: id.optional(),
    ...guard,
    conditionRef: ref.optional(),
    conditionFormula: formula.optional(),
    conditionBasis: z.enum(['counter', 'aggregate', 'routeState', 'sourceGuard', 'retired']).optional(),
  }
  const branch = {
    ...guard,
    choiceRef: ref.optional(),
    includesSkipped: z.literal(true).optional(),
    skippedOnly: z.literal(true).optional(),
  }
  const option = {
    requiresClause: id.optional(),
    retryAfter: ids.optional(),
    returnsToReducedMenu: z.literal(true).optional(),
  }
  const endingKind = z.enum(['good', 'true', 'bad', 'ending'])
  const ending = { endingKind, presentation: id.optional(), terminal: z.boolean().optional() }
  const persistent = { persistentPoints: z.array(point).optional() }
  const dateRole = z.enum(['entry', 'exit', 'milestone'])
  const shrinkingQuiz = z.strictObject({
    menus: z.tuple([id, id, id]),
    winningChoices: z.tuple([id, id, id]),
    wrongChoices: z.tuple([id, id]),
    goodEnding: id,
    badEnding: id,
  })
  const canonicalGuard = (n: { persistentGuard?: { kind: string }; conditionMatch?: unknown }) =>
    n.persistentGuard?.kind !== 'flag' || !n.conditionMatch
  const allowedCommentRules = (n: { id: string; comment?: { rules?: unknown[] } }) => {
    const rules = n.comment?.rules
    if (!rules) return true
    if (!commentRulesAllowlist) return false
    const max = commentRulesAllowlist[n.id]
    return max !== undefined && rules.length <= max
  }
  const node = z
    .strictObject({
      ...common,
      ...condition,
      ...branch,
      ...option,
      ...ending,
      ...persistent,
      formulaRef: ref.optional(),
      endingKind: endingKind.optional(),
      searchRooms: ids.optional(),
      shrinkingQuiz: shrinkingQuiz.optional(),
      kind: z.enum(['selection', 'option', 'condition', 'quit', 'date']),
      dateRole: dateRole.optional(),
      progressRequirement: z.union([orbRequirement, eventRequirement]).optional(),
    })
    .refine(
      (n) => (n.kind === 'quit') === !!n.endingKind && (!n.presentation || n.endingKind === 'bad'),
      'Expected endingKind only on endings and bad for presentation evidence',
    )
    .refine(canonicalGuard, 'Redundant branch mapping for flag guard')
  const section = z.strictObject({
    schemaVersion: z.literal(2),
    sectionId: id,
    route: id,
    subtitle: z.string(),
    scope: scope.optional(),
    nodes: z.array(node),
    edges: z.array(
      z.strictObject({
        id,
        from: id,
        to: id,
        kind: z.literal('flow').optional(),
        source: z.enum(['direct', 'retry', 'wire_network', 'variant', 'continuation', 'restored']),
        endingWitness: z.union([point.extend({ asset: id }), point.extend({ serial: id })]).optional(),
      }),
    ),
    subgraphs: z.array(
      z.strictObject({
        boardId: id,
        labelId: id,
        members: z.array(id),
        entries: z.array(id),
        inlined: z.boolean(),
      }),
    ),
    externalJumps: z.array(
      z.strictObject({
        from: id,
        kind: z.literal('transition'),
        target: ref,
        line: int,
        clickLine: int,
      }),
    ),
    clearAwards: z.array(point.extend({ flag: int, cardId: id })).optional(),
    lightOutcomes: z.array(z.strictObject({ cardId: id, armId: id, scene: int })).optional(),
  })
  const base = { ...common, live: z.literal(false) }
  const semantic = z
    .discriminatedUnion('semanticKind', [
      z
        .strictObject({
          ...common,
          searchRooms: ids.optional(),
          shrinkingQuiz: shrinkingQuiz.optional(),
          semanticKind: z.literal('choice-menu'),
          kind: z.literal('selection'),
          live: z.literal(true),
        })
        .refine(
          (n) => !n.shrinkingQuiz || (!n.comment?.rules && !n.comment?.cautionId && !n.asideNoteIds.length),
          'shrinkingQuiz conflicts with manual rules, caution, or asides',
        ),
      z
        .strictObject({ ...base, ...option, semanticKind: z.literal('choice-option'), kind: z.literal('option') })
        .refine(
          (n) => !n.returnsToReducedMenu || !n.jumps.some((j) => j.kind === 'menuReturn'),
          'Duplicate menu return',
        ),
      z
        .strictObject({
          ...base,
          ...condition,
          formulaRef: ref.optional(),
          semanticKind: z.literal('condition'),
          kind: z.literal('condition'),
        })
        .refine(
          (n) => Boolean(n.conditionRef || n.conditionFormula || n.conditionBasis),
          'Expected conditionRef, conditionFormula, or conditionBasis',
        )
        .refine(
          (n) => !(n.conditionBasis && (n.conditionRef || n.conditionFormula)),
          'conditionBasis cannot be declared alongside conditionRef or conditionFormula',
        )
        .refine(canonicalGuard, 'Redundant branch mapping for flag guard')
        .refine(
          (n) => !n.conditionFormula || !isDisplayableFormula(n.conditionFormula) || !n.comment?.rules,
          'Formula and manual rules conflict',
        )
        .refine(
          (n) => !n.formulaRef || (!n.conditionFormula && !n.comment?.rules),
          'Formula reference conflicts with local formula or manual rules',
        ),
      z
        .strictObject({
          ...base,
          ...branch,
          semanticKind: z.literal('condition-branch'),
          kind: z.enum(['selection', 'option']),
        })
        .refine((n) => !n.includesSkipped || !!n.choiceRef, 'includesSkipped requires a choice reference')
        .refine((n) => !n.skippedOnly || !n.choiceRef, 'skippedOnly cannot name a choice'),
      z
        .strictObject({ ...base, ...ending, ...persistent, semanticKind: z.literal('ending'), kind: z.literal('quit') })
        .refine((n) => !n.presentation || n.endingKind === 'bad'),
      z
        .strictObject({
          ...base,
          ...persistent,
          formulaRef: ref.optional(),
          semanticKind: z.literal('event'),
          kind: z.enum(['date', 'selection', 'option']),
          dateRole: dateRole.optional(),
          progressRequirement: eventRequirement.optional(),
        })
        .refine((n) => (n.kind === 'date') === !!n.dateRole, 'dateRole belongs to date markers only')
        .refine((n) => !n.formulaRef || !n.comment?.rules, 'Formula reference and manual rules conflict'),
    ])
    .refine(allowedCommentRules, 'comment.rules is frozen to the legacy allowlist')
  // A skip is the negation of the union of all incoming paths.
  const entrance = z.strictObject({ kind: z.enum(['picked', 'observed']), ref, parentId: id })
  const skipCauses = z.strictObject({
    causes: z.record(
      id,
      z.strictObject({
        kind: z.literal('not'),
        bypasses: z
          .array(z.strictObject({ parentId: id, nodeId: id, skipped: id.optional() }))
          .min(1)
          .nullable(),
        expr: z.strictObject({ kind: z.literal('any'), items: z.array(entrance).min(1) }),
      }),
    ),
  })
  return { section, node, semantic, skipCauses, comment }
}

type Schemas = ReturnType<typeof nodeSchemas>
export type SkipCauses = z.infer<Schemas['skipCauses']>
export type StoredSection = z.infer<Schemas['section']>
type SemanticNode = z.infer<Schemas['semantic']>
export type SemanticNodeKind = SemanticNode['semanticKind']

type Input = { id: string; kind: string; conditionRef?: ChoiceRef; choiceRef?: ChoiceRef }
type DetailNodeModel<N extends Input> = {
  [K in SemanticNodeKind]: { semanticKind: K } & (K extends 'condition-branch'
    ? { parent: N; source?: ChoiceRef }
    : K extends 'choice-option'
      ? { parent: N }
      : K extends 'event'
        ? { context?: N; condition?: N }
        : object)
}[SemanticNodeKind]

export function classifyDetailNode<N extends Input>(
  node: N,
  section: { nodes: N[]; edges: Edge[] },
  liveMenus: ReadonlySet<string>,
): DetailNodeModel<N> {
  function soleParent(id: string) {
    const incoming = section.edges.filter((edge) => edge.to === id)
    return incoming.length === 1 ? section.nodes.find((n) => n.id === incoming[0].from) : undefined
  }
  const parent = soleParent(node.id)
  if (parent?.kind === 'condition')
    return { semanticKind: 'condition-branch', parent, source: node.choiceRef ?? parent.conditionRef }
  if (node.kind === 'condition') return { semanticKind: 'condition' }
  if (node.kind === 'quit') return { semanticKind: 'ending' }
  if (node.kind === 'selection' && liveMenus.has(node.id)) return { semanticKind: 'choice-menu' }
  if (node.kind === 'option' && parent?.kind === 'selection') {
    if (liveMenus.has(parent.id)) return { semanticKind: 'choice-option', parent }
    const condition = soleParent(parent.id)
    return {
      semanticKind: 'event',
      context: parent,
      condition: condition?.kind === 'condition' ? condition : undefined,
    }
  }
  return { semanticKind: 'event' }
}
