import { nodeLabels, routeTextResolver } from '@clannad/core/node-labels'
export { routeTextResolver }
import { skipBadgeKind } from '@clannad/core/skip-causes'
import type { LangKey } from '@clannad/core/language'
import {
  formulaOutcomes,
  formatAvailabilityFormula,
  formatConditionFormula,
  isDisplayableFormula,
  scopeFormulaKey,
  type ScopeFormulaIndex,
} from '@clannad/core/condition-formula'
import { deriveOptionEventNote } from '@clannad/core/option-events'
import { boundMenus, choiceParents, type BoundMenu, type MenuTable } from '@clannad/core/menu-table'
import type {
  CommentSelectRef,
  CommentSelectSegment,
  ConditionFormula,
  GraphNode,
  NeutralComment,
  NeutralSection,
  Section,
} from '@clannad/core/types'
import {
  resolveChoiceLabel,
  resolveChoiceRefText,
  resolveCommentTitle,
  resolveNodeLabel,
} from '@clannad/core/choice-ref'
import { parseSelectTemplate, ruleDate, selectSegmentText } from './comment-template.ts'

export type SteamOutcome = {
  text: string
  kind: 'advance' | 'retry' | 'conditional-retry' | 'exit'
}
type SteamChoice = {
  text: string
  nodeId?: string | null
  serial?: string | null
  index: number
  extra?: boolean
  outcome?: SteamOutcome | null
}
type SteamMenuVariant = {
  id: string
  partner: string
  partnerNodeId: string
  prompt?: string
  active: boolean
  choices: {
    serial?: string | null
    text: string
    index: number
    nodeId?: string
    line?: number | null
  }[]
}

export function variantChoiceLabels(
  menus: SteamMenu[],
  path: readonly string[],
  current: Readonly<Record<string, string | null>> = {},
) {
  const labels = new Map<string, string>()
  for (const menu of menus) {
    if (menu.role !== 'live-choice' || !menu.variants) continue
    const variant = menu.variants.find(({ partnerNodeId: id }) => path.includes(id) || current[id] === id)
    for (const choice of variant?.choices ?? []) if (choice.nodeId) labels.set(choice.nodeId, choice.text)
  }
  return labels
}

export type SteamMenu = {
  scriptMenuId: string
  parentId: string
  scene?: string | null
  menuLine?: number | null
  role: string
  prompt?: string
  note?: string | null
  noteSegments?: CommentSelectSegment[]
  variants?: SteamMenuVariant[] | null
  variantNote?: string | null
  variantNoteSegments?: CommentSelectSegment[]
  choices: SteamChoice[]
}
export type SteamMenus = {
  nodes: Record<
    string,
    {
      returnLabels?: string[]
      scriptNote?: string | null
      scriptNoteSegments?: CommentSelectSegment[]
      scriptNoteDerived?: boolean
      menuRefs?: string[]
    }
  >
  menus: SteamMenu[]
}

export function menusForNode(node: GraphNode, menus: SteamMenu[]): SteamMenu[] {
  const own = menus.filter((menu) => menu.parentId === node.id && menuHasVisibleDetails(menu))
  if (own.length || node.kind !== 'condition' || !node.conditionRef) return deduplicateVisibleMenus(own)
  const source = node.conditionRef.nodeId
  return deduplicateVisibleMenus(
    menus
      .filter((menu) => menu.parentId === source && menu.role === 'live-choice' && menuHasVisibleDetails(menu))
      .map((menu) => ({ ...menu, role: 'historical-choice' })),
  )
}

export function menuHasVisibleDetails(menu: SteamMenu): boolean {
  return menu.choices.length > 0 || !!menu.note || !!menu.variants?.length
}

export function deduplicateVisibleMenus(menus: SteamMenu[]): SteamMenu[] {
  if (menus.length < 2) return menus
  const seen = new Set<string>()
  const byIndex = (a: SteamChoice, b: SteamChoice) => a.index - b.index
  return menus.filter((menu) => {
    const signature = JSON.stringify([
      menu.parentId,
      menu.role,
      menu.role === 'live-choice' ? (menu.prompt ?? '') : '',
      menu.note ?? '',
      menu.role === 'live-choice' || menu.variants?.length ? (menu.variantNote ?? '') : '',
      [...menu.choices]
        .sort(byIndex)
        .map((choice) => [
          choice.index,
          choice.text,
          choice.nodeId ?? '',
          Boolean(choice.extra),
          choice.outcome?.kind ?? '',
          choice.outcome?.text ?? '',
        ]),
      (menu.variants ?? []).map((variant) => [
        Boolean(variant.active),
        variant.partner,
        variant.prompt ?? '',
        [...variant.choices].sort(byIndex).map((choice) => [choice.index, choice.text, choice.nodeId ?? '']),
      ]),
    ])
    if (seen.has(signature)) return false
    seen.add(signature)
    return true
  })
}

function text(values: Record<string, string>, id: string, fallback = ''): string {
  return values[id] ?? fallback
}

export function liveChoiceNodes(table: MenuTable) {
  return new Set(
    boundMenus(table)
      .filter((binding) => binding.role === 'live-choice')
      .flatMap((binding) => binding.choiceNodes),
  )
}

export function optionStyle(section: NeutralSection, id: string, choices: ReadonlySet<string | null>) {
  if (choices.has(id)) return undefined
  return section.clearAwards?.some((award) => award.cardId === id) &&
    !section.lightOutcomes?.some((cost) => cost.cardId === id)
    ? 'orb'
    : 'event'
}

type CommentContext = {
  nodeIndex?: ReadonlyMap<string, { text: string; parentId?: string; sourceKind?: GraphNode['sourceKind'] }>
  routeText?: (routeId: string) => string
  core?: Readonly<Record<string, string>>
  lang?: LangKey
  eventMarks?: readonly string[]
}

function selectRefText(ref: CommentSelectRef, context: CommentContext): string {
  if (ref.kind === 'node') return resolveNodeLabel(context.nodeIndex, ref) ?? ''
  return context.routeText?.(ref.routeId) ?? ref.routeId
}

function deriveOptionGroupNote(
  group: NeutralComment['optionGroups'][number],
  context: CommentContext,
): { eventNote: string; eventNoteSegments: CommentSelectSegment[] | undefined } {
  const core = context.core ?? {}
  const resolve = (ref: CommentSelectRef) => selectRefText(ref, context)
  const clauses: { text: string; segments: CommentSelectSegment[] }[] = []

  const gradRole = group.eventRoles?.find((entry) => entry.event === 'Graduation')
  let gradRoleHandled = false
  if (group.graduationGuest) {
    const guestLabel = core[`optionGroup.guest.${group.graduationGuest}`] ?? group.graduationGuest
    if (gradRole?.role === 'alternative') {
      gradRoleHandled = true
      const bypassRef: CommentSelectRef = { kind: 'node', ...gradRole.bypass }
      const tpl = (
        core['optionGroup.graduation.alternative'] ?? '{guest} may attend Graduation (bypassed by {0})'
      ).replace('{guest}', guestLabel)
      const segments = parseSelectTemplate(tpl, [bypassRef], resolve)
      clauses.push({ text: selectSegmentText(segments), segments })
    } else if (gradRole?.role === 'required') {
      gradRoleHandled = true
      const clause = (core['optionGroup.graduation.required'] ?? 'Required for {guest} to attend Graduation').replace(
        '{guest}',
        guestLabel,
      )
      clauses.push({ text: clause, segments: [{ kind: 'text', text: clause }] })
    } else {
      const clause = (core['optionGroup.graduation'] ?? '{guest} may attend Graduation').replace('{guest}', guestLabel)
      clauses.push({ text: clause, segments: [{ kind: 'text', text: clause }] })
    }
  }

  for (const entry of group.eventRoles ?? []) {
    if ((entry.event === 'Graduation' && gradRoleHandled) || entry.role === 'contributing') continue
    const eventLabel = core[`optionGroup.event.${entry.event}`] ?? core[`event.${entry.event}.label`] ?? entry.event
    if (entry.role === 'required') {
      const clause = (core['optionGroup.role.required'] ?? 'Required for {event}').replace('{event}', eventLabel)
      clauses.push({ text: clause, segments: [{ kind: 'text', text: clause }] })
    } else if (entry.role === 'requiredIfVisited') {
      const clause = (
        core['optionGroup.role.requiredIfVisited'] ??
        'Required for {event} if this choice appears (not needed if skipped)'
      ).replace('{event}', eventLabel)
      clauses.push({ text: clause, segments: [{ kind: 'text', text: clause }] })
    } else if (entry.role === 'alternative') {
      const bypassRef: CommentSelectRef = { kind: 'node', ...entry.bypass }
      const tpl = (core['optionGroup.role.alternative'] ?? 'Affects {event} (no effect if {0} was chosen)').replace(
        '{event}',
        eventLabel,
      )
      const segments = parseSelectTemplate(tpl, [bypassRef], resolve)
      clauses.push({ text: selectSegmentText(segments), segments })
    }
  }

  if (!clauses.length) return { eventNote: '', eventNoteSegments: undefined }
  const join = core['optionGroup.join'] ?? '. '
  const end = core['optionGroup.end'] ?? '.'
  const segments: CommentSelectSegment[] = []
  clauses.forEach((clause, index) => {
    if (index > 0) segments.push({ kind: 'text', text: join })
    segments.push(...clause.segments)
  })
  if (end) segments.push({ kind: 'text', text: end })
  const hasRef = segments.some((segment) => segment.kind === 'ref')
  return {
    eventNote: selectSegmentText(segments),
    eventNoteSegments: hasRef ? segments : undefined,
  }
}

export function localizeComment(
  comment: NeutralComment | undefined,
  values: Record<string, string>,
  context: CommentContext = {},
  nodeText = '',
): GraphNode['comment'] {
  if (!comment) return undefined
  const refs = comment.selectRefs ?? []
  const resolve = (ref: CommentSelectRef) => selectRefText(ref, context)
  function segmentsFor(template: string) {
    return parseSelectTemplate(template, refs, resolve)
  }
  const optionalSegments = (value: string) => (/\{\d+\}/.test(value) ? segmentsFor(value) : undefined)
  function eventNote(id: string) {
    const eventNote = text(values, id)
    return { eventNote, eventNoteSegments: optionalSegments(eventNote) }
  }
  const summary = text(values, comment.summaryId)
  const caution = comment.cautionId ? text(values, comment.cautionId) : ''
  return {
    title: resolveCommentTitle(values, comment, nodeText),
    summary,
    summarySegments: optionalSegments(summary),
    caution,
    cautionSegments: optionalSegments(caution),
    selectSegments: comment.selectId ? segmentsFor(text(values, comment.selectId)) : [],
    rules: comment.rules?.map(({ kind, date, textId }) => {
      const segments = segmentsFor(text(values, textId))
      return { kind, date: ruleDate(date, segments), segments }
    }),
    events: comment.events ?? [],
    ...(comment.eventNoteId ? eventNote(comment.eventNoteId) : { eventNote: '', eventNoteSegments: undefined }),
    optionGroups: comment.optionGroups.map((group) => ({
      choices: group.choices.map((choice) => ({
        // A linked path chip reads the canonical option label; only the
        // manual legend sample keeps plain example text.
        text: choice.choiceRef
          ? (resolveNodeLabel(context.nodeIndex, choice.choiceRef) ?? '')
          : text(values, choice.textId ?? ''),
        style: choice.style,
        ref: choice.choiceRef,
      })),
      events: group.events,
      ...(group.eventNoteId
        ? eventNote(group.eventNoteId)
        : group.graduationGuest !== undefined || group.eventRoles !== undefined
          ? deriveOptionGroupNote(group, context)
          : {
              eventNote: deriveOptionEventNote(group.events, context.core, context.eventMarks),
              eventNoteSegments: undefined,
            }),
    })),
  }
}

export function localizeSection(
  section: NeutralSection,
  values: Record<string, string>,
  context: CommentContext & { liveMenuIds?: string[]; choices?: ReadonlySet<string | null> } = {},
): Section {
  const core = context.core ?? {}
  const label = (node: NeutralSection['nodes'][number]) =>
    node.choiceRef
      ? context.nodeIndex
        ? (resolveChoiceRefText(context.nodeIndex, node) ?? '')
        : ''
      : text(values, node.textId)
  const nodes = new Map(section.nodes.map((n) => [n.id, n]))
  function parent(id: string) {
    const incoming = section.edges.filter((edge) => edge.to === id)
    return incoming.length === 1 ? nodes.get(incoming[0].from) : undefined
  }
  function pathLink(node: NeutralSection['nodes'][number]): CommentSelectSegment {
    return {
      kind: 'ref',
      ref: { kind: 'node', sectionId: section.sectionId, nodeId: node.id },
      text: label(node),
    }
  }
  const quizAsides = new Map<string, string[]>()
  const quizOwners = new Map<
    string,
    {
      rules: NonNullable<NonNullable<GraphNode['comment']>['rules']>
      caution: string
      cautionSegments?: CommentSelectSegment[]
    }
  >()
  for (const owner of section.nodes) {
    const quiz = owner.shrinkingQuiz
    if (!quiz) continue
    const ref = (nodeId: string): CommentSelectRef => ({ kind: 'node', sectionId: section.sectionId, nodeId })
    const refs: CommentSelectRef[] = [
      ref(quiz.winningChoices[0]),
      ref(quiz.wrongChoices[1]),
      ref(quiz.wrongChoices[0]),
      ref(quiz.winningChoices[1]),
      ref(quiz.winningChoices[2]),
      ref(quiz.menus[1]),
      ref(quiz.menus[2]),
      ref(quiz.goodEnding),
      ref(quiz.badEnding),
    ]
    const resolveQuizRef = (item: CommentSelectRef) => {
      if (item.kind === 'node') {
        const local = nodes.get(item.nodeId)
        return (local ? label(local) : undefined) ?? selectRefText(item, context)
      }
      return selectRefText(item, context)
    }
    const parseQuizTemplate = (key: string) => {
      const template = text(core, key)
      return template ? parseSelectTemplate(template, refs, resolveQuizRef) : []
    }
    const rules: NonNullable<NonNullable<GraphNode['comment']>['rules']> = (
      [
        { kind: 'case', segments: parseQuizTemplate('shrinkingQuiz.rule.pool') },
        { kind: 'case', segments: parseQuizTemplate('shrinkingQuiz.rule.shrink') },
        { kind: 'outcome', segments: parseQuizTemplate('shrinkingQuiz.rule.outcome') },
      ] as const
    ).filter((rule) => rule.segments.length > 0)
    const cautionTemplate = text(core, 'shrinkingQuiz.caution')
    const cautionSegments = cautionTemplate ? parseSelectTemplate(cautionTemplate, refs, resolveQuizRef) : undefined
    const caution = cautionSegments ? selectSegmentText(cautionSegments) : ''
    quizOwners.set(owner.id, { rules, caution, cautionSegments })
    const followupAside = text(core, 'shrinkingQuiz.aside.followup')
    if (followupAside) {
      for (const menuId of quiz.menus.slice(1)) {
        quizAsides.set(menuId, [...(quizAsides.get(menuId) ?? []), followupAside])
      }
    }
    const wrongAside = text(core, 'shrinkingQuiz.aside.wrong')
    if (wrongAside) {
      for (let i = 0; i < quiz.menus.length - 1; i++) {
        const menuId = quiz.menus[i]
        const winnerId = quiz.winningChoices[i]
        for (const edge of section.edges) {
          if (edge.from !== menuId || edge.to === winnerId) continue
          const child = nodes.get(edge.to)
          if (child?.kind === 'option') {
            quizAsides.set(child.id, [...(quizAsides.get(child.id) ?? []), wrongAside])
          }
        }
      }
    }
  }
  return {
    liveMenuIds: context.liveMenuIds,
    sectionId: section.sectionId,
    externalLabels: section.externalLabels,
    route: section.route,
    title: text(core, 'section.' + section.sectionId + '.title', section.sectionId),
    subtitle: section.subtitle,
    nodes: section.nodes.map((node) => {
      const nodeText = label(node)
      let formulaRules: GraphNode['formulaRules']
      const formulaSource = node.conditionFormula
        ? node
        : node.formulaRef?.sectionId === section.sectionId
          ? nodes.get(node.formulaRef.nodeId)
          : undefined
      const formula = formulaSource?.conditionFormula
      if (formula && formulaSource && isDisplayableFormula(formula) && context.lang && context.nodeIndex) {
        const { yes, no } = formulaOutcomes(section, node.id, formulaSource.id)
        // A self-reference records the first visit, before returning to the search menu.
        let previousVisit: CommentSelectSegment[] | undefined
        if (formula.kind === 'observed' && parent(formula.ref.nodeId) === formulaSource) {
          const option = parent(formulaSource.id)
          const menu = option && parent(option.id)
          if (option?.kind === 'option' && menu?.kind === 'selection')
            previousVisit = [pathLink(menu), pathLink(option)]
        }
        formulaRules = formatConditionFormula(formula, context.lang, context.nodeIndex, core, {
          trueBranch: label(yes),
          falseBranch: label(no),
          previousVisit,
          contextFor(id) {
            const previous = parent(id)
            if (!previous) return []
            // A menu reached through one staged outcome identifies the relevant check.
            const check = parent(previous.id)
            return check?.conditionMatch?.kind === 'stage' ? [pathLink(check), pathLink(previous)] : []
          },
        })
      }
      const { endingMeta, asideRefs, jumps, shrinkingQuiz: _, ...base } = node
      const asideEntries = [
        ...node.asideNoteIds
          .map((id) => text(values, id))
          .filter(Boolean)
          .map((raw) => {
            if (!/\{\d+\}/.test(raw)) return { text: raw, segments: undefined }
            const segments = parseSelectTemplate(raw, asideRefs ?? [], (ref) => selectRefText(ref, context))
            return { text: selectSegmentText(segments), segments }
          }),
        ...(quizAsides.get(node.id) ?? []).map((raw) => ({ text: raw, segments: undefined })),
      ]
      const asideNotes = asideEntries.map((entry) => entry.text)
      const asideNoteSegments = asideEntries.some((entry) => entry.segments)
        ? asideEntries.map((entry) => entry.segments)
        : undefined
      const localizedComment = localizeComment(node.comment, values, context, nodeText)
      const derivedQuiz = quizOwners.get(node.id)
      const comment =
        derivedQuiz && localizedComment
          ? {
              ...localizedComment,
              rules: derivedQuiz.rules.length ? derivedQuiz.rules : localizedComment.rules,
              caution: derivedQuiz.caution || localizedComment.caution,
              cautionSegments: derivedQuiz.cautionSegments ?? localizedComment.cautionSegments,
            }
          : localizedComment
      return {
        ...base,
        jumps: jumps.map(({ retry, ...jump }) =>
          retry ? { ...jump, retry: { kind: retry.kind, text: text(values, retry.textId) } } : jump,
        ),
        ...nodeLabels({ endingMeta }, values, (ref) => selectRefText(ref, context)),
        formulaRules,
        sourceKind: context.nodeIndex?.get((node.choiceRef ?? node.conditionRef)?.nodeId ?? '')?.sourceKind,
        optionStyle:
          node.kind === 'option' && context.choices ? optionStyle(section, node.id, context.choices) : undefined,
        text: nodeText,
        asideNotes,
        asideNoteSegments,
        skipBadge: skipBadgeKind(node),
        routeBadges: node.routeBadges
          .filter((badge) => badge.effect !== 'untrigger')
          .map((badge) => ({
            side: badge.side,
            effect: badge.effect,
            key: badge.key,
            label: text(core, 'badge.' + badge.key + '.label'),
          })),
        comment,
      }
    }),
    edges: section.edges,
    subgraphs: section.subgraphs.map((subgraph) => ({
      boardId: subgraph.boardId,
      members: subgraph.members,
      label: text(values, subgraph.labelId) || undefined,
    })),
  }
}

function combineAvailabilityAndScope(
  availability: ConditionFormula | undefined,
  scope: BoundMenu['scope'],
  scopeFormulas: ScopeFormulaIndex | undefined,
): ConditionFormula | undefined {
  const scopeFormula = scope && scopeFormulas?.get(scopeFormulaKey(scope))
  if (availability && scopeFormula) return { kind: 'all', items: [availability, scopeFormula] }
  return availability ?? scopeFormula
}

function localizeMenu(
  menu: BoundMenu,
  values: Record<string, string>,
  nodeIndex: ReadonlyMap<string, { text: string; sectionId?: string; parentId?: string }> | undefined,
  exits: Record<string, string>,
  routeText: (id: string) => string,
  lang: LangKey,
  core: Record<string, string>,
  scopeFormulas: ScopeFormulaIndex | undefined,
): SteamMenu {
  const resolveRef = (ref: NonNullable<BoundMenu['variantNoteRefs']>[number]) =>
    ref.kind === 'route' ? routeText(ref.routeId) : resolveChoiceLabel(values, nodeIndex, ref)!
  const rawNote = menu.noteId ? text(values, menu.noteId) : null
  let noteSegments =
    rawNote && menu.noteRefs && /\{\d+\}/.test(rawNote)
      ? parseSelectTemplate(rawNote, menu.noteRefs, resolveRef)
      : undefined
  if (!rawNote && menu.alternatePrompts?.length && nodeIndex) {
    const parts: CommentSelectSegment[] = []
    const prefix = core['formula.altPrompt'] ?? ''
    const colon = lang === 'en' ? ': ' : '：'
    menu.alternatePrompts.forEach((alt, i) => {
      if (i > 0) parts.push({ kind: 'text', text: '\n' })
      if (alt.promptId && values[alt.promptId]) {
        if (prefix) parts.push({ kind: 'text', text: prefix })
        parts.push(...formatAvailabilityFormula(alt.availability, lang, nodeIndex, core))
        parts.push({ kind: 'text', text: colon + values[alt.promptId] })
      } else if (alt.outcomeId && values[alt.outcomeId]) {
        parts.push(...formatAvailabilityFormula(alt.availability, lang, nodeIndex, core))
        parts.push({ kind: 'text', text: ' → ' + values[alt.outcomeId] })
      } else {
        if (prefix) parts.push({ kind: 'text', text: prefix })
        parts.push(...formatAvailabilityFormula(alt.availability, lang, nodeIndex, core))
      }
    })
    if (parts.length) noteSegments = parts
  }
  const rawVariantNote = menu.variantNoteId ? text(values, menu.variantNoteId) : null
  const derivedVariantFormula = !rawVariantNote
    ? combineAvailabilityAndScope(menu.availability, menu.scope, scopeFormulas)
    : undefined
  const variantNoteSegments =
    rawVariantNote && menu.variantNoteRefs
      ? parseSelectTemplate(rawVariantNote, menu.variantNoteRefs, resolveRef)
      : derivedVariantFormula && nodeIndex
        ? [
            ...formatAvailabilityFormula(derivedVariantFormula, lang, nodeIndex, core),
            { kind: 'text' as const, text: lang === 'en' ? '.' : '。' },
          ]
        : undefined
  return {
    scriptMenuId: menu.scriptMenuId,
    parentId: menu.parentId,
    scene: menu.scene,
    menuLine: menu.menuLine,
    role: menu.role,
    prompt: menu.promptId ? text(values, menu.promptId) : undefined,
    note: noteSegments ? selectSegmentText(noteSegments) : rawNote,
    noteSegments,
    variantNote: variantNoteSegments ? selectSegmentText(variantNoteSegments) : rawVariantNote,
    variantNoteSegments,
    variants: menu.variants
      ? menu.variants.map((variant) => ({
          id: variant.id,
          partner: text(values, variant.partnerId),
          partnerNodeId: variant.partnerNodeId,
          prompt: variant.promptId ? text(values, variant.promptId) : undefined,
          active: variant.active,
          choices: variant.choices.map((choice) => ({
            serial: choice.serial,
            index: choice.index,
            line: choice.line,
            nodeId: menu.choiceNodes[choice.index] ?? undefined,
            text: resolveChoiceLabel(values, nodeIndex, choice) ?? '',
          })),
        }))
      : null,
    choices: menu.choices.map((choice) => ({
      nodeId: choice.nodeId ?? (choice.outcome?.kind === 'exit' ? exits[menu.parentId] : undefined),
      serial: choice.serial,
      index: choice.index,
      extra: choice.extra,
      text: resolveChoiceLabel(values, nodeIndex, choice) ?? '',
      outcome: choice.outcome
        ? {
            kind: choice.outcome.kind,
            text: text(values, choice.outcome.textId),
          }
        : null,
    })),
  }
}

export function localizeMenus(
  table: MenuTable,
  values: Record<string, string>,
  nodeIndex: ReadonlyMap<string, { text: string; sectionId?: string; parentId?: string }> | undefined,
  exits: Record<string, string>,
  core: Record<string, string>,
  lang: LangKey,
  scopeFormulas?: ScopeFormulaIndex,
): SteamMenus {
  const routeText = routeTextResolver(core)
  const parents = choiceParents(table)
  const enrichedIndex = nodeIndex
    ? new Map(
        [...nodeIndex].map(([id, entry]) => [id, entry.parentId ? entry : { ...entry, parentId: parents.get(id) }]),
      )
    : undefined
  const period = lang === 'en' ? '.' : '。'
  return {
    nodes: Object.fromEntries(
      Object.entries(table.nodes).map(([id, node]) => {
        const rawScriptNote = node.scriptNoteId ? text(values, node.scriptNoteId) : null
        let scriptNoteSegments: CommentSelectSegment[] | undefined
        if (!rawScriptNote && node.availability && enrichedIndex) {
          const segments: CommentSelectSegment[] = formatAvailabilityFormula(
            node.availability,
            lang,
            enrichedIndex,
            core,
          )
          const outcome = node.availabilityOutcomeId ? values[node.availabilityOutcomeId] : undefined
          if (outcome) {
            segments.push({ kind: 'text', text: ' → ' + outcome + period })
          } else if (node.availabilityTarget) {
            const target = enrichedIndex.get(node.availabilityTarget)
            if (target) {
              segments.push({ kind: 'text', text: ' → ' })
              segments.push(
                target.sectionId
                  ? {
                      kind: 'ref',
                      ref: { kind: 'node', sectionId: target.sectionId, nodeId: node.availabilityTarget },
                      text: target.text,
                    }
                  : { kind: 'text', text: target.text },
              )
              segments.push({ kind: 'text', text: period })
            } else {
              segments.push({ kind: 'text', text: period })
            }
          } else {
            segments.push({ kind: 'text', text: period })
          }
          scriptNoteSegments = segments
        }
        return [
          id,
          {
            ...node,
            returnLabels: node.returnMenuId
              ? table.menus[node.returnMenuId].choices.map(
                  (choice) => `${choice.index + 1} ${text(values, choice.textId!)}`,
                )
              : undefined,
            scriptNote: scriptNoteSegments ? selectSegmentText(scriptNoteSegments) : rawScriptNote,
            scriptNoteSegments,
            scriptNoteDerived: Boolean(scriptNoteSegments) || undefined,
          },
        ]
      }),
    ),
    menus: boundMenus(table).map((menu) =>
      localizeMenu(menu, values, enrichedIndex, exits, routeText, lang, core, scopeFormulas),
    ),
  }
}
