import { nodeLabels, routeTextResolver } from '@clannad/core/node-labels'
export { routeTextResolver }
import { skipBadgeKind } from '@clannad/core/skip-causes'
import type { LangKey } from '@clannad/core/language'
import { formulaBranches, formatConditionFormula, isDisplayableFormula } from '@clannad/core/condition-formula'
import { boundMenus, type BoundMenu, type MenuTable } from '@clannad/core/menu-table'
import type {
  CommentSelectRef,
  CommentSelectSegment,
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
  nodes: Record<string, { returnLabels?: string[]; scriptNote?: string | null; menuRefs?: string[] }>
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
  if (group.graduationGuest) {
    const guestLabel = core[`optionGroup.guest.${group.graduationGuest}`] ?? group.graduationGuest
    if (gradRole?.role === 'alternative') {
      const bypassRef: CommentSelectRef = { kind: 'node', ...gradRole.bypass }
      const tpl = (
        core['optionGroup.graduation.alternative'] ?? '{guest} may attend Graduation (bypassed by {0})'
      ).replace('{guest}', guestLabel)
      const segments = parseSelectTemplate(tpl, [bypassRef], resolve)
      clauses.push({ text: selectSegmentText(segments), segments })
    } else {
      const clause = (core['optionGroup.graduation'] ?? '{guest} may attend Graduation').replace('{guest}', guestLabel)
      clauses.push({ text: clause, segments: [{ kind: 'text', text: clause }] })
    }
  }

  for (const entry of group.eventRoles ?? []) {
    if (entry.event === 'Graduation' || entry.role === 'contributing') continue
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
  const caution = text(values, comment.cautionId)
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
      ...(group.eventNoteId ? eventNote(group.eventNoteId) : deriveOptionGroupNote(group, context)),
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
      const formula = node.conditionFormula
      if (formula && isDisplayableFormula(formula, !!node.comment?.rules) && context.lang && context.nodeIndex) {
        const { yes, no } = formulaBranches(section, node.id)
        // A self-reference records the first visit, before returning to the search menu.
        let previousVisit: CommentSelectSegment[] | undefined
        if (formula.kind === 'observed' && parent(formula.ref.nodeId) === node) {
          const option = parent(node.id)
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
      const { endingMeta, asideRefs, jumps, ...base } = node
      const asideEntries = node.asideNoteIds
        .map((id) => text(values, id))
        .filter(Boolean)
        .map((raw) => {
          if (!/\{\d+\}/.test(raw)) return { text: raw, segments: undefined }
          const segments = parseSelectTemplate(raw, asideRefs ?? [], (ref) => selectRefText(ref, context))
          return { text: selectSegmentText(segments), segments }
        })
      const asideNotes = asideEntries.map((entry) => entry.text)
      const asideNoteSegments = asideEntries.some((entry) => entry.segments)
        ? asideEntries.map((entry) => entry.segments)
        : undefined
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
        comment: localizeComment(node.comment, values, context, nodeText),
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

function localizeMenu(
  menu: BoundMenu,
  values: Record<string, string>,
  nodeIndex: ReadonlyMap<string, { text: string }> | undefined,
  exits: Record<string, string>,
  routeText: (id: string) => string,
): SteamMenu {
  const resolveRef = (ref: NonNullable<BoundMenu['variantNoteRefs']>[number]) =>
    ref.kind === 'route' ? routeText(ref.routeId) : resolveChoiceLabel(values, nodeIndex, ref)!
  const rawNote = menu.noteId ? text(values, menu.noteId) : null
  const noteSegments =
    rawNote && menu.noteRefs && /\{\d+\}/.test(rawNote)
      ? parseSelectTemplate(rawNote, menu.noteRefs, resolveRef)
      : undefined
  const rawVariantNote = menu.variantNoteId ? text(values, menu.variantNoteId) : null
  const variantNoteSegments =
    rawVariantNote && menu.variantNoteRefs
      ? parseSelectTemplate(rawVariantNote, menu.variantNoteRefs, resolveRef)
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
  nodeIndex: ReadonlyMap<string, { text: string }> | undefined,
  exits: Record<string, string>,
  core: Record<string, string>,
): SteamMenus {
  const routeText = routeTextResolver(core)
  return {
    nodes: Object.fromEntries(
      Object.entries(table.nodes).map(([id, node]) => [
        id,
        {
          ...node,
          returnLabels: node.returnMenuId
            ? table.menus[node.returnMenuId].choices.map(
                (choice) => `${choice.index + 1} ${text(values, choice.textId!)}`,
              )
            : undefined,
          scriptNote: node.scriptNoteId ? text(values, node.scriptNoteId) : null,
        },
      ]),
    ),
    menus: boundMenus(table).map((menu) => localizeMenu(menu, values, nodeIndex, exits, routeText)),
  }
}
