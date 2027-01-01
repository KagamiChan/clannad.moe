import { findRouteCommit, menuHints } from '@clannad/core/menu-table'
import { nodeLabels, routeIdForBadge, routeTextResolver } from '@clannad/core/node-labels'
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
import { endingExclusionRoute, optionEndingExclusions, optionTopics } from '@clannad/core/option-events'
import { manifest } from '@clannad/core/manifest-data'
import {
  boundMenus,
  choiceParents,
  type AvailabilityRole,
  type BoundMenu,
  type MenuTable,
} from '@clannad/core/menu-table'
import type {
  CommentSelectRef,
  CommentSelectSegment,
  ConditionFormula,
  GraphNode,
  GuidanceRule,
  RouteGuidance,
  NeutralComment,
  OptionEventLinks,
  NeutralSection,
  NodeIndexEntry,
  Section,
} from '@clannad/core/types'
import {
  resolveChoiceLabel,
  resolveChoiceRefText,
  resolveCommentTitle,
  resolveNodeLabel,
} from '@clannad/core/choice-ref'
import { classifyDetailNode, type SemanticNodeKind } from '@clannad/core/node-schema'
import { parseSelectTemplate, selectSegmentText } from './comment-template.ts'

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
      availabilityRole?: AvailabilityRole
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

export function menuChoiceSignature(menu: SteamMenu) {
  const byIndex = (a: SteamChoice, b: SteamChoice) => a.index - b.index
  return JSON.stringify([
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
}

export function deduplicateVisibleMenus(menus: SteamMenu[]): SteamMenu[] {
  if (menus.length < 2) return menus
  const seen = new Set<string>()
  return menus.filter((menu) => {
    const signature = JSON.stringify([
      menu.parentId,
      menu.role,
      menu.role === 'live-choice' ? (menu.prompt ?? '') : '',
      menu.note ?? '',
      menu.role === 'live-choice' || menu.variants?.length ? (menu.variantNote ?? '') : '',
      menuChoiceSignature(menu),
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
  nodeIndex?: ReadonlyMap<
    string,
    {
      text: string
      parentId?: string
      choiceRef?: GraphNode['choiceRef']
      sourceKind?: GraphNode['sourceKind']
      endingMeta?: GraphNode['endingMeta']
    }
  >
  routeText?: (routeId: string) => string
  core?: Readonly<Record<string, string>>
  lang?: LangKey
  eventMarks?: readonly string[]
  optionLinks?: OptionEventLinks
}

function selectRefText(ref: CommentSelectRef, context: CommentContext): string {
  if (ref.kind === 'node') return resolveNodeLabel(context.nodeIndex, ref) ?? ''
  return context.routeText?.(ref.routeId) ?? ref.routeId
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
  const summary = comment.summaryId ? text(values, comment.summaryId) : ''
  const caution = comment.cautionId ? text(values, comment.cautionId) : ''
  return {
    title: resolveCommentTitle(values, comment, nodeText),
    summary,
    summarySegments: optionalSegments(summary),
    caution,
    cautionSegments: optionalSegments(caution),
    selectSegments: comment.selectId ? segmentsFor(text(values, comment.selectId)) : [],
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
      ...(group.eventNoteId ? eventNote(group.eventNoteId) : optionNote(group, context)),
    })),
  }
}

function renderTemplateSegments(
  template: string,
  slots: readonly (CommentSelectSegment | CommentSelectSegment[])[],
): CommentSelectSegment[] {
  const segments: CommentSelectSegment[] = []
  let cursor = 0
  for (const match of template.matchAll(/\{(\d+)\}/g)) {
    const start = match.index ?? 0
    if (start > cursor) segments.push({ kind: 'text', text: template.slice(cursor, start) })
    const slot = slots[Number(match[1])]
    if (Array.isArray(slot)) segments.push(...slot)
    else if (slot) segments.push(slot)
    cursor = start + match[0].length
  }
  if (cursor < template.length) segments.push({ kind: 'text', text: template.slice(cursor) })
  return segments
}

function joinSegmentLists(lists: readonly CommentSelectSegment[][], separator: string): CommentSelectSegment[] {
  const out: CommentSelectSegment[] = []
  for (let i = 0; i < lists.length; i++) {
    if (i > 0) out.push({ kind: 'text', text: separator })
    out.push(...lists[i])
  }
  return out
}

function routeSegmentFor(
  routeKey: string,
  core: Readonly<Record<string, string>>,
  routeText?: (routeId: string) => string,
): CommentSelectSegment {
  const routeId = routeIdForBadge(routeKey)
  return {
    kind: 'ref',
    ref: { kind: 'route', routeId },
    text: (routeText ?? routeTextResolver(core))(routeId),
  }
}

function nodeSegmentFor(ref: { sectionId: string; nodeId: string }, context: CommentContext): CommentSelectSegment {
  return {
    kind: 'ref',
    ref: { kind: 'node', sectionId: ref.sectionId, nodeId: ref.nodeId },
    text: resolveNodeLabel(context.nodeIndex, ref) ?? '',
  }
}

function optionNote(group: NeutralComment['optionGroups'][number], context: CommentContext) {
  const { core, optionLinks = manifest.assets!.optionLinks! } = context
  if (!core) return { eventNote: '' }
  const topics = optionTopics(group, context.eventMarks)
  if (topics.includes('Impression')) {
    return { eventNote: core['formula.atLeastPoint'].replace('{event}', core['event.Impression.label']) }
  }
  const literal = (text: string): CommentSelectSegment => ({ kind: 'text', text })
  const link = (key: (typeof topics)[number]): CommentSelectSegment | CommentSelectSegment[] => {
    if (key === 'Baseball') return literal(core['option.baseball'])
    if (key === 'Basketball' || key === 'Impression') return literal(core['event.' + key + '.label'])
    const ref = nodeSegmentFor(optionLinks[key], context)
    return key === 'Storage' ? renderTemplateSegments(core['option.storage'], [ref]) : ref
  }
  const clauses: CommentSelectSegment[][] = []
  const add = (key: string, ...slots: (CommentSelectSegment | CommentSelectSegment[])[]) =>
    clauses.push(renderTemplateSegments(core['option.' + key], slots))
  const required = new Set<string>(
    group.eventRoles?.filter((role) => role.role !== 'alternative').map((role) => role.event),
  )
  const affected: CommentSelectSegment[][] = []
  const possible: CommentSelectSegment[][] = []
  const certain: CommentSelectSegment[][] = []
  const people = group.participants?.map((actor) => core['badge.' + actor + '.label']).join(core['option.peopleSep'])
  for (const topic of topics) {
    const event = topic === 'Storage' ? 'Spell' : topic
    if (event === 'Graduation' || required.has(event) || group.sistersScene) continue
    const label = link(topic)
    if (event === 'Master' && group.participants?.includes('fuko')) {
      add('starts', label)
      continue
    }
    // Meeting Nagisa adds hits by Tomoyo. It does not make Nagisa an attacker.
    const indirect = !people || (event === '64HIT' && group.participants?.includes('nagisa'))
    const list = indirect ? affected : group.appearances?.some((mark) => mark === event) ? certain : possible
    list.push(Array.isArray(label) ? label : [label])
  }
  const list = (items: CommentSelectSegment[][]) => {
    const sep = core['hint.listSep']
    if (items.length < 2 || context.lang !== 'en') return joinSegmentLists(items, sep)
    return joinSegmentLists([joinSegmentLists(items.slice(0, -1), sep), items.at(-1)!], core['option.peopleSep'])
  }
  if (affected.length) add('affects', list(affected))
  if (people && possible.length) add('candidate', literal(people), list(possible))
  if (people && certain.length) add('appears', literal(people), list(certain))
  if (group.sistersScene) add('sisters.' + group.sistersScene, link('Storage'), link('FakeGF'))
  if (group.graduationGuest && !required.has('Graduation')) {
    const certainty = group.appearances?.includes('Graduation') ? 'Confirmed' : ''
    add('graduation.' + group.graduationGuest + certainty, link('Graduation'))
  }
  for (const role of group.eventRoles ?? []) {
    if (role.role === 'alternative') {
      const via = nodeSegmentFor(role.bypass, context)
      if (group.graduationGuest === 'koukoStory') add('bypass.school', via)
      else {
        const parent = context.nodeIndex?.get(role.bypass.nodeId)?.parentId
        if (!parent) continue
        const menu = nodeSegmentFor({ sectionId: role.bypass.sectionId, nodeId: parent }, context)
        add('bypass.' + role.event, menu, via)
      }
    } else if (role.event === 'Graduation') add('requiredRecruitment', link('Graduation'))
    else add(role.role, link(role.event))
  }
  const eventNoteSegments = joinSegmentLists(clauses, '\n')
  return { eventNote: selectSegmentText(eventNoteSegments), eventNoteSegments }
}

function formatSimpleCondition(
  formula: ConditionFormula,
  context: CommentContext,
  core: Readonly<Record<string, string>>,
  negative = false,
): CommentSelectSegment[] {
  if (formula.kind === 'not') {
    return formatSimpleCondition(formula.expr, context, core, !negative)
  }
  if (formula.kind === 'picked' || formula.kind === 'observed') {
    const key = negative ? 'hint.cond.notPicked' : 'hint.cond.picked'
    return renderTemplateSegments(core[key] ?? '{0}', [nodeSegmentFor(formula.ref, context)])
  }
  if (formula.kind === 'all' || formula.kind === 'any') {
    const disjunctive = negative ? formula.kind === 'all' : formula.kind === 'any'
    const sep = disjunctive ? (core['hint.orSep'] ?? core['hint.listSep'] ?? ', ') : (core['hint.andSep'] ?? ' & ')
    return joinSegmentLists(
      formula.items.map((item) => formatSimpleCondition(item, context, core, negative)),
      sep,
    )
  }
  return []
}

function deriveDeadlineHint(
  section: NeutralSection,
  node: NeutralSection['nodes'][number],
  label: (item: NeutralSection['nodes'][number]) => string,
  context: CommentContext,
  core: Readonly<Record<string, string>>,
): CommentSelectSegment[] | undefined {
  const deadlines = node.routeDeadlines
  if (!deadlines?.length) return undefined
  const byId = new Map(section.nodes.map((item) => [item.id, item]))
  const lines: CommentSelectSegment[][] = []
  for (const dl of deadlines) {
    const choiceNode = byId.get(dl.choiceId)
    const choiceSeg: CommentSelectSegment = {
      kind: 'ref',
      ref: { kind: 'node', sectionId: section.sectionId, nodeId: dl.choiceId },
      text: label(choiceNode!),
    }
    const followUpNode = dl.followUpId ? byId.get(dl.followUpId) : undefined
    const choiceSegs: CommentSelectSegment[] = followUpNode
      ? [
          choiceSeg,
          { kind: 'text', text: ' → ' },
          {
            kind: 'ref',
            ref: { kind: 'node', sectionId: section.sectionId, nodeId: followUpNode.id },
            text: label(followUpNode),
          },
        ]
      : [choiceSeg]
    const routeSeg = routeSegmentFor(dl.route, core, context.routeText)
    if (dl.kind === 'hasLaterChance' && dl.laterMenu) {
      const laterSeg = nodeSegmentFor(dl.laterMenu, context)
      const date = (sectionId: string): CommentSelectSegment => ({
        kind: 'text',
        text: core[`section.${sectionId}.title`],
      })
      if (dl.when) {
        const condSegs = formatSimpleCondition(dl.when, context, core)
        const tmpl = core['hint.deadline.hasLaterChanceWhen']
        if (tmpl)
          lines.push(
            renderTemplateSegments(tmpl, [choiceSegs, routeSeg, laterSeg, condSegs, date(dl.laterMenu.sectionId)]),
          )
      } else {
        const tmpl = core['hint.deadline.hasLaterChance']
        if (tmpl)
          lines.push(
            renderTemplateSegments(tmpl, [
              choiceSegs,
              routeSeg,
              laterSeg,
              date(dl.laterMenu.sectionId),
              date(section.sectionId),
            ]),
          )
      }
      if (dl.lockoutBranch) {
        const ref = context.nodeIndex?.get(dl.lockoutBranch.nodeId)?.choiceRef
        const earlier = ref && byId.get(ref.nodeId)
        const menu = section.edges.find((edge) => edge.to === ref?.nodeId)?.from
        if (earlier && menu) {
          const link = (item: NeutralSection['nodes'][number]): CommentSelectSegment => ({
            kind: 'ref',
            ref: { kind: 'node', sectionId: section.sectionId, nodeId: item.id },
            text: label(item),
          })
          lines.push(
            renderTemplateSegments(core['hint.deadline.lockout'], [
              link(byId.get(menu)!),
              link(earlier),
              date(dl.lockoutBranch.sectionId),
              routeSeg,
            ]),
          )
        }
      }
    } else if (dl.kind === 'lastChance') {
      if (dl.when) {
        const condSegs = formatSimpleCondition(dl.when, context, core)
        const tmpl = core['hint.deadline.lastChanceWhen']
        if (tmpl) lines.push(renderTemplateSegments(tmpl, [choiceSegs, routeSeg, condSegs]))
      } else {
        const tmpl = core['hint.deadline.lastChance']
        if (tmpl) lines.push(renderTemplateSegments(tmpl, [choiceSegs, routeSeg]))
      }
    }
  }
  if (!lines.length) return undefined
  if (lines.length === 1) return lines[0]
  return joinSegmentLists(lines, '\n')
}

type AsideEntry = { text: string; segments?: CommentSelectSegment[]; choiceId?: string }

const sectionRouteById = new Map(
  manifest.routes.flatMap((route) => route.sections.map((item) => [item.sectionId, route.id] as const)),
)
const routeForSection = (sectionId: string) => sectionRouteById.get(sectionId)

function deriveEndingExclusionAsides(
  section: NeutralSection,
  node: NeutralSection['nodes'][number],
  label: (item: NeutralSection['nodes'][number]) => string,
  context: CommentContext,
  core: Readonly<Record<string, string>>,
  parent?: NeutralSection['nodes'][number],
): AsideEntry[] {
  const exclusions = node.kind === 'option' ? optionEndingExclusions(node, parent) : node.endingExclusions
  if (!exclusions?.length) return []
  const byId = new Map(section.nodes.map((item) => [item.id, item]))
  const listSep = core['hint.listSep'] ?? ', '
  const entries: AsideEntry[] = []
  for (const ex of exclusions) {
    if (ex.when) continue
    const routeId = endingExclusionRoute(ex, section.route, routeForSection)
    const routeSeg = routeId ? routeSegmentFor(routeId, core, context.routeText) : undefined
    const excludedSegs = joinSegmentLists(
      ex.excludedTargets.map((ref) => [nodeSegmentFor(ref, context)]),
      listSep,
    )
    const reachableSegs = ex.reachableTargets.length
      ? joinSegmentLists(
          ex.reachableTargets.map((ref) => [nodeSegmentFor(ref, context)]),
          listSep,
        )
      : undefined
    let segments: CommentSelectSegment[] | undefined
    if (ex.choiceId && node.kind !== 'option') {
      const choiceNode = byId.get(ex.choiceId)
      const choiceSeg: CommentSelectSegment = {
        kind: 'ref',
        ref: { kind: 'node', sectionId: section.sectionId, nodeId: ex.choiceId },
        text: label(choiceNode!),
      }
      const tmpl = reachableSegs ? core['hint.endingExclusion.choice'] : core['hint.endingExclusion.choiceOnly']
      if (tmpl) {
        segments = renderTemplateSegments(
          tmpl,
          reachableSegs
            ? [choiceSeg, routeSeg ?? [], excludedSegs, reachableSegs]
            : [choiceSeg, routeSeg ?? [], excludedSegs],
        )
      }
    } else if (reachableSegs && routeSeg) {
      const tmpl = core['hint.endingExclusion.option']
      if (tmpl) segments = renderTemplateSegments(tmpl, [routeSeg, excludedSegs, reachableSegs])
    } else if (reachableSegs) {
      const tmpl = core['hint.endingExclusion.optionReachable']
      if (tmpl) segments = renderTemplateSegments(tmpl, [excludedSegs, reachableSegs])
    } else {
      const tmpl = core['hint.endingExclusion.optionOnly']
      if (tmpl) segments = renderTemplateSegments(tmpl, [routeSeg ?? [], excludedSegs])
    }
    if (segments?.length) entries.push({ text: selectSegmentText(segments), segments, choiceId: ex.choiceId })
  }
  return entries
}

function deriveEndingExclusionCaution(
  section: NeutralSection,
  node: NeutralSection['nodes'][number],
  context: CommentContext,
  core: Readonly<Record<string, string>>,
): { text: string; segments: CommentSelectSegment[] } | undefined {
  const ex = node.endingExclusions?.find((item) => item.when)
  if (!ex?.when) return undefined
  const tmpl = core['hint.endingExclusion.when']
  if (!tmpl) return undefined
  const listSep = core['hint.listSep'] ?? ', '
  const condSegs = formatSimpleCondition(ex.when, context, core)
  const routeId = endingExclusionRoute(ex, section.route, routeForSection)
  const routeSeg = routeId ? routeSegmentFor(routeId, core, context.routeText) : []
  const excludedSegs = joinSegmentLists(
    ex.excludedTargets.map((ref) => [nodeSegmentFor(ref, context)]),
    listSep,
  )
  const segments = renderTemplateSegments(tmpl, [condSegs, routeSeg, excludedSegs])
  return segments.length ? { text: selectSegmentText(segments), segments } : undefined
}

function deriveRouteCommitHint(
  section: NeutralSection,
  node: NeutralSection['nodes'][number],
  label: (item: NeutralSection['nodes'][number]) => string,
  core: Readonly<Record<string, string>>,
  routeText?: (routeId: string) => string,
): CommentSelectSegment[] | undefined {
  const commit = findRouteCommit(section, node)
  if (!commit) return undefined
  const optionSegment: CommentSelectSegment = {
    kind: 'ref',
    ref: { kind: 'node', sectionId: section.sectionId, nodeId: commit.option.id },
    text: label(commit.option),
  }
  const routeSegment = routeSegmentFor(commit.routeId, core, routeText)
  const publicSegment = routeSegmentFor('public', core, routeText)
  const key = commit.exitsOthers ? 'hint.routeCommitExclusive' : 'hint.routeCommit'
  const template = core[key]
  if (!template) return undefined
  return renderTemplateSegments(template, [optionSegment, routeSegment, publicSegment])
}

export type SectionLocale = {
  values: Record<string, string>
  references: Record<string, NodeIndexEntry & { parentId?: string; sourceKind: Section['nodes'][number]['sourceKind'] }>
  externalLabels: Section['externalLabels']
  liveMenuIds: string[]
  visibleScriptNoteIds?: string[]
  choiceIds: string[]
  derivedAsides?: Record<string, string[]>
  routeRules?: Record<string, RouteGuidance>
}

export function localizeSectionChunk(
  section: NeutralSection,
  locale: SectionLocale,
  lang: LangKey,
  core: Readonly<Record<string, string>>,
  eventMarks: readonly string[],
) {
  return localizeSection({ ...section, externalLabels: locale.externalLabels }, locale.values, {
    liveMenuIds: locale.liveMenuIds,
    visibleScriptNoteIds: locale.visibleScriptNoteIds,
    choices: new Set(locale.choiceIds),
    derivedAsides: locale.derivedAsides,
    routeRules: locale.routeRules,
    lang,
    nodeIndex: new Map(Object.entries(locale.references)),
    core,
    routeText: routeTextResolver(core),
    eventMarks,
  })
}

export function localizeSection(
  section: NeutralSection,
  values: Record<string, string>,
  context: CommentContext & {
    liveMenuIds?: string[]
    visibleScriptNoteIds?: string[]
    choices?: ReadonlySet<string | null>
    derivedAsides?: Readonly<Record<string, readonly string[]>>
    routeRules?: Readonly<Record<string, RouteGuidance>>
  } = {},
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
  const loops = menuHints(section)
  function loopHint(id: string) {
    const hint = loops.get(id)
    if (!hint) return
    const template = text(core, 'loop.' + hint.kind)
    switch (hint.kind) {
      case 'reduced':
        return renderTemplateSegments(template, [pathLink(hint.exit), ...hint.detours.map(pathLink)])
      case 'master':
        return renderTemplateSegments(template, [])
      case 'return':
        return renderTemplateSegments(template, [hint.date, hint.event, hint.menu].map(pathLink))
      case 'search':
        return renderTemplateSegments(template, [
          pathLink(hint.menu),
          { kind: 'text', text: String(hint.rooms) },
          ...[hint.check, hint.choice, hint.yes, hint.no].map(pathLink),
        ])
    }
  }
  const quizAsides = new Map<string, string[]>()
  const quizOwners = new Map<
    string,
    {
      rules: GuidanceRule[]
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
    const rules: GuidanceRule[] = (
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
    visibleScriptNoteIds: context.visibleScriptNoteIds,
    sectionId: section.sectionId,
    externalLabels: section.externalLabels,
    route: section.route,
    title: text(core, 'section.' + section.sectionId + '.title', section.sectionId),
    subtitle: section.subtitle,
    nodes: section.nodes.map((node) => {
      const nodeText = label(node)
      let formulaRules: GuidanceRule[] | undefined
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
      const derivedIds = context.derivedAsides?.[node.id] ?? []
      const asideEntries: AsideEntry[] = [
        ...[...node.asideNoteIds.map((id) => text(values, id)), ...derivedIds.map((id) => text(core, id))]
          .filter(Boolean)
          .map((raw) => {
            if (!/\{\d+\}/.test(raw)) return { text: raw, segments: undefined }
            const segments = parseSelectTemplate(raw, asideRefs ?? [], (ref) => selectRefText(ref, context))
            return { text: selectSegmentText(segments), segments }
          }),
        ...(quizAsides.get(node.id) ?? []).map((raw) => ({ text: raw, segments: undefined })),
      ]
      const { rules, summary, select, caution, retry, aside } = context.routeRules?.[node.id] ?? {}
      asideEntries.push(
        ...deriveEndingExclusionAsides(
          section,
          node,
          label,
          context,
          core,
          node.kind === 'option' ? parent(node.id) : undefined,
        ),
      )
      if (aside) asideEntries.push({ text: selectSegmentText(aside), segments: aside })
      const asideNotes = asideEntries.map((entry) => entry.text)
      const asideNoteSegments = asideEntries.some((entry) => entry.segments)
        ? asideEntries.map((entry) => entry.segments)
        : undefined
      const localizedComment = localizeComment(node.comment, values, context, nodeText)
      const derivedQuiz = quizOwners.get(node.id)
      let comment =
        derivedQuiz && localizedComment
          ? {
              ...localizedComment,
              caution: derivedQuiz.caution || localizedComment.caution,
              cautionSegments: derivedQuiz.cautionSegments ?? localizedComment.cautionSegments,
            }
          : localizedComment
      function ensureComment() {
        return (comment ??= {
          title: nodeText,
          summary: '',
          caution: '',
          selectSegments: [],
          events: [],
          eventNote: '',
          optionGroups: [],
        })
      }
      if (rules?.length) ensureComment()
      if (summary) {
        const target = ensureComment()
        target.summary = selectSegmentText(summary)
        target.summarySegments = summary
      }
      if (caution) {
        const target = ensureComment()
        target.caution = selectSegmentText(caution)
        target.cautionSegments = caution
      }
      if (select) ensureComment().selectSegments = select
      else if (!node.comment?.selectId) {
        const derivedSegments =
          loopHint(node.id) ??
          deriveDeadlineHint(section, node, label, context, core) ??
          deriveRouteCommitHint(section, node, label, core, context.routeText)
        if (derivedSegments?.length) ensureComment().selectSegments = derivedSegments
      }
      if (!comment?.caution && node.endingExclusions?.some((item) => item.when)) {
        const derivedCaution = deriveEndingExclusionCaution(section, node, context, core)
        if (derivedCaution) {
          const target = ensureComment()
          target.caution = derivedCaution.text
          target.cautionSegments = derivedCaution.segments
        }
      }
      return {
        ...base,
        jumps: jumps.map((jump) => (jump.kind === 'retry' && retry ? { ...jump, retry } : jump)),
        ...nodeLabels({ endingMeta }, values, context.nodeIndex?.get(node.id)?.endingMeta),
        derivedRules:
          formulaRules && rules ? [...formulaRules, ...rules] : (formulaRules ?? derivedQuiz?.rules ?? rules),
        sourceKind: context.nodeIndex?.get((node.choiceRef ?? node.conditionRef)?.nodeId ?? '')?.sourceKind,
        optionStyle:
          node.kind === 'option' && context.choices ? optionStyle(section, node.id, context.choices) : undefined,
        text: nodeText,
        asideNotes,
        asideNoteSegments,
        asideChoiceIds: asideEntries.some((entry) => entry.choiceId)
          ? asideEntries.map((entry) => entry.choiceId)
          : undefined,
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
  const exit = menu.choices.find((c) => c.outcome?.kind === 'exit')
  if (exit) {
    const label = resolveChoiceLabel(values, nodeIndex, exit)!
    noteSegments = renderTemplateSegments(text(core, 'loop.prankExit'), [{ kind: 'text', text: label }])
  } else if (menu.choices.some((c) => c.outcome?.kind === 'advance')) {
    noteSegments = [{ kind: 'text', text: text(core, 'loop.prankSpecial') }]
  }
  if (!rawNote && menu.alternatePrompts?.length && nodeIndex) {
    const parts: CommentSelectSegment[] = []
    const prefix = core['formula.altPrompt'] ?? ''
    const colon = lang === 'en' ? ': ' : '：'
    menu.alternatePrompts.forEach((alt, i) => {
      if (i > 0) parts.push({ kind: 'text', text: '\n' })
      if ('returnNextMenuId' in alt) {
        // All consecutive search menus share this guard and its verified destinations.
        const key = alt.returnGuard.taken ? 'formula.inviteMisae' : 'formula.skipMisae'
        parts.push(...formatAvailabilityFormula(alt.availability, lang, nodeIndex, core))
        parts.push({ kind: 'text', text: ' → ' + text(core, key) })
        return
      }
      const prompt = text(values, alt.promptId)
      if (menu.promptId && prompt === text(values, menu.promptId)) {
        parts.push({ kind: 'text', text: text(core, 'formula.samePrompt') })
        return
      }
      if (prefix) parts.push({ kind: 'text', text: prefix })
      parts.push(...formatAvailabilityFormula(alt.availability, lang, nodeIndex, core))
      parts.push({ kind: 'text', text: colon + prompt })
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
        let scriptNoteSegments: CommentSelectSegment[] | undefined
        if (node.availability && enrichedIndex) {
          const segments: CommentSelectSegment[] = formatAvailabilityFormula(
            node.availability,
            lang,
            enrichedIndex,
            core,
          )
          const targetId = node.restoreCandidate ?? node.availabilityTarget
          if (targetId) {
            const target = enrichedIndex.get(targetId)
            const label = node.restoreCandidate ? text(core, 'formula.restoreCandidate') : target?.text
            if (label) {
              segments.push({ kind: 'text', text: ' → ' })
              segments.push(
                target?.sectionId
                  ? {
                      kind: 'ref',
                      ref: { kind: 'node', sectionId: target.sectionId, nodeId: targetId },
                      text: label,
                    }
                  : { kind: 'text', text: label },
              )
            }
          }
          segments.push({ kind: 'text', text: period })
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
            scriptNote: scriptNoteSegments ? selectSegmentText(scriptNoteSegments) : null,
            scriptNoteSegments,
            scriptNoteDerived: Boolean(scriptNoteSegments) || undefined,
            availabilityRole: node.availabilityRole,
          },
        ]
      }),
    ),
    menus: boundMenus(table).map((menu) =>
      localizeMenu(menu, values, enrichedIndex, exits, routeText, lang, core, scopeFormulas),
    ),
  }
}

export function hasScriptNote(note: ReturnType<typeof visibleScriptNote>) {
  return Boolean(note.scriptNote || note.scriptNoteSegments?.length)
}

export function visibleScriptNote(
  section: Section,
  node: GraphNode,
  detail: SteamMenus['nodes'][string] | undefined,
  semanticKind?: SemanticNodeKind,
): { scriptNote?: string; scriptNoteSegments?: CommentSelectSegment[] } {
  if (!detail?.scriptNote && !detail?.scriptNoteSegments?.length) return {}
  if (!detail.scriptNoteDerived || detail.availabilityRole === 'side-effect') {
    return { scriptNote: detail.scriptNote ?? undefined, scriptNoteSegments: detail.scriptNoteSegments }
  }
  const liveMenuIds = new Set(section.liveMenuIds)
  const kind = semanticKind ?? classifyDetailNode(node, section, liveMenuIds).semanticKind
  const scriptNoteNodeIds = (detail.scriptNoteSegments ?? []).flatMap((seg) =>
    seg.kind === 'ref' && seg.ref.kind === 'node' ? [seg.ref.nodeId] : [],
  )
  const selectNodeIds = new Set(
    (node.comment?.selectSegments ?? []).flatMap((seg) =>
      seg.kind === 'ref' && seg.ref.kind === 'node' ? [seg.ref.nodeId] : [],
    ),
  )
  const coveredSelectNodeIds = new Set(selectNodeIds)
  if (selectNodeIds.size > 0) {
    coveredSelectNodeIds.add(node.id)
    for (const edge of section.edges) {
      if (liveMenuIds.has(edge.from) && selectNodeIds.has(edge.to)) {
        coveredSelectNodeIds.add(edge.from)
      }
    }
  }
  const selectCoversDerivedScriptNote =
    kind === 'choice-menu' &&
    scriptNoteNodeIds.length > 0 &&
    scriptNoteNodeIds.every((id) => coveredSelectNodeIds.has(id))
  const hasRules = Boolean(node.derivedRules?.length)
  const hidden = Boolean(
    (kind === 'condition-branch' && !detail.availabilityRole) ||
    node.formulaRef ||
    (!node.conditionFormula && hasRules) ||
    (detail.availabilityRole === 'condition-summary' && hasRules) ||
    selectCoversDerivedScriptNote,
  )
  return hidden ? {} : { scriptNote: detail.scriptNote ?? undefined, scriptNoteSegments: detail.scriptNoteSegments }
}
