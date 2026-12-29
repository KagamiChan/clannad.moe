import { resolveConditionBasis } from '@clannad/core/condition-formula'
import { counterFlags } from '@clannad/core/manifest-data'
import { isDrawnEdge } from '@clannad/core/menu-table'
import { classifyDetailNode, type SemanticNodeKind } from '@clannad/core/node-schema'
import { isReplay, visualKind, type CardKind } from './node-schema.ts'
import {
  deduplicateVisibleMenus,
  menusForNode,
  visibleScriptNote,
  type SteamMenu,
  type SteamMenus,
} from './localize-guide.ts'
import { reducedParent } from './card-slots.ts'
import { buildOptionAttribution, hasRemainingCommentBody, type OptionAttribution } from '@clannad/core/option-events'
import { computeLayout, contractHiddenNodes } from './layout.ts'
import { localeSeparator, type Lang } from '@clannad/core/language'
import type { ChoiceRef, CommentSelectSegment, GraphNode, GuidanceRule, Section } from '@clannad/core/types'
import type { ActiveSavePoint } from './save-points.ts'

export function hasNonCautionCommentBody(
  node: GraphNode,
  pathGroups: NonNullable<GraphNode['comment']>['optionGroups'],
  includeMarks = false,
): boolean {
  const comment = node.comment
  if (!comment) return false
  return hasRemainingCommentBody({ ...node, comment: { ...comment, caution: '' } }, pathGroups, includeMarks)
}

export function distinctNoteTitle(node: GraphNode) {
  const title = node.comment?.title
  return title && title !== node.text ? title : undefined
}

export function historyLabel(
  heading: string,
  parent: string | undefined,
  question: string,
  confirmed?: { colon: string; answer: string },
  lang: Lang = 'en',
) {
  const title = heading + localeSeparator(lang) + (parent ? parent + ' → ' : '') + question
  return confirmed ? title + confirmed.colon + confirmed.answer + ' ×' : title
}

export function sourceKind(target: { kind: string }, liveChoice: boolean) {
  return target.kind === 'quit' ? 'ui_source_ending' : liveChoice ? 'ui_condition_source' : 'ui_source_event'
}

export type NoteFact = { id: string; text: string; segments?: CommentSelectSegment[] }

export type SiblingScopePriority = 'primary' | 'secondary' | 'none'

export type SiblingVariantNote = {
  text: string
  segments?: CommentSelectSegment[]
}

export type SiblingMenuGroup = {
  key: string
  choices: Pick<SteamMenu['choices'][number], 'index' | 'text' | 'nodeId'>[]
  variantNotes: SiblingVariantNote[]
  scopePriority: SiblingScopePriority
}

type CommentOptionGroup = NonNullable<GraphNode['comment']>['optionGroups'][number]

export type OptionPathOwner = 'option' | 'sibling-path'
export type OptionPathScope = 'starts-here' | 'passes-through' | 'sibling-only'
export type DisplayPriority = 'primary' | 'secondary'

export type ScopedOptionPath = {
  group: CommentOptionGroup
  owner: OptionPathOwner
  scope: OptionPathScope
  priority: DisplayPriority
}

export type ParentMenuNotes = {
  owner: 'parent-menu'
  priority: 'secondary'
  node: GraphNode
  optionPaths: ScopedOptionPath[]
  otherMenuPaths: ScopedOptionPath[]
  hasMenuNotes: boolean
  hasCaution: boolean
  hasDisclosure: boolean
}

function classifyParentMenuNotes(
  parent: GraphNode,
  option: GraphNode,
  attribution: OptionAttribution,
): ParentMenuNotes | undefined {
  const comment = parent.comment
  if (!comment) return undefined
  const parentPaths = attribution.pathGroupsByParent.get(parent.id) ?? []
  const optionPaths: ScopedOptionPath[] = []
  const otherMenuPaths: ScopedOptionPath[] = []
  for (const group of parentPaths) {
    const step = group.choices.findIndex((choice) => choice.ref?.nodeId === option.id)
    if (step === 0) {
      optionPaths.push({ group, owner: 'option', scope: 'starts-here', priority: 'primary' })
    } else {
      otherMenuPaths.push({
        group,
        owner: 'sibling-path',
        scope: step > 0 ? 'passes-through' : 'sibling-only',
        priority: 'secondary',
      })
    }
  }
  const hasMenuNotes = hasRemainingCommentBody(parent, [], false)
  const hasDisclosure = hasMenuNotes || otherMenuPaths.length > 0
  if (!optionPaths.length && !hasDisclosure) return undefined
  return {
    owner: 'parent-menu',
    priority: 'secondary',
    node: parent,
    optionPaths,
    otherMenuPaths,
    hasMenuNotes,
    hasCaution: Boolean(comment.caution),
    hasDisclosure,
  }
}

type FactContext = {
  attribution: OptionAttribution
  steamMenus?: SteamMenus | null
  nodeIndex?: ReadonlyMap<string, { sectionId: string; text: string }>
  skipExplanation: (
    node: GraphNode,
    index: NonNullable<FactContext['nodeIndex']>,
    lang: Lang,
  ) =>
    | {
        source: ChoiceRef
        heading: string
        summary: string
        rules: GuidanceRule[]
      }
    | undefined
}

export function retryRuleFor(node: GraphNode) {
  for (const jump of node.jumps) {
    if (jump.kind === 'retry' && jump.retry)
      return { parentId: jump.target.nodeId, kind: jump.retry.kind, trigger: jump.retry.text }
  }
}

export function attachRetryOutcomes(menus: SteamMenu[], nodes: readonly GraphNode[]): SteamMenu[] {
  const retries = new Map<string, NonNullable<GraphNode['jumps'][number]['retry']>>()
  for (const item of nodes) {
    const rule = item.jumps.find((jump) => jump.kind === 'retry' && jump.retry)?.retry
    if (rule) retries.set(item.id, rule)
  }
  if (!retries.size) return menus
  return menus.map((menu) => ({
    ...menu,
    choices: menu.choices.map((choice) => {
      if (choice.outcome || !choice.nodeId) return choice
      const rule = retries.get(choice.nodeId)
      return rule ? { ...choice, outcome: { kind: rule.kind, text: rule.text } } : choice
    }),
  }))
}

export function nodeFacts(section: Section, node: GraphNode, lang: Lang, context: FactContext) {
  const { attribution, steamMenus, nodeIndex, skipExplanation } = context
  const explanation = nodeIndex && skipExplanation(node, nodeIndex, lang)
  const liveMenuIds = new Set(section.liveMenuIds)
  const model = classifyDetailNode(node, section, liveMenuIds)
  const table = steamMenus?.menus ?? []
  const detail = steamMenus?.nodes[node.id]
  const menus = attachRetryOutcomes(menusForNode(node, table), section.nodes)
  const refs = detail?.menuRefs
  const referenced = refs?.length
    ? attachRetryOutcomes(
        deduplicateVisibleMenus(
          table.filter((menu) => menu.role === 'live-choice' && refs.includes(menu.scriptMenuId)),
        ),
        section.nodes,
      )
    : []
  const parentLiveMenus =
    model.semanticKind === 'choice-option'
      ? deduplicateVisibleMenus(
          table
            .filter((menu) => menu.role === 'live-choice' && menu.parentId === model.parent.id)
            .map(({ scriptMenuId, parentId, role, choices, variantNote, variantNoteSegments }) => ({
              variantNote,
              variantNoteSegments,
              scriptMenuId,
              parentId,
              role,
              choices: choices.map(({ index, text, nodeId }) => ({ index, text, nodeId })),
            })),
        )
      : []
  const parentLiveMenuCount = parentLiveMenus.length
  const parentMenus = parentLiveMenus.filter((menu) => menu.choices.some((choice) => choice.nodeId === node.id))
  const groupedSiblingMenus = new Map<
    string,
    {
      choices: Pick<SteamMenu['choices'][number], 'index' | 'text' | 'nodeId'>[]
      variantNotes: SiblingVariantNote[]
      seenVariantNotes: Set<string>
    }
  >()
  for (const menu of parentMenus) {
    const sortedChoices = [...menu.choices].sort((a, b) => a.index - b.index)
    const signature = JSON.stringify(sortedChoices.map((choice) => [choice.index, choice.text, choice.nodeId ?? '']))
    let group = groupedSiblingMenus.get(signature)
    if (!group) {
      group = { choices: sortedChoices, variantNotes: [], seenVariantNotes: new Set<string>() }
      groupedSiblingMenus.set(signature, group)
    }
    if (menu.variantNote && !group.seenVariantNotes.has(menu.variantNote)) {
      group.seenVariantNotes.add(menu.variantNote)
      group.variantNotes.push({
        text: menu.variantNote,
        segments: menu.variantNoteSegments,
      })
    }
  }
  const matchingMenuCount = parentMenus.length
  const groupCount = groupedSiblingMenus.size
  const siblingMenuGroups: SiblingMenuGroup[] = [...groupedSiblingMenus.entries()].map(([key, group]) => {
    const scopePriority: SiblingScopePriority =
      parentLiveMenuCount <= 1 || group.variantNotes.length === 0
        ? 'none'
        : groupCount > 1 || matchingMenuCount < parentLiveMenuCount
          ? 'primary'
          : groupCount === 1 && matchingMenuCount === parentLiveMenuCount && group.variantNotes.length > 1
            ? 'secondary'
            : 'none'
    return {
      key,
      choices: group.choices,
      variantNotes: group.variantNotes,
      scopePriority,
    }
  })
  const parentRetry = retryRuleFor(node)
  const { jumps } = node
  const returns = jumps.filter((jump) => jump.kind === 'menuReturn').map((jump) => jump.target)
  const parent = reducedParent(section, node)
  const reduced = parent && { id: node.id + ':reduced', parent }
  const targets = section.edges
    .filter((edge) => edge.from === node.id && isDrawnEdge(edge))
    .map((edge) => section.nodes.find((target) => target.id === edge.to)!)
  if (model.semanticKind === 'condition' && menus.length === 1) {
    const order = new Map(menus[0].choices.map((choice) => [choice.nodeId, choice.index]))
    if (targets.every((target) => target.choiceRef && order.has(target.choiceRef.nodeId)))
      targets.sort((a, b) => order.get(a.choiceRef!.nodeId)! - order.get(b.choiceRef!.nodeId)!)
  }
  const continuations = targets.map(({ id, skipBadge }) => ({ sectionId: section.sectionId, nodeId: id, skipBadge }))
  const paths = [...(attribution.pathGroupsByParent.get(node.id) ?? [])]
  if (paths.length > 1 && paths.every((group) => group.choices.length === 1)) {
    const order = menus.flatMap((menu) => menu.choices.map((choice) => choice.nodeId))
    paths.sort((a, b) => order.indexOf(a.choices[0].ref?.nodeId) - order.indexOf(b.choices[0].ref?.nodeId))
  }
  const attributed = attribution.attributedGroupsByNode.get(node.id) ?? []
  const eventMarks = paths.length ? [] : (attribution.eventMarksByNode.get(node.id) ?? [])
  const borrowed =
    model.semanticKind === 'choice-option' ? classifyParentMenuNotes(model.parent, node, attribution) : undefined
  const branch = model.semanticKind === 'condition-branch' ? model : undefined
  const target = node.conditionRef ?? branch?.source ?? explanation?.source
  // Formula skip sources are validated live menus. Direct references carry
  // the target classification even before the full index has loaded.
  const source =
    target &&
    ({
      id: node.id + ':source',
      target,
      kind: node.sourceKind ?? branch?.parent.sourceKind ?? 'ui_condition_source',
    } as const)
  const ending = node.endingMeta
  const notes: NoteFact[] = []
  if (ending?.guideNote)
    notes.push({ id: node.id + ':guideNote', text: ending.guideNote, segments: ending.guideNoteSegments })
  const comment = node.comment
  const asideNotes: NoteFact[] = (node.asideNotes ?? []).map((text, i) => ({
    id: node.id + ':aside:' + i,
    text,
    segments: node.asideNoteSegments?.[i],
  }))
  const owned = comment && { id: node.id + ':comment', comment }
  const readingNotes = [...asideNotes, ...notes]
  const commentSummary: NoteFact | undefined = owned?.comment.summary
    ? {
        id: owned.id + ':summary',
        text: owned.comment.summary,
        segments: owned.comment.summarySegments,
      }
    : undefined
  const caution = comment?.caution ? { text: comment.caution, segments: comment.cautionSegments } : undefined
  const supplement =
    model.semanticKind === 'condition' && comment
      ? { ...node, derivedRules: undefined, comment: { ...comment, selectSegments: [] } }
      : node
  const hasCommentNoteBody = hasNonCautionCommentBody(supplement, paths, false)
  const noteHeading = hasCommentNoteBody ? distinctNoteTitle(node) : undefined
  const rules = node.derivedRules?.map((rule, i) => ({ ...rule, id: node.id + ':rule:' + i }))
  const hint = owned?.comment.selectSegments.length
    ? { id: owned.id + ':hint', segments: owned.comment.selectSegments }
    : undefined
  const { scriptNote, scriptNoteSegments } = visibleScriptNote(section, node, detail, model.semanticKind)
  return {
    model,
    source,
    explanation,
    menus,
    refs,
    referenced,
    parentMenus,
    parentLiveMenuCount,
    siblingMenuGroups,
    reduced,
    continuations,
    returnLabels: detail?.returnLabels,
    returns,
    jumps,
    parentRetry,
    paths,
    attributed,
    eventMarks,
    borrowed,
    supplement,
    asideNotes,
    notes,
    readingNotes,
    commentSummary,
    hasCommentNoteBody,
    noteHeading,
    caution,
    scriptNote,
    scriptNoteSegments,
    events: comment && !comment.optionGroups.length ? [...attributed, comment] : attributed,
    hint,
    rules,
  }
}

export function displayKinds(data: Section) {
  const live = new Set(data.liveMenuIds)
  const result = new Map<string, CardKind>()
  for (const node of data.nodes) {
    const model = classifyDetailNode(node, data, live)
    result.set(node.id, visualKind(model, node))
  }
  return result
}

export type ConditionBasisKey = 'ui_detail_counter' | 'ui_detail_route' | 'ui_detail_aggregate' | 'ui_detail_guard'

export type OrbRequirement = Extract<NonNullable<GraphNode['progressRequirement']>, { kind: 'orbs' }>

export type ParentContextProjection =
  | {
      kind: 'choice-option'
      labelKey: 'ui_detail_menu'
      target: { sectionId: string; nodeId: string }
    }
  | {
      kind: 'condition-branch'
      labelKey: 'ui_detail_parent'
      target: { sectionId: string; nodeId: string }
    }
  | {
      kind: 'event'
      labelKey: 'ui_condition_branch_of'
      target: { sectionId: string; nodeId: string }
      condition?: { sectionId: string; nodeId: string }
    }

export type DirectOutcomeProjection = {
  parentRetry?: NonNullable<ReturnType<typeof nodeFacts>['parentRetry']>
  reduced?: NonNullable<ReturnType<typeof nodeFacts>['reduced']>
  replayJumps: GraphNode['jumps']
}

export type ReplayProjection = {
  waitingReturnLabels: boolean
  replayJumps: GraphNode['jumps']
  transitionJumps: GraphNode['jumps']
  hasReplayOutcomes: boolean
}

export type SemanticBlockKind =
  | 'menus'
  | 'savePoint'
  | 'source'
  | 'conditionBasis'
  | 'explanation'
  | 'rules'
  | 'hint'
  | 'caution'
  | 'directOutcome'
  | 'branches'
  | 'jumps'
  | 'routes'
  | 'commentNote'
  | 'paths'
  | 'events'
  | 'referenced'
  | 'scriptNote'

export type NodeSemanticProjection = {
  header: {
    semanticKind: SemanticNodeKind
    cardKind: CardKind
    endingKind?: GraphNode['endingKind']
    positiveEnding: boolean
    returnsToMenu: boolean
    safeTag?: string
  }
  parentContext?: ParentContextProjection
  conditionBasis: {
    basisKey?: ConditionBasisKey
    orbRequirement?: OrbRequirement
    showBasisInChapter: boolean
    showOrbSummary: boolean
  }
  savePoint?: ActiveSavePoint
  replay: ReplayProjection
  directOutcome?: DirectOutcomeProjection
  menuCoversContinuations: boolean
  branchBadges: ReadonlyMap<string, GraphNode['skipBadge']>
  blocks: SemanticBlockKind[]
}

const CONDITION_BASIS_KEYS: Record<NonNullable<GraphNode['conditionBasis']>, ConditionBasisKey | undefined> = {
  counter: 'ui_detail_counter',
  routeState: 'ui_detail_route',
  aggregate: 'ui_detail_aggregate',
  sourceGuard: 'ui_detail_guard',
  retired: undefined,
}

export function projectNodeSemantics(
  section: Section,
  node: GraphNode,
  facts: ReturnType<typeof nodeFacts>,
  options: {
    qualifiedTitle: string
    savePoint?: ActiveSavePoint
    counterFlags?: ReadonlySet<number>
    steamMenusLoading?: boolean
  },
): NodeSemanticProjection {
  const { model } = facts
  const { qualifiedTitle, savePoint } = options
  const rawSafeTag = node.endingMeta?.safeTag
  const safeTag = rawSafeTag && !qualifiedTitle.includes(rawSafeTag) ? rawSafeTag : undefined
  const header: NodeSemanticProjection['header'] = {
    semanticKind: model.semanticKind,
    cardKind: visualKind(model, node),
    endingKind: node.endingKind,
    positiveEnding: Boolean(node.endingKind && node.endingKind !== 'bad'),
    returnsToMenu: Boolean(isReplay(node)),
    safeTag,
  }

  let parentContext: ParentContextProjection | undefined
  if (model.semanticKind === 'choice-option') {
    parentContext = {
      kind: 'choice-option',
      labelKey: 'ui_detail_menu',
      target: { sectionId: section.sectionId, nodeId: model.parent.id },
    }
  } else if (model.semanticKind === 'condition-branch') {
    parentContext = {
      kind: 'condition-branch',
      labelKey: 'ui_detail_parent',
      target: { sectionId: section.sectionId, nodeId: model.parent.id },
    }
  } else if (model.semanticKind === 'event' && model.context) {
    parentContext = {
      kind: 'event',
      labelKey: 'ui_condition_branch_of',
      target: { sectionId: section.sectionId, nodeId: model.context.id },
      condition: model.condition ? { sectionId: section.sectionId, nodeId: model.condition.id } : undefined,
    }
  }

  const req = node.progressRequirement ?? (node.conditionFormula?.kind === 'orbs' ? node.conditionFormula : undefined)
  const orbRequirement = req?.kind === 'orbs' ? req : undefined
  const basis = resolveConditionBasis(node, options.counterFlags ?? counterFlags)
  const basisKey = basis ? CONDITION_BASIS_KEYS[basis] : undefined
  const conditionBasis: NodeSemanticProjection['conditionBasis'] = {
    basisKey,
    orbRequirement,
    showBasisInChapter: Boolean(
      model.semanticKind === 'condition' &&
      basisKey &&
      !facts.rules?.length &&
      !facts.hint &&
      !node.progressRequirement &&
      !orbRequirement,
    ),
    showOrbSummary: Boolean(
      model.semanticKind === 'condition' && orbRequirement && !facts.rules?.length && !facts.hint,
    ),
  }

  const waitingReturnLabels = Boolean(options.steamMenusLoading && facts.returns.length > 0)
  const visibleJumps = facts.jumps.filter(
    (jump) =>
      !(jump.kind === 'retry' && jump.target.nodeId === facts.parentRetry?.parentId) &&
      !(waitingReturnLabels && jump.kind === 'menuReturn'),
  )
  const replayJumps = visibleJumps.filter((jump) => jump.kind !== 'transition')
  const transitionJumps = visibleJumps.filter((jump) => jump.kind === 'transition')
  const hasReplayOutcomes = replayJumps.length > 0 || Boolean(facts.reduced || facts.parentRetry)
  const replay: ReplayProjection = {
    waitingReturnLabels,
    replayJumps,
    transitionJumps,
    hasReplayOutcomes,
  }
  const directOutcome: DirectOutcomeProjection | undefined =
    model.semanticKind === 'choice-option' && hasReplayOutcomes
      ? {
          parentRetry: facts.parentRetry,
          reduced: facts.reduced,
          replayJumps,
        }
      : undefined

  const { menus, continuations } = facts
  const branchBadges = new Map(continuations.map(({ nodeId, skipBadge }) => [nodeId, skipBadge]))
  const menuCoversContinuations =
    model.semanticKind === 'condition' &&
    menus.length === 1 &&
    !menus[0].variants?.length &&
    continuations.length > 0 &&
    branchBadges.size === continuations.length &&
    menus[0].choices.length === continuations.length &&
    new Set(menus[0].choices.map((choice) => choice.nodeId)).size === continuations.length &&
    menus[0].choices.every(({ nodeId }) => nodeId && branchBadges.has(nodeId))

  const tail: SemanticBlockKind[] = ['jumps', 'routes', 'commentNote', 'paths', 'events', 'referenced']
  const blocks: SemanticBlockKind[] =
    model.semanticKind === 'condition'
      ? // Player-centric condition reading order: explain what is checked and why before listing branches.
        [
          'source',
          'conditionBasis',
          'rules',
          'hint',
          'caution',
          'menus',
          'explanation',
          'branches',
          ...tail,
          'scriptNote',
        ]
      : [
          'menus',
          ...(savePoint ? (['savePoint'] as const) : []),
          'source',
          'explanation',
          ...(directOutcome ? (['directOutcome'] as const) : []),
          'branches',
          ...tail,
          'rules',
          'hint',
          'caution',
          'scriptNote',
        ]

  return {
    header,
    parentContext,
    conditionBasis,
    savePoint,
    replay,
    directOutcome,
    menuCoversContinuations,
    branchBadges,
    blocks,
  }
}

export function chapterTitles(
  section: Section,
  table: SteamMenus | null | undefined,
  branchDate: (date: string) => string,
  skipLabel?: (badge: NonNullable<GraphNode['skipBadge']>) => string,
  lang: Lang = 'en',
) {
  const nodes = new Map(section.nodes.map((node) => [node.id, node]))
  const kindById = displayKinds(section)
  // The VM's variant wires record the successor after a shot. All lineups
  // reach it through the same choice and consequence cards in the guide.
  const outgoing = new Map<string, string[]>()
  const incoming = new Map<string, string[]>()
  for (const { from, to } of section.edges.filter(isDrawnEdge)) {
    const targets = outgoing.get(from) ?? []
    targets.push(to)
    outgoing.set(from, targets)
    incoming.set(to, [...(incoming.get(to) ?? []), from])
  }
  const menuParents = new Map<string, string>()
  for (const menu of table?.menus ?? []) {
    if (!nodes.has(menu.parentId)) continue
    if (menu.role === 'live-choice') {
      for (const choice of menu.choices) if (choice.nodeId) menuParents.set(choice.nodeId, menu.parentId)
    }
  }

  // Keep the same qualifiers on reading headings and incoming branch links.
  const qualifiers = new Map<string, string>()
  const duplicates = new Map<string, GraphNode[]>()
  for (const node of section.nodes) {
    if (node.visibility === 'hidden') continue
    const key = kindById.get(node.id) + ':' + node.text.replace(/[?？]$/, '')
    const peers = duplicates.get(key) ?? []
    peers.push(node)
    duplicates.set(key, peers)
  }
  const targetLabel = (id: string) => {
    const target = nodes.get(id)
    return target && (target.kind === 'date' ? branchDate(target.text) : target.text)
  }
  const twoHop = (links: Map<string, string[]>) => (id: string) =>
    (links.get(id) ?? []).flatMap((branch) => links.get(branch) ?? [])
  const oneHop = (links: Map<string, string[]>) => (id: string) => links.get(id) ?? []
  const neighborSearches = [twoHop(outgoing), twoHop(incoming), oneHop(outgoing), oneHop(incoming)]
  function uniqueNeighbor(node: GraphNode, peers: GraphNode[], candidates: (id: string) => string[]) {
    const others = new Set(
      peers
        .filter((peer) => peer !== node)
        .flatMap((peer) => candidates(peer.id))
        .map(targetLabel),
    )
    const match = candidates(node.id).find((id) => {
      const label = targetLabel(id)
      return Boolean(label) && !others.has(label)
    })
    return match ? targetLabel(match) : undefined
  }

  const menuChildren: GraphNode[] = []
  for (const peers of duplicates.values()) {
    for (const node of peers) {
      if (node.skipBadge) {
        if (skipLabel) qualifiers.set(node.id, skipLabel(node.skipBadge))
        continue
      }
      if (peers.length < 2 || kindById.get(node.id) === 'condition_branch') continue
      const safeTag = node.endingMeta?.safeTag
      if (safeTag && peers.every((peer) => peer === node || peer.endingMeta?.safeTag !== safeTag)) {
        qualifiers.set(node.id, safeTag)
        continue
      }
      if (menuParents.has(node.id)) {
        menuChildren.push(node)
        continue
      }
      let qualifier: string | undefined
      if (node.kind === 'condition') {
        // Different nodes can still have identical labels. Terminal transitions
        // have no answers of their own, so use the preceding question instead.
        const links = outgoing.has(node.id) ? outgoing : incoming
        qualifier = uniqueNeighbor(node, peers, twoHop(links))
      } else {
        for (const candidates of neighborSearches) {
          qualifier = uniqueNeighbor(node, peers, candidates)
          if (qualifier) break
        }
      }
      if (qualifier) qualifiers.set(node.id, qualifier)
    }
  }
  const sep = localeSeparator(lang)
  function qualify(id: string, title: string) {
    const context = qualifiers.get(id)
    return context ? title + sep + context : title
  }
  for (const node of menuChildren) {
    const target = nodes.get(menuParents.get(node.id)!)
    if (target) {
      qualifiers.set(node.id, target.kind === 'date' ? branchDate(target.text) : qualify(target.id, target.text))
    }
  }

  return { nodes, kindById, qualify }
}

let presentChapterCalls = 0

export function getPresentChapterCallCount() {
  return presentChapterCalls
}

export function resetPresentChapterCallCount() {
  presentChapterCalls = 0
}

// Read each fork with its immediate answers, then follow their paths in
// chart order. A shared destination waits for the last incoming path.
export function presentChapter(section: Section, eventMarks: readonly string[]) {
  presentChapterCalls += 1
  const attribution = buildOptionAttribution(section, eventMarks)
  const { nodes: positions } = computeLayout(section, { attribution })
  const { nodes, edges } = contractHiddenNodes(section)
  const children = new Map(nodes.map((node) => [node.id, [] as GraphNode[]]))
  const remaining = new Map(nodes.map((node) => [node.id, 0]))
  const byId = new Map(nodes.map((node) => [node.id, node]))
  for (const { from, to } of edges.filter(isDrawnEdge)) {
    children.get(from)!.push(byId.get(to)!)
    remaining.set(to, remaining.get(to)! + 1)
  }
  const reading: GraphNode[] = []
  function compare(a: GraphNode, b: GraphNode) {
    const x = positions[a.id],
      y = positions[b.id]
    return x.y - y.y || x.x - y.x
  }
  function visit(node: GraphNode) {
    const ready = children
      .get(node.id)!
      .filter((child) => {
        const count = remaining.get(child.id)! - 1
        remaining.set(child.id, count)
        return count === 0
      })
      .sort(compare)
    reading.push(...ready)
    ready.forEach(visit)
  }
  for (const root of nodes.filter((node) => !remaining.get(node.id)).sort(compare)) {
    reading.push(root)
    visit(root)
  }
  if (reading.length !== nodes.length) throw new Error('Cycle in chapter ' + section.sectionId)
  return { section, attribution, reading }
}
