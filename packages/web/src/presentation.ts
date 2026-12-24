import { isDrawnEdge } from '@clannad/core/menu-table'
import { classifyDetailNode, type SemanticNodeKind } from '@clannad/core/node-schema'
import { visualKind, type CardKind } from './node-schema.ts'
import { deduplicateVisibleMenus, menusForNode, type SteamMenu, type SteamMenus } from './localize-guide.ts'
import { reducedParent } from './card-slots.ts'
import { buildOptionAttribution, hasRemainingCommentBody, type OptionAttribution } from '@clannad/core/option-events'
import { computeLayout, contractHiddenNodes } from './layout.ts'
import { localeSeparator, type Lang } from '@clannad/core/language'
import type { ChoiceRef, CommentSelectSegment, GraphNode, Section } from '@clannad/core/types'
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
        rules: NonNullable<NonNullable<GraphNode['comment']>['rules']>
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
  const model = classifyDetailNode(node, section, new Set(section.liveMenuIds))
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
  const parentMenus =
    model.semanticKind === 'choice-option'
      ? deduplicateVisibleMenus(
          table
            .filter(
              (menu) =>
                menu.role === 'live-choice' &&
                menu.parentId === model.parent.id &&
                menu.choices.some((choice) => choice.nodeId === node.id),
            )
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
  const parentRetry = retryRuleFor(node)
  const { jumps } = node
  const returns = jumps.filter((jump) => jump.kind === 'menuReturn').map((jump) => jump.target)
  const parent = reducedParent(section, node)
  const reduced = parent && { id: node.id + ':reduced', parent }
  const continuations = section.edges
    .filter((edge) => edge.from === node.id && isDrawnEdge(edge))
    .map((edge) => ({ sectionId: section.sectionId, nodeId: edge.to }))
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
  if (owned?.comment.summary)
    readingNotes.push({
      id: owned.id + ':summary',
      text: owned.comment.summary,
      segments: owned.comment.summarySegments,
    })
  const caution = comment?.caution ? { text: comment.caution, segments: comment.cautionSegments } : undefined
  const supplement =
    model.semanticKind === 'condition' && comment
      ? { ...node, comment: { ...comment, rules: undefined, selectSegments: [] } }
      : node
  const rules = (node.formulaRules ?? comment?.rules)?.map((rule, i) => ({ ...rule, id: node.id + ':rule:' + i }))
  const hint = owned?.comment.selectSegments.length
    ? { id: owned.id + ':hint', segments: owned.comment.selectSegments }
    : undefined
  return {
    model,
    source,
    explanation,
    menus,
    refs,
    referenced,
    parentMenus,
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
    caution,
    scriptNote: detail?.scriptNote,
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

export type SemanticOwner = 'menu' | 'option' | 'path' | 'condition' | 'ending' | 'event'
export type SemanticPurpose = 'prerequisite' | 'outcome' | 'advice' | 'warning' | 'background'
export type SemanticScope =
  | 'current-node'
  | 'parent-menu'
  | 'starts-here'
  | 'passes-through'
  | 'sibling-only'
  | 'cross-route'
  | 'in-route'
export type FactSource = 'derivable' | 'editorial'

export type SemanticDimensions = {
  owner: SemanticOwner
  purpose: SemanticPurpose
  scope: SemanticScope
  priority: DisplayPriority
  source: FactSource
}

export type ConditionBasisKey = 'ui_detail_counter' | 'ui_detail_route' | 'ui_detail_aggregate' | 'ui_detail_guard'

export type OrbRequirement = Extract<NonNullable<GraphNode['progressRequirement']>, { kind: 'orbs' }>

export type ParentContextProjection =
  | {
      kind: 'choice-option'
      labelKey: 'ui_detail_menu'
      target: { sectionId: string; nodeId: string }
      meta: SemanticDimensions
    }
  | {
      kind: 'condition-branch'
      labelKey: 'ui_detail_parent'
      target: { sectionId: string; nodeId: string }
      meta: SemanticDimensions
    }
  | {
      kind: 'event'
      labelKey: 'ui_condition_branch_of'
      target: { sectionId: string; nodeId: string }
      condition?: { sectionId: string; nodeId: string }
      meta: SemanticDimensions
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
  | 'branches'
  | 'jumps'
  | 'routes'
  | 'paths'
  | 'events'
  | 'referenced'
  | 'scriptNote'

export type SemanticBlock = {
  kind: SemanticBlockKind
  meta: SemanticDimensions
}

export type NodeSemanticProjection = {
  header: {
    semanticKind: SemanticNodeKind
    cardKind: CardKind
    endingKind?: GraphNode['endingKind']
    positiveEnding: boolean
    returnsToMenu: boolean
    safeTag?: string
    safeTagMeta?: SemanticDimensions
  }
  parentContext?: ParentContextProjection
  conditionBasis: {
    basisKey?: ConditionBasisKey
    orbRequirement?: OrbRequirement
    showBasisInChapter: boolean
    showOrbInChapter: boolean
    meta: SemanticDimensions
  }
  savePoint?: {
    point: ActiveSavePoint
    meta: SemanticDimensions
  }
  blocks: SemanticBlock[]
}

const CONDITION_BASIS_KEYS: Record<NonNullable<GraphNode['conditionBasis']>, ConditionBasisKey | undefined> = {
  counter: 'ui_detail_counter',
  routeState: 'ui_detail_route',
  aggregate: 'ui_detail_aggregate',
  sourceGuard: 'ui_detail_guard',
  retired: undefined,
}

const OWNER_BY_SEMANTIC_KIND: Record<SemanticNodeKind, SemanticOwner> = {
  'choice-menu': 'menu',
  'choice-option': 'option',
  condition: 'condition',
  'condition-branch': 'condition',
  ending: 'ending',
  event: 'event',
}

export function projectNodeSemantics(
  section: Section,
  node: GraphNode,
  facts: ReturnType<typeof nodeFacts>,
  options: { qualifiedTitle: string; savePoint?: ActiveSavePoint },
): NodeSemanticProjection {
  const { model } = facts
  const { qualifiedTitle, savePoint } = options
  const nodeOwner = OWNER_BY_SEMANTIC_KIND[model.semanticKind]
  const rawSafeTag = node.endingMeta?.safeTag
  const safeTag = rawSafeTag && !qualifiedTitle.includes(rawSafeTag) ? rawSafeTag : undefined
  const header: NodeSemanticProjection['header'] = {
    semanticKind: model.semanticKind,
    cardKind: visualKind(model, node),
    endingKind: node.endingKind,
    positiveEnding: Boolean(node.endingKind && node.endingKind !== 'bad'),
    returnsToMenu: facts.returns.length > 0,
    safeTag,
    safeTagMeta: safeTag
      ? { owner: 'ending', purpose: 'background', scope: 'current-node', priority: 'primary', source: 'editorial' }
      : undefined,
  }

  let parentContext: ParentContextProjection | undefined
  if (model.semanticKind === 'choice-option') {
    parentContext = {
      kind: 'choice-option',
      labelKey: 'ui_detail_menu',
      target: { sectionId: section.sectionId, nodeId: model.parent.id },
      meta: { owner: 'option', purpose: 'background', scope: 'parent-menu', priority: 'primary', source: 'derivable' },
    }
  } else if (model.semanticKind === 'condition-branch') {
    parentContext = {
      kind: 'condition-branch',
      labelKey: 'ui_detail_parent',
      target: { sectionId: section.sectionId, nodeId: model.parent.id },
      meta: {
        owner: 'condition',
        purpose: 'prerequisite',
        scope: 'current-node',
        priority: 'primary',
        source: 'derivable',
      },
    }
  } else if (model.semanticKind === 'event' && model.context) {
    parentContext = {
      kind: 'event',
      labelKey: 'ui_condition_branch_of',
      target: { sectionId: section.sectionId, nodeId: model.context.id },
      condition: model.condition ? { sectionId: section.sectionId, nodeId: model.condition.id } : undefined,
      meta: {
        owner: 'event',
        purpose: 'prerequisite',
        scope: 'current-node',
        priority: 'primary',
        source: 'derivable',
      },
    }
  }

  const req = node.progressRequirement ?? (node.conditionFormula?.kind === 'orbs' ? node.conditionFormula : undefined)
  const orbRequirement = req?.kind === 'orbs' ? req : undefined
  const basisKey = node.conditionBasis ? CONDITION_BASIS_KEYS[node.conditionBasis] : undefined
  const conditionBasis: NodeSemanticProjection['conditionBasis'] = {
    basisKey,
    orbRequirement,
    showBasisInChapter: Boolean(
      model.semanticKind === 'condition' &&
      basisKey &&
      !facts.rules?.length &&
      !facts.hint &&
      !node.progressRequirement,
    ),
    showOrbInChapter: Boolean(model.semanticKind === 'condition' && node.progressRequirement?.kind === 'orbs'),
    meta: {
      owner: 'condition',
      purpose: 'prerequisite',
      scope: 'current-node',
      priority: 'primary',
      source: 'derivable',
    },
  }

  const projectedSavePoint = savePoint
    ? {
        point: savePoint,
        meta: {
          owner: 'menu' as const,
          purpose: 'advice' as const,
          scope: savePoint.scope,
          priority: 'primary' as const,
          source: 'derivable' as const,
        },
      }
    : undefined

  const meta = (
    kind: SemanticBlockKind,
    purpose: SemanticPurpose,
    source: FactSource,
    priority: DisplayPriority = 'primary',
    owner: SemanticOwner = nodeOwner,
    scope: SemanticScope = 'current-node',
  ): SemanticBlock => ({
    kind,
    meta: { owner, purpose, scope, priority, source },
  })

  const blocks: SemanticBlock[] = []
  const pushTail = () => {
    blocks.push(
      meta('jumps', 'outcome', 'derivable'),
      meta('routes', 'outcome', 'derivable'),
      meta('paths', 'outcome', 'editorial', 'primary', 'path'),
      meta('events', 'outcome', 'editorial', 'secondary'),
      meta('referenced', 'background', 'derivable', 'secondary'),
    )
  }

  if (model.semanticKind === 'condition') {
    // Player-centric condition reading order: explain what is checked and why before listing branches.
    blocks.push(
      meta('source', 'prerequisite', 'derivable', 'primary', 'condition'),
      meta('conditionBasis', 'prerequisite', 'derivable', 'primary', 'condition'),
      meta('rules', 'prerequisite', node.formulaRules ? 'derivable' : 'editorial', 'primary', 'condition'),
      meta('hint', 'advice', 'editorial', 'primary', 'condition'),
      meta('caution', 'warning', 'editorial', 'primary', 'condition'),
      meta('menus', 'background', 'derivable', 'secondary', 'condition'),
      meta('explanation', 'prerequisite', 'derivable', 'primary', 'condition'),
      meta('branches', 'outcome', 'derivable', 'primary', 'condition'),
    )
    pushTail()
    blocks.push(meta('scriptNote', 'background', 'editorial', 'secondary', 'condition'))
  } else {
    blocks.push(meta('menus', 'outcome', 'derivable'))
    if (projectedSavePoint) blocks.push({ kind: 'savePoint', meta: projectedSavePoint.meta })
    blocks.push(
      meta('source', 'prerequisite', 'derivable'),
      meta('explanation', 'prerequisite', 'derivable'),
      meta('branches', 'outcome', 'derivable'),
    )
    pushTail()
    blocks.push(
      meta('rules', 'prerequisite', node.formulaRules ? 'derivable' : 'editorial'),
      meta('hint', 'advice', 'editorial'),
      meta('caution', 'warning', 'editorial'),
      meta('scriptNote', 'background', 'editorial', 'secondary'),
    )
  }

  return {
    header,
    parentContext,
    conditionBasis,
    savePoint: projectedSavePoint,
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

// Read each fork with its immediate answers, then follow their paths in
// chart order. A shared destination waits for the last incoming path.
export function presentChapter(section: Section, eventMarks: readonly string[]) {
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
