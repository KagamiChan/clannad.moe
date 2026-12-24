import { isDrawnEdge } from '@clannad/core/menu-table'
import { classifyDetailNode } from '@clannad/core/node-schema'
import { visualKind, type CardKind } from './node-schema.ts'
import { deduplicateVisibleMenus, menuHasVisibleDetails, menusForNode, type SteamMenus } from './localize-guide.ts'
import { reducedParent } from './card-slots.ts'
import { buildOptionAttribution, hasRemainingCommentBody, type OptionAttribution } from '@clannad/core/option-events'
import { computeLayout, contractHiddenNodes } from './layout.ts'
import { localeSeparator, type Lang } from '@clannad/core/language'
import type { ChoiceRef, CommentSelectSegment, GraphNode, Section } from '@clannad/core/types'

export type SectionOwnership = 'menu' | 'option' | 'path' | 'condition' | 'branch' | 'event' | 'ending'
export type SectionPurpose =
  | 'context'
  | 'decision'
  | 'check'
  | 'factors'
  | 'outcome'
  | 'warning'
  | 'guidance'
  | 'reference'
export type SectionScope =
  | 'current-node'
  | 'parent-menu'
  | 'condition-evaluation'
  | 'branch-path'
  | 'cross-route'
  | 'playthrough'
export type SectionPriority = 'primary' | 'emphasis' | 'secondary' | 'collapsible'
export type SectionFactSource = 'derived' | 'editorial' | 'hybrid'

export type DetailSectionId =
  | 'live-menu'
  | 'parent-context'
  | 'source-context'
  | 'option-downstream'
  | 'sibling-options'
  | 'parent-menu-notes'
  | 'condition-check'
  | 'condition-factors'
  | 'condition-outcomes'
  | 'skip-cause'
  | 'referenced-menus'
  | 'historical-menus'
  | 'save-point'
  | 'caution'
  | 'info-notes'

export type DetailSectionProjection = {
  id: DetailSectionId
  ownership: SectionOwnership
  purpose: SectionPurpose
  scope: SectionScope
  priority: SectionPriority
  factSource: SectionFactSource
}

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
        lead: string
        description: string
        rules: NonNullable<NonNullable<GraphNode['comment']>['rules']>
      }
    | undefined
}

function retryFor(node: GraphNode, menus: SteamMenus['menus']) {
  for (const menu of menus) {
    const outcome = menu.choices.find((choice) => choice.nodeId === node.id)?.outcome
    if (outcome?.kind === 'retry' || outcome?.kind === 'conditional-retry')
      return { parentId: menu.parentId, kind: outcome.kind, trigger: outcome.text }
  }
}

export function nodeFacts(section: Section, node: GraphNode, lang: Lang, context: FactContext) {
  const { attribution, steamMenus, nodeIndex, skipExplanation } = context
  const explanation = nodeIndex && skipExplanation(node, nodeIndex, lang)
  const model = classifyDetailNode(node, section, new Set(section.liveMenuIds))
  const table = steamMenus?.menus ?? []
  const detail = steamMenus?.nodes[node.id]
  const menus = menusForNode(node, table)
  const refs = detail?.menuRefs
  const referenced = refs?.length
    ? deduplicateVisibleMenus(table.filter((menu) => menu.role === 'live-choice' && refs.includes(menu.scriptMenuId)))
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
  const parentRetry = retryFor(node, table)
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
  if (owned?.comment.summary) readingNotes.push({ id: owned.id + ':summary', text: owned.comment.summary })
  const caution = comment?.caution ? { text: comment.caution, segments: comment.cautionSegments } : undefined
  const supplement =
    model.semanticKind === 'condition' && comment
      ? { ...node, comment: { ...comment, rules: undefined, selectSegments: [] } }
      : node
  const rules = (node.formulaRules ?? comment?.rules)?.map((rule, i) => ({ ...rule, id: node.id + ':rule:' + i }))
  const hint = owned?.comment.selectSegments.length
    ? { id: owned.id + ':hint', segments: owned.comment.selectSegments }
    : undefined
  const baseFacts = {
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
  return {
    ...baseFacts,
    sections: detailSections(baseFacts),
  }
}

export type DetailSectionInput = {
  model: ReturnType<typeof classifyDetailNode>
  source?: { id: string; target: ChoiceRef; kind: string }
  explanation?: ReturnType<FactContext['skipExplanation']>
  menus: SteamMenus['menus']
  refs?: string[]
  referenced: SteamMenus['menus']
  parentMenus?: { scriptMenuId: string }[]
  continuations: { sectionId: string; nodeId: string }[]
  paths: NonNullable<GraphNode['comment']>['optionGroups']
  attributed: NonNullable<GraphNode['comment']>['optionGroups']
  borrowed?: ParentMenuNotes
  supplement: GraphNode
  asideNotes: NoteFact[]
  notes: NoteFact[]
  caution?: { text: string; segments?: CommentSelectSegment[] }
  scriptNote?: string | null
  hint?: { id: string; segments: CommentSelectSegment[] }
  rules?: (NonNullable<NonNullable<GraphNode['comment']>['rules']>[number] & { id: string })[]
}

export function detailSections(
  facts: DetailSectionInput,
  options?: { hasSavePoint?: boolean },
): DetailSectionProjection[] {
  const {
    model,
    source,
    explanation,
    menus,
    refs,
    referenced,
    parentMenus = [],
    continuations,
    paths,
    attributed,
    borrowed,
    supplement,
    asideNotes,
    notes,
    caution,
    scriptNote,
    hint,
    rules,
  } = facts

  const hasLiveMenu = menus.some((menu) => menu.role === 'live-choice' && menuHasVisibleDetails(menu))
  const hasHistoricalMenu = menus.some((menu) => menu.role !== 'live-choice' && menuHasVisibleDetails(menu))
  const hasReferencedMenu = referenced.length > 0 || Boolean(refs?.length)
  const hasCaution = Boolean(caution)
  const hasEventGroups = attributed.some((group) => Boolean(group.eventNote))
  const hasOptionDownstream = Boolean(borrowed?.optionPaths.length || hasEventGroups)
  const hasInfoNotes =
    asideNotes.length > 0 ||
    notes.length > 0 ||
    hasNonCautionCommentBody(supplement, paths, false) ||
    (model.semanticKind !== 'choice-option' && hasEventGroups) ||
    Boolean(scriptNote)

  const infoFactSource: SectionFactSource =
    (asideNotes.length > 0 || notes.length > 0 || Boolean(scriptNote)) &&
    hasNonCautionCommentBody(supplement, paths, false)
      ? 'hybrid'
      : model.semanticKind !== 'choice-option' && hasEventGroups
        ? 'derived'
        : 'editorial'

  const sections: DetailSectionProjection[] = []

  switch (model.semanticKind) {
    case 'choice-menu':
      if (hasLiveMenu) {
        sections.push({
          id: 'live-menu',
          ownership: 'menu',
          purpose: 'decision',
          scope: 'current-node',
          priority: 'primary',
          factSource: 'derived',
        })
      }
      if (hasHistoricalMenu) {
        sections.push({
          id: 'historical-menus',
          ownership: 'menu',
          purpose: 'reference',
          scope: 'playthrough',
          priority: 'collapsible',
          factSource: 'derived',
        })
      }
      if (options?.hasSavePoint) {
        sections.push({
          id: 'save-point',
          ownership: 'menu',
          purpose: 'warning',
          scope: 'cross-route',
          priority: 'emphasis',
          factSource: 'derived',
        })
      }
      if (hasCaution) {
        sections.push({
          id: 'caution',
          ownership: 'menu',
          purpose: 'warning',
          scope: 'current-node',
          priority: 'emphasis',
          factSource: 'editorial',
        })
      }
      if (hasInfoNotes) {
        sections.push({
          id: 'info-notes',
          ownership: 'menu',
          purpose: 'guidance',
          scope: 'current-node',
          priority: 'secondary',
          factSource: infoFactSource,
        })
      }
      break

    case 'choice-option':
      sections.push({
        id: 'parent-context',
        ownership: 'option',
        purpose: 'context',
        scope: 'parent-menu',
        priority: 'primary',
        factSource: 'derived',
      })
      if (hasCaution) {
        sections.push({
          id: 'caution',
          ownership: 'option',
          purpose: 'warning',
          scope: 'current-node',
          priority: 'emphasis',
          factSource: 'editorial',
        })
      }
      if (hasInfoNotes) {
        sections.push({
          id: 'info-notes',
          ownership: 'option',
          purpose: 'guidance',
          scope: 'current-node',
          priority: 'secondary',
          factSource: infoFactSource,
        })
      }
      if (hasOptionDownstream) {
        sections.push({
          id: 'option-downstream',
          ownership: 'option',
          purpose: 'outcome',
          scope: 'branch-path',
          priority: 'primary',
          factSource: borrowed?.optionPaths.length ? (hasEventGroups ? 'hybrid' : 'editorial') : 'derived',
        })
      }
      if (hasReferencedMenu) {
        sections.push({
          id: 'referenced-menus',
          ownership: 'option',
          purpose: 'reference',
          scope: 'branch-path',
          priority: 'secondary',
          factSource: 'derived',
        })
      }
      if (parentMenus.length > 0) {
        sections.push({
          id: 'sibling-options',
          ownership: 'menu',
          purpose: 'context',
          scope: 'parent-menu',
          priority: 'secondary',
          factSource: 'derived',
        })
      }
      if (borrowed?.hasDisclosure) {
        sections.push({
          id: 'parent-menu-notes',
          ownership: 'menu',
          purpose: 'reference',
          scope: 'parent-menu',
          priority: 'collapsible',
          factSource: 'editorial',
        })
      }
      break

    case 'condition':
      sections.push({
        id: 'condition-check',
        ownership: 'condition',
        purpose: 'check',
        scope: 'condition-evaluation',
        priority: 'primary',
        factSource: 'derived',
      })
      if (source || rules?.length || hint) {
        sections.push({
          id: 'condition-factors',
          ownership: 'condition',
          purpose: 'factors',
          scope: 'condition-evaluation',
          priority: 'primary',
          factSource: hint ? (source || rules?.length ? 'hybrid' : 'editorial') : 'derived',
        })
      }
      if (continuations.length > 0) {
        sections.push({
          id: 'condition-outcomes',
          ownership: 'condition',
          purpose: 'outcome',
          scope: 'condition-evaluation',
          priority: 'primary',
          factSource: 'derived',
        })
      }
      if (hasHistoricalMenu) {
        sections.push({
          id: 'historical-menus',
          ownership: 'condition',
          purpose: 'reference',
          scope: 'playthrough',
          priority: 'collapsible',
          factSource: 'derived',
        })
      }
      if (hasCaution) {
        sections.push({
          id: 'caution',
          ownership: 'condition',
          purpose: 'warning',
          scope: 'playthrough',
          priority: 'emphasis',
          factSource: 'editorial',
        })
      }
      if (hasInfoNotes) {
        sections.push({
          id: 'info-notes',
          ownership: 'condition',
          purpose: 'guidance',
          scope: 'condition-evaluation',
          priority: 'secondary',
          factSource: infoFactSource,
        })
      }
      break

    case 'condition-branch':
      sections.push({
        id: 'source-context',
        ownership: 'branch',
        purpose: 'context',
        scope: 'condition-evaluation',
        priority: 'primary',
        factSource: 'derived',
      })
      if (explanation) {
        sections.push({
          id: 'skip-cause',
          ownership: 'branch',
          purpose: 'factors',
          scope: 'branch-path',
          priority: 'primary',
          factSource: 'derived',
        })
      }
      if (hasCaution) {
        sections.push({
          id: 'caution',
          ownership: 'branch',
          purpose: 'warning',
          scope: 'branch-path',
          priority: 'emphasis',
          factSource: 'editorial',
        })
      }
      if (hasInfoNotes) {
        sections.push({
          id: 'info-notes',
          ownership: 'branch',
          purpose: 'guidance',
          scope: 'branch-path',
          priority: 'secondary',
          factSource: infoFactSource,
        })
      }
      break

    case 'event':
      if (model.context) {
        sections.push({
          id: 'source-context',
          ownership: 'event',
          purpose: 'context',
          scope: 'branch-path',
          priority: 'primary',
          factSource: 'derived',
        })
      }
      if (hasCaution) {
        sections.push({
          id: 'caution',
          ownership: 'event',
          purpose: 'warning',
          scope: 'current-node',
          priority: 'emphasis',
          factSource: 'editorial',
        })
      }
      if (hasInfoNotes) {
        sections.push({
          id: 'info-notes',
          ownership: 'event',
          purpose: 'guidance',
          scope: 'current-node',
          priority: 'secondary',
          factSource: infoFactSource,
        })
      }
      break

    case 'ending':
      if (hasCaution) {
        sections.push({
          id: 'caution',
          ownership: 'ending',
          purpose: 'warning',
          scope: 'playthrough',
          priority: 'emphasis',
          factSource: 'editorial',
        })
      }
      if (hasInfoNotes) {
        sections.push({
          id: 'info-notes',
          ownership: 'ending',
          purpose: 'guidance',
          scope: 'current-node',
          priority: 'secondary',
          factSource: infoFactSource,
        })
      }
      break
  }

  return sections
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
