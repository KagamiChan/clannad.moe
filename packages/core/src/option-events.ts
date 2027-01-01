import type { EndingExclusion, GraphNode, NeutralComment, Section } from './types.ts'

export const EVENT_MARK_KEYS = [
  '64HIT',
  'Spell',
  'Basketball',
  'FakeGF',
  'Master',
  'Impression',
  'Baseball',
  'Graduation',
] as const

type Group = NeutralComment['optionGroups'][number]

/** Keep presentation order stable even if the asset vector is permuted. */
export function optionTopics(group: Group, marks: readonly string[] = EVENT_MARK_KEYS) {
  return EVENT_MARK_KEYS.flatMap<(typeof EVENT_MARK_KEYS)[number] | 'Storage'>((key) => {
    if (!group.events[marks.indexOf(key)]) return []
    if (key !== 'Spell') return [key]
    if (group.spellScene === 'both') return ['Spell', 'Storage'] as const
    return [group.spellScene === 'storage' ? ('Storage' as const) : key]
  })
}

type CommentOptionGroup = NonNullable<GraphNode['comment']>['optionGroups'][number]

export type OptionAttribution = {
  eventMarksByNode: Map<string, string[]>
  /** Groups whose special-event marks/note belong to the target child card. */
  attributedGroupsByNode: Map<string, CommentOptionGroup[]>
  /** Multi-step paths and choices without a unique direct child. */
  pathGroupsByParent: Map<string, CommentOptionGroup[]>
}

export function hasRemainingCommentBody(
  node: GraphNode,
  pathGroups: CommentOptionGroup[],
  includeMarks = true,
): boolean {
  const c = node.comment
  if (!c) return false
  if (c.summary || c.caution || node.derivedRules?.length || c.selectSegments.length > 0) return true
  if (pathGroups.length > 0) return true
  if (!c.optionGroups.length && (c.eventNote || (includeMarks && c.events.some(Boolean)))) return true
  return false
}

export function buildOptionAttribution(data: Section, eventMarks: readonly string[]): OptionAttribution {
  const marksMap = new Map<string, Set<string>>()
  const attributedGroupsByNode = new Map<string, CommentOptionGroup[]>()
  const pathGroupsByParent = new Map<string, CommentOptionGroup[]>()

  const addMark = (nodeId: string, mark: string) => {
    let set = marksMap.get(nodeId)
    if (!set) {
      set = new Set()
      marksMap.set(nodeId, set)
    }
    set.add(mark)
  }
  const addGroup = (targetMap: Map<string, CommentOptionGroup[]>, nodeId: string, group: CommentOptionGroup) => {
    const list = targetMap.get(nodeId)
    if (list) list.push(group)
    else targetMap.set(nodeId, [group])
  }

  const nodeById = new Map(data.nodes.map((node) => [node.id, node]))
  const outgoing = new Map<string, GraphNode[]>()
  for (const edge of data.edges) {
    const target = nodeById.get(edge.to)
    if (!target) continue
    const list = outgoing.get(edge.from)
    if (list) list.push(target)
    else outgoing.set(edge.from, [target])
  }

  for (const node of data.nodes) {
    const c = node.comment
    if (!c) continue
    const children = outgoing.get(node.id) ?? []
    const groups = c.optionGroups ?? []

    for (const group of groups) {
      const marks = eventMarks.filter((_, i) => Boolean(group.events?.[i]))
      if (group.choices.length > 1) {
        addGroup(pathGroupsByParent, node.id, group)
        for (const mark of marks) addMark(node.id, mark)
        continue
      }

      const matchedChildren = new Set<GraphNode>()
      for (const ch of group.choices) {
        // A linked chip names its canonical card directly. Trust that target
        // instead of re-matching by text, so two options with identical wording
        // can never swap their event attribution.
        if (ch.ref) {
          if (ch.ref.sectionId !== data.sectionId) continue
          const child = children.find((candidate) => candidate.id === ch.ref!.nodeId)
          if (child) matchedChildren.add(child)
          continue
        }
        const chText = ch.text.trim()
        if (!chText) continue
        for (const child of children) {
          if (child.text.trim() === chText) matchedChildren.add(child)
        }
      }

      if (matchedChildren.size === 1) {
        const [child] = matchedChildren
        addGroup(attributedGroupsByNode, child.id, group)
        for (const mark of marks) addMark(child.id, mark)
      } else {
        addGroup(pathGroupsByParent, node.id, group)
        for (const mark of marks) addMark(node.id, mark)
      }
    }

    if (!groups.length && c.events?.some(Boolean)) {
      for (let i = 0; i < eventMarks.length; i++) {
        if (c.events[i]) addMark(node.id, eventMarks[i])
      }
    }
  }

  return {
    eventMarksByNode: new Map([...marksMap.entries()].map(([id, set]) => [id, [...set].sort()])),
    attributedGroupsByNode,
    pathGroupsByParent,
  }
}

export function sameEndingExclusion(a: EndingExclusion, b: EndingExclusion) {
  return (
    a.excludedTargets.length === b.excludedTargets.length &&
    a.excludedTargets.every((ref) =>
      b.excludedTargets.some((other) => ref.sectionId === other.sectionId && ref.nodeId === other.nodeId),
    )
  )
}

export function endingExclusionRoute(
  ex: Pick<EndingExclusion, 'reachableTargets'>,
  sectionRoute: string,
  routeForSection: (sectionId: string) => string | undefined,
): string | undefined {
  const routes = new Set<string>()
  for (const target of ex.reachableTargets) {
    const route = routeForSection(target.sectionId)
    if (!route) return undefined
    routes.add(route)
  }
  if (routes.size !== 1) return undefined
  const [route] = routes
  return route !== sectionRoute ? route : undefined
}

type ExclusionOwner = Pick<GraphNode, 'id' | 'kind' | 'endingExclusions'>

/** Return unconditional exclusions owned by the option or scoped to it by its menu. Conditional exclusions stay as cautions. */
export function optionEndingExclusions(option: ExclusionOwner, parent?: ExclusionOwner) {
  const inherited =
    parent?.kind === 'selection'
      ? (parent.endingExclusions?.filter((ex) => !ex.when && ex.choiceId === option.id) ?? [])
      : []
  const own =
    option.endingExclusions?.filter((ex) => !ex.when && !inherited.some((item) => sameEndingExclusion(ex, item))) ?? []
  return [...own, ...inherited]
}
