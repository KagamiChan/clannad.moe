import { classifyDetailNode, visualKind, type CardKind } from './node-schema.ts'
import { buildOptionAttribution } from './option-events.ts'
import { computeLayout, contractHiddenNodes, isDrawnEdge } from './layout.ts'
import { getEndingMeta } from './ending-meta.ts'
import type { Lang } from './language.ts'
import type { Visibility } from './visibility.ts'
import type { BoundMenu } from './menu-table.ts'
import type { ChoiceRef, Edge, GraphNode, Section } from './types'

export function sourceKind(target: { kind: string }, liveChoice: boolean) {
  return target.kind === 'quit' ? 'ui_source_ending' : liveChoice ? 'ui_condition_source' : 'ui_source_event'
}

export function uncardedExit(menu: BoundMenu, edges: Edge[]) {
  if (!menu.choices.some(choice => !choice.nodeId && choice.outcome?.kind === 'exit')) return
  const exits = edges.filter(edge => edge.from === menu.parentId && isDrawnEdge(edge) && !menu.choiceNodes.includes(edge.to))
  if (exits.length !== 1) throw Error('Expected one unbound exit for ' + menu.parentId)
  return exits[0].to
}

export function reducedReturn(section: Section, node: GraphNode) {
  if (!node.returnsToReducedMenu) return
  const parent = section.edges.find(edge => edge.to === node.id)!.from
  const target = (nodeId: string) => ({ sectionId: section.sectionId, nodeId })
  return {
    id: node.id + ':reduced', parent: target(parent),
    continuations: section.edges.filter(edge => edge.from === node.id && isDrawnEdge(edge)).map(edge => target(edge.to)),
  }
}

export type NoteFact = { id: string; visibility: Visibility; text: string }

export function nodeFacts(section: Section, node: GraphNode, lang: Lang, skipSource?: ChoiceRef) {
  const model = classifyDetailNode(node, section, new Set(section.liveMenuIds))
  const branch = model.semanticKind === 'condition-branch' ? model : undefined
  const target = node.conditionRef ?? branch?.source ?? skipSource
  // Formula skip sources are validated live menus. Direct references carry
  // the target classification even before the full index has loaded.
  const source = target && {
    id: node.id + ':source', target,
    kind: node.sourceKind ?? branch?.parent.sourceKind ?? 'ui_condition_source',
  } as const
  const ending = getEndingMeta(node.id, lang)
  const notes: NoteFact[] = []
  if (ending?.guideNote) notes.push({ id: node.id + ':guideNote', visibility: 'public', text: ending.guideNote })
  if (ending?.spoilerNote) notes.push({ id: node.id + ':spoilerNote', visibility: 'spoilerProtected', text: ending.spoilerNote })
  const comment = node.comment
  const owned = comment && { id: node.id + ':comment', comment }
  return {
    model, source, notes, reduced: reducedReturn(section, node),
    owned,
    hint: owned?.comment.selectSegments.length ? { id: owned.id + ':hint', segments: owned.comment.selectSegments } : undefined,
    borrowed: model.semanticKind === 'choice-option' && model.parent.comment ? model.parent : undefined,
    rules: (node.formulaRules ?? comment?.rules)?.map((rule, i) => ({ ...rule, id: node.id + ':rule:' + i })),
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

// Read each fork with its immediate answers, then follow their paths in
// chart order. A shared destination waits for the last incoming path.
export function presentChapter(section: Section) {
  const { nodes: positions } = computeLayout(section)
  const { nodes, edges } = contractHiddenNodes(section)
  const children = new Map(nodes.map(node => [node.id, [] as GraphNode[]]))
  const remaining = new Map(nodes.map(node => [node.id, 0]))
  const byId = new Map(nodes.map(node => [node.id, node]))
  for (const { from, to } of edges.filter(isDrawnEdge)) {
    children.get(from)!.push(byId.get(to)!)
    remaining.set(to, remaining.get(to)! + 1)
  }
  const reading: GraphNode[] = []
  function compare(a: GraphNode, b: GraphNode) {
    const x = positions[a.id], y = positions[b.id]
    return x.y - y.y || x.x - y.x
  }
  function visit(node: GraphNode) {
    const ready = children.get(node.id)!.filter(child => {
      const count = remaining.get(child.id)! - 1
      remaining.set(child.id, count)
      return count === 0
    }).sort(compare)
    reading.push(...ready)
    ready.forEach(visit)
  }
  for (const root of nodes.filter(node => !remaining.get(node.id)).sort(compare)) {
    reading.push(root)
    visit(root)
  }
  if (reading.length !== nodes.length) throw new Error('Cycle in chapter ' + section.sectionId)
  return { section, attribution: buildOptionAttribution(section), reading }
}
