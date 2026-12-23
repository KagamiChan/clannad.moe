import { localeParenPair, localeSeparator, localeSlash, type LangKey } from './language.ts'
import type { ChoiceRef, CommentSelectSegment, ConditionFormula, GraphNode, NeutralSection } from './types.ts'

export function formulaBranches(section: NeutralSection, id: string) {
  const targets = new Set(section.edges.filter((edge) => edge.from === id).map((edge) => edge.to))
  const children = section.nodes.filter((node) => targets.has(node.id))
  const owner = section.nodes.find((node) => node.id === id)
  const match = owner?.stageRule?.kind === 'reuse' ? owner.conditionMatch : undefined
  if (match?.kind === 'stage' && children.length === 2) {
    const yes = children.find((node) => node.id === match.matched)
    if (yes) return { yes, no: children.find((node) => node !== yes)! }
  }
  function branch(value: boolean) {
    const matches = children.filter((node) => node.scriptPoints?.some((point) => point.branch === value))
    if (matches.length !== 1) throw Error(`Expected one ${value} branch for ${id}`)
    return matches[0]
  }
  const yes = branch(true),
    no = branch(false)
  if (yes === no) throw Error('Conflicting branches for ' + id)
  return { yes, no }
}

export function formulaRefs(formula: ConditionFormula): ChoiceRef[] {
  if (formula.kind === 'not') return formulaRefs(formula.expr)
  return 'items' in formula ? formula.items.flatMap(formulaRefs) : [formula.ref]
}

type Normalized =
  | { kind: 'picked' | 'observed'; ref: ChoiceRef; negative: boolean }
  | { kind: 'all' | 'any'; routes?: string[]; items: Normalized[] }

// Push negations to the leaves so every displayed group has a positive connective.
function normalize(formula: ConditionFormula, negative = false): Normalized {
  if (formula.kind === 'not') return normalize(formula.expr, !negative)
  if ('items' in formula) {
    // Keep the complete script predicate for replay and resumed histories.
    // The checklist names the alternative available on this approach.
    if (formula.kind === 'any' && formula.contextChoice) {
      return normalize(
        formula.items.find((item) => item.kind === 'picked' && item.ref.nodeId === formula.contextChoice)!,
        negative,
      )
    }
    const kind = negative ? (formula.kind === 'all' ? 'any' : 'all') : formula.kind
    return { ...formula, kind, items: formula.items.map((item) => normalize(item, negative)) }
  }
  return { ...formula, negative }
}

type Rules = NonNullable<NonNullable<GraphNode['comment']>['rules']>
type Segment = CommentSelectSegment
const text = (text: string): Segment => ({ kind: 'text', text })

export function formatConditionFormula(
  formula: ConditionFormula,
  lang: LangKey,
  index: ReadonlyMap<string, { text: string; parentId?: string }>,
  core: Readonly<Record<string, string>>,
  {
    trueBranch,
    falseBranch,
    previousVisit,
    contextFor,
  }: { trueBranch: string; falseBranch: string; previousVisit?: Segment[]; contextFor?: (id: string) => Segment[] },
): Rules {
  const labels = {
    and: core['formula.and'],
    or: core['formula.or'],
    skipped: core['formula.skipped'],
    exclude: core['formula.exclude'],
    observed: core['formula.observed'],
    absent: core['formula.absent'],
  }
  function link(ref: ChoiceRef, color: 'blue' | 'red'): Segment {
    const target = index.get(ref.nodeId)
    if (!target) throw Error('Missing formula reference ' + ref.nodeId)
    return { kind: 'ref', ref: { kind: 'node', ...ref }, text: target.text, color }
  }
  function render(item: Normalized, nested = false): Segment[] {
    if ('items' in item) {
      const segments: Segment[] = []
      const [openParen, closeParen] = localeParenPair(lang)
      if (item.routes?.length) {
        item.routes.forEach((routeId, i) => {
          if (i) segments.push(text(localeSlash(lang)))
          segments.push({
            kind: 'ref',
            color: 'blue',
            ref: { kind: 'route', routeId },
            text: core['route.' + routeId + '.title'] ?? core['route.' + routeId + '.label'],
          })
        })
        segments.push(text(lang === 'en' ? ': ' : '：'))
      }
      if (nested) segments.push(text(openParen))
      item.items.forEach((child, i) => {
        if (i) segments.push(text(item.kind === 'any' ? labels.or : labels.and))
        segments.push(...render(child, true))
      })
      if (nested) segments.push(text(closeParen))
      return segments
    }
    const { ref, negative } = item
    const date = ref.sectionId.match(/^public\/apr-(\d+)$/)
    const segments = date ? [text('4/' + date[1] + localeSeparator(lang))] : []
    const observed = item.kind === 'observed'
    const source = observed ? ref.nodeId : index.get(ref.nodeId)?.parentId
    if (!source) throw Error('Missing formula menu for ' + ref.nodeId)
    if (observed && !negative && previousVisit) {
      return [
        ...previousVisit.flatMap((step, i) => (i ? [text(' → '), step] : [step])),
        text(core['formula.revisit']),
        link(ref, 'blue'),
      ]
    }
    if (observed) segments.push(text(negative ? labels.absent : labels.observed))
    if (observed || !negative) {
      for (const step of contextFor?.(source) ?? []) segments.push(step, text(' → '))
    }
    if (observed) return [...segments, link(ref, 'blue')]
    segments.push(link({ sectionId: ref.sectionId, nodeId: source }, 'blue'), text(' → '))
    if (negative && labels.exclude) segments.push(text(labels.exclude))
    segments.push(link(ref, 'red'))
    if (negative) segments.push(text(labels.skipped))
    return segments
  }
  const root = normalize(formula)
  const items = 'items' in root && !root.routes?.length ? root.items : [root]
  const rows: Rules = items.map((item) => ({
    // The clause already expresses its polarity, including skipped choices.
    kind: root.kind === 'any' ? 'case' : 'require',
    segments: render(item),
  }))
  const outcome = core[root.kind === 'any' ? 'formula.any' : 'formula.all'].replace(/\{(yes|no)\}/g, (_, branch) =>
    branch === 'yes' ? trueBranch : falseBranch,
  )
  rows.push({ kind: 'outcome', segments: [text(outcome)] })
  return rows
}
