import { localeParenPair, localeSeparator, localeSlash, type LangKey } from './language.ts'
import type {
  ChoiceRef,
  CommentSelectSegment,
  ConditionBasis,
  ConditionFormula,
  GraphNode,
  NeutralSection,
} from './types.ts'

export function deriveConditionBasis(
  formula: ConditionFormula,
  counterFlags: ReadonlySet<number>,
): Exclude<ConditionBasis, 'retired'> {
  switch (formula.kind) {
    case 'orbs':
    case 'atLeast':
      return 'counter'
    case 'flag':
      return counterFlags.has(formula.flag) ? 'counter' : 'sourceGuard'
    case 'all':
    case 'any':
      return formula.routes?.length ? 'routeState' : 'aggregate'
    case 'not':
      return deriveConditionBasis(formula.expr, counterFlags)
    case 'picked':
    case 'observed':
      return 'sourceGuard'
  }
}

export function resolveConditionBasis(
  node: { conditionFormula?: ConditionFormula; conditionBasis?: ConditionBasis },
  counterFlags: ReadonlySet<number>,
): ConditionBasis | undefined {
  return node.conditionFormula ? deriveConditionBasis(node.conditionFormula, counterFlags) : node.conditionBasis
}

export function formulaBranches(section: NeutralSection, id: string) {
  const targets = new Set(section.edges.filter((edge) => edge.from === id).map((edge) => edge.to))
  const children = section.nodes.filter((node) => targets.has(node.id))
  const owner = section.nodes.find((node) => node.id === id)
  const match = owner?.conditionMatch
  if (match?.kind === 'stage' && children.length === 2) {
    const yes = children.find((node) => node.id === match.matched)
    if (yes) return { yes, no: children.find((node) => node !== yes)! }
  }
  function branch(value: boolean) {
    const matches = children.filter((node) => node.scriptPoints?.some((point) => point.branch === value))
    if (matches.length !== 1) throw Error(`Expected one ${value} branch for ${id}`)
    return matches[0]
  }
  const inverted = match?.kind === 'inverted'
  const yes = branch(!inverted),
    no = branch(inverted)
  if (yes === no) throw Error('Conflicting branches for ' + id)
  return { yes, no }
}

export function formulaRefs(formula: ConditionFormula): ChoiceRef[] {
  switch (formula.kind) {
    case 'picked':
    case 'observed':
      return [formula.ref]
    case 'flag':
    case 'orbs':
      return []
    case 'not':
      return formulaRefs(formula.expr)
    case 'all':
    case 'any':
    case 'atLeast':
      return formula.items.flatMap(formulaRefs)
  }
}

export function isDisplayableFormula(formula: ConditionFormula, hasManualRules = false): boolean {
  switch (formula.kind) {
    case 'picked':
    case 'observed':
      return true
    case 'flag':
    case 'orbs':
      return false
    case 'atLeast':
      return !hasManualRules && formula.items.every((item) => isDisplayableFormula(item))
    case 'not':
      return isDisplayableFormula(formula.expr, hasManualRules)
    case 'all':
    case 'any':
      return formula.items.every((item) => isDisplayableFormula(item, hasManualRules))
  }
}

type Normalized =
  | { kind: 'picked' | 'observed'; ref: ChoiceRef; negative: boolean }
  | { kind: 'all' | 'any'; routes?: string[]; items: Normalized[] }
  | { kind: 'atLeast'; minimum: number; items: Normalized[] }

// Push negations to the leaves so every displayed group has a positive connective.
function normalize(formula: ConditionFormula, negative = false): Normalized {
  if (formula.kind === 'not') return normalize(formula.expr, !negative)
  if (formula.kind === 'atLeast') {
    const minimum = negative ? formula.items.length - formula.minimum + 1 : formula.minimum
    return { kind: 'atLeast', minimum, items: formula.items.map((item) => normalize(item, negative)) }
  }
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
  if (formula.kind === 'picked' || formula.kind === 'observed') return { ...formula, negative }
  throw Error(`Unsupported formula kind in formatter: ${formula.kind}`)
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
    atLeast: core['formula.atLeast'],
    skipped: core['formula.skipped'],
    exclude: core['formula.exclude'],
    observed: core['formula.observed'],
    absent: core['formula.absent'],
  }
  function link(ref: ChoiceRef): Segment {
    const target = index.get(ref.nodeId)
    if (!target) throw Error('Missing formula reference ' + ref.nodeId)
    return { kind: 'ref', ref: { kind: 'node', ...ref }, text: target.text }
  }
  function render(item: Normalized, nested = false): Segment[] {
    if (item.kind === 'atLeast') {
      const segments: Segment[] = []
      const [openParen, closeParen] = localeParenPair(lang)
      if (nested) segments.push(text(openParen))
      segments.push(text(labels.atLeast.replace('{minimum}', String(item.minimum))))
      item.items.forEach((child, i) => {
        if (i) segments.push(text(localeSeparator(lang)))
        segments.push(...render(child, true))
      })
      if (nested) segments.push(text(closeParen))
      return segments
    }
    if ('items' in item) {
      const segments: Segment[] = []
      const [openParen, closeParen] = localeParenPair(lang)
      if (item.routes?.length) {
        item.routes.forEach((routeId, i) => {
          if (i) segments.push(text(localeSlash(lang)))
          segments.push({
            kind: 'ref',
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
        link(ref),
      ]
    }
    if (observed) segments.push(text(negative ? labels.absent : labels.observed))
    if (observed || !negative) {
      for (const step of contextFor?.(source) ?? []) segments.push(step, text(' → '))
    }
    if (observed) return [...segments, link(ref)]
    segments.push(link({ sectionId: ref.sectionId, nodeId: source }), text(' → '))
    if (negative && labels.exclude) segments.push(text(labels.exclude))
    segments.push(link(ref))
    if (negative) segments.push(text(labels.skipped))
    return segments
  }
  const root = normalize(formula)
  const items = root.kind === 'all' || root.kind === 'any' ? (!root.routes?.length ? root.items : [root]) : [root]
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

export function formatAvailabilityFormula(
  formula: ConditionFormula,
  lang: LangKey,
  index: ReadonlyMap<string, { text: string; parentId?: string }>,
  core: Readonly<Record<string, string>>,
): CommentSelectSegment[] {
  const labels = {
    and: core['formula.and'],
    or: core['formula.or'],
    atLeast: core['formula.atLeast'],
    skipped: core['formula.skipped'],
    exclude: core['formula.exclude'],
    observed: core['formula.observed'],
    absent: core['formula.absent'],
  }
  function link(ref: ChoiceRef): Segment {
    const target = index.get(ref.nodeId)
    if (!target) throw Error('Missing formula reference ' + ref.nodeId)
    return { kind: 'ref', ref: { kind: 'node', ...ref }, text: target.text }
  }
  function render(item: Normalized, nested = false): Segment[] {
    if (item.kind === 'atLeast') {
      const segments: Segment[] = []
      const [openParen, closeParen] = localeParenPair(lang)
      if (nested) segments.push(text(openParen))
      segments.push(text(labels.atLeast.replace('{minimum}', String(item.minimum))))
      item.items.forEach((child, i) => {
        if (i) segments.push(text(localeSeparator(lang)))
        segments.push(...render(child, true))
      })
      if (nested) segments.push(text(closeParen))
      return segments
    }
    if ('items' in item) {
      const segments: Segment[] = []
      const [openParen, closeParen] = localeParenPair(lang)
      if (item.routes?.length) {
        item.routes.forEach((routeId, i) => {
          if (i) segments.push(text(localeSlash(lang)))
          segments.push({
            kind: 'ref',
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
    if (observed) return [...segments, text(negative ? labels.absent : labels.observed), link(ref)]
    segments.push(link({ sectionId: ref.sectionId, nodeId: source }), text(' → '))
    if (negative && labels.exclude) segments.push(text(labels.exclude))
    segments.push(link(ref))
    if (negative) segments.push(text(labels.skipped))
    return segments
  }
  return render(normalize(formula))
}

export type ScopeGuard = { scene: string; line: number; taken: boolean }
export type ScopeFormulaIndex = ReadonlyMap<string, ConditionFormula>

export function scopeFormulaKey(scope: ScopeGuard): string {
  return `${scope.scene}:${scope.line}:${scope.taken}`
}

/** Derive a `ConditionFormula` for verified `ScriptGuard` scopes directly from
 * section nodes whose `scriptPoints` bind the same `(scene, line, branch)`. */
export function buildScopeFormulaIndex(
  sections: Iterable<{
    nodes: readonly {
      choiceRef?: ChoiceRef
      includesSkipped?: boolean
      scriptPoints?: readonly { scene: string; line: number; branch?: boolean; conjunct?: number }[]
    }[]
  }>,
): Map<string, ConditionFormula> {
  const byCoord = new Map<string, { trueRef?: ChoiceRef; falseRef?: ChoiceRef; falseSkipped?: boolean }>()
  for (const section of sections) {
    for (const node of section.nodes) {
      if (!node.choiceRef || !node.scriptPoints?.length) continue
      for (const point of node.scriptPoints) {
        if (point.branch === undefined || point.conjunct !== undefined) continue
        const coord = `${point.scene}:${point.line}`
        const entry = byCoord.get(coord) ?? {}
        if (point.branch) entry.trueRef = node.choiceRef
        else {
          entry.falseRef = node.choiceRef
          entry.falseSkipped = Boolean(node.includesSkipped)
        }
        byCoord.set(coord, entry)
      }
    }
  }
  const index = new Map<string, ConditionFormula>()
  for (const [coord, entry] of byCoord) {
    if (entry.trueRef) index.set(`${coord}:true`, { kind: 'picked', ref: entry.trueRef })
    if (entry.falseRef) {
      index.set(
        `${coord}:false`,
        entry.falseSkipped && entry.trueRef
          ? { kind: 'not', expr: { kind: 'picked', ref: entry.trueRef } }
          : { kind: 'picked', ref: entry.falseRef },
      )
    }
  }
  return index
}
