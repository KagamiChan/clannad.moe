import type { LangKey } from './language.ts'
import type { ChoiceRef, CommentSelectSegment, ConditionFormula, GraphNode, NeutralSection } from './types.ts'

const copy = {
  zh: {
    and: ' 且 ', or: ' 或 ', skipped: '（选其他项或未触发均满足）',
    exclude: '未选 ', observed: '已发生 ', absent: '未发生 ',
    any: (yes: string, no: string) => `满足以上任一条件 → 进入「${yes}」，均不满足 → 进入「${no}」。`,
    all: (yes: string, no: string) => `同时满足以上全部条件 → 进入「${yes}」，缺一 → 进入「${no}」。`,
  },
  en: {
    and: ' and ', or: ' or ', skipped: ' (another option or skipped menu)',
    exclude: 'Did not choose ', observed: 'Occurred: ', absent: 'Did not occur: ',
    any: (yes: string, no: string) => `If any condition above is met, follow “${yes}”; otherwise follow “${no}”.`,
    all: (yes: string, no: string) => `If all conditions above are met, follow “${yes}”; otherwise follow “${no}”.`,
  },
  ja: {
    and: ' かつ ', or: ' または ', skipped: 'を選んでいない（別の選択または未発生）',
    exclude: '', observed: '発生済み：', absent: '未発生：',
    any: (yes: string, no: string) => `上記のいずれかを満たせば「${yes}」、満たさなければ「${no}」へ進みます。`,
    all: (yes: string, no: string) => `上記をすべて満たせば「${yes}」、1つでも欠ければ「${no}」へ進みます。`,
  },
}

export function formulaBranches(section: NeutralSection, id: string) {
  const targets = new Set(section.edges.filter(edge => edge.from === id).map(edge => edge.to))
  const children = section.nodes.filter(node => targets.has(node.id))
  function branch(value: boolean) {
    const matches = children.filter(node => node.scriptPoints?.some(point => point.branch === value))
    if (matches.length !== 1) throw Error(`Expected one ${value} branch for ${id}`)
    return matches[0]
  }
  const yes = branch(true), no = branch(false)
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
      return normalize(formula.items.find(item => item.kind === 'picked' && item.ref.nodeId === formula.contextChoice)!, negative)
    }
    const kind = negative ? (formula.kind === 'all' ? 'any' : 'all') : formula.kind
    return { ...formula, kind, items: formula.items.map(item => normalize(item, negative)) }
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
  { trueBranch, falseBranch }: { trueBranch: string; falseBranch: string },
): Rules {
  const labels = copy[lang]
  function link(ref: ChoiceRef, color: 'blue' | 'red'): Segment {
    const target = index.get(ref.nodeId)
    if (!target) throw Error('Missing formula reference ' + ref.nodeId)
    return { kind: 'ref', ref: { kind: 'node', ...ref }, text: target.text, color }
  }
  function render(item: Normalized, nested = false): Segment[] {
    if ('items' in item) {
      const segments: Segment[] = []
      if (item.routes?.length) {
        item.routes.forEach((routeId, i) => {
          if (i) segments.push(text(lang === 'ja' ? '／' : ' / '))
          segments.push({
            kind: 'ref', color: 'blue', ref: { kind: 'route', routeId },
            text: core['route.' + routeId + '.title'] ?? core['route.' + routeId + '.label'],
          })
        })
        segments.push(text(lang === 'en' ? ': ' : '：'))
      }
      if (nested) segments.push(text('('))
      item.items.forEach((child, i) => {
        if (i) segments.push(text(item.kind === 'any' ? labels.or : labels.and))
        segments.push(...render(child, true))
      })
      if (nested) segments.push(text(')'))
      return segments
    }
    const { ref, negative } = item
    const date = ref.sectionId.match(/^public\/apr-(\d+)$/)
    const segments = date ? [text('4/' + date[1] + ' · ')] : []
    if (item.kind === 'observed') return [...segments, text(negative ? labels.absent : labels.observed), link(ref, 'blue')]
    const parentId = index.get(ref.nodeId)?.parentId
    if (!parentId) throw Error('Missing formula menu for ' + ref.nodeId)
    segments.push(link({ sectionId: ref.sectionId, nodeId: parentId }, 'blue'), text(' → '))
    if (negative && labels.exclude) segments.push(text(labels.exclude))
    segments.push(link(ref, 'red'))
    if (negative) segments.push(text(labels.skipped))
    return segments
  }
  const root = normalize(formula)
  const items = 'items' in root && !root.routes?.length ? root.items : [root]
  const rows: Rules = items.map(item => ({
    kind: root.kind === 'any' ? 'case' : 'negative' in item && item.negative ? 'exclude' : 'require',
    segments: render(item),
  }))
  rows.push({ kind: 'outcome', segments: [text((root.kind === 'any' ? labels.any : labels.all)(trueBranch, falseBranch))] })
  return rows
}
