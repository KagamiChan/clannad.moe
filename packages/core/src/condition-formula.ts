import { localeParenPair, localeSeparator, localeSlash, type LangKey } from './language.ts'
import { clearEndings } from './manifest-data.ts'
import { boundMenus, type MenuTable } from './menu-table.ts'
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

export function formulaOutcomes(section: NeutralSection, ownerId: string, sourceId = ownerId) {
  const branches = formulaBranches(section, sourceId)
  if (ownerId === sourceId) return branches
  const nodes = new Map(section.nodes.map((node) => [node.id, node]))
  const owner = nodes.get(ownerId)
  if (owner?.kind !== 'condition') return branches
  const outgoing = new Map<string, string[]>()
  for (const edge of section.edges) {
    const list = outgoing.get(edge.from)
    if (list) list.push(edge.to)
    else outgoing.set(edge.from, [edge.to])
  }
  const soleNext = (id: string) => {
    const next = outgoing.get(id)
    return next?.length === 1 ? nodes.get(next[0]) : undefined
  }
  const earlyExits: NeutralSection['nodes'][number][] = []
  const visited = new Set<string>()
  let currentId = ownerId
  while (currentId !== sourceId) {
    if (visited.has(currentId)) throw Error(`Cyclic condition cascade from ${ownerId} to ${sourceId}`)
    visited.add(currentId)
    const children = (outgoing.get(currentId) ?? []).map((id) => nodes.get(id)).filter((n) => n !== undefined)
    if (children.length !== 2)
      throw Error(`Expected 2 branches at ${currentId} in condition cascade from ${ownerId} to ${sourceId}`)
    const [first, second] = children
    const firstNext = soleNext(first.id)
    const secondNext = soleNext(second.id)
    if (!firstNext || !secondNext)
      throw Error(`Expected single-exit branches at ${currentId} in condition cascade from ${ownerId} to ${sourceId}`)
    const firstContinues =
      firstNext.id === sourceId || (firstNext.kind === 'condition' && secondNext.kind !== 'condition')
    const secondContinues =
      secondNext.id === sourceId || (secondNext.kind === 'condition' && firstNext.kind !== 'condition')
    if (firstContinues === secondContinues)
      throw Error(`Ambiguous condition cascade step at ${currentId} from ${ownerId} to ${sourceId}`)
    if (firstContinues) {
      earlyExits.push(secondNext)
      currentId = firstNext.id
    } else {
      earlyExits.push(firstNext)
      currentId = secondNext.id
    }
  }
  const yesNext = soleNext(branches.yes.id)
  const noNext = soleNext(branches.no.id)
  if (!yesNext || !noNext || yesNext.id === noNext.id)
    throw Error(`Expected distinct downstream outcomes at ${sourceId} for ${ownerId}`)
  const matchesYes = earlyExits.every((target) => target.id === yesNext.id)
  const matchesNo = earlyExits.every((target) => target.id === noNext.id)
  if (!matchesYes && !matchesNo)
    throw Error(`Condition cascade from ${ownerId} to ${sourceId} does not share a downstream outcome`)
  return { yes: yesNext, no: noNext }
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

export function formulaFlags(formula: ConditionFormula): number[] {
  switch (formula.kind) {
    case 'flag':
      return [formula.flag]
    case 'picked':
    case 'observed':
    case 'orbs':
      return []
    case 'not':
      return formulaFlags(formula.expr)
    case 'all':
    case 'any':
    case 'atLeast':
      return formula.items.flatMap(formulaFlags)
  }
}

export function isDisplayableFormula(formula: ConditionFormula): boolean {
  switch (formula.kind) {
    case 'picked':
    case 'observed':
    case 'flag':
    case 'orbs':
      return true
    case 'not':
      return isDisplayableFormula(formula.expr)
    case 'all':
    case 'any':
    case 'atLeast':
      return formula.items.every(isDisplayableFormula)
  }
}

type Normalized =
  | { kind: 'picked' | 'observed'; ref: ChoiceRef; negative: boolean }
  | { kind: 'flag'; flag: number; negative: boolean }
  | { kind: 'orbs'; minimum?: number; maximum?: number; exact?: number; negative: boolean }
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
  if (formula.kind === 'flag') return { kind: 'flag', flag: formula.flag, negative }
  if (formula.kind === 'orbs') {
    if (!negative) return { ...formula, negative: false }
    if ('minimum' in formula) return { kind: 'orbs', maximum: Math.max(0, formula.minimum - 1), negative: false }
    if ('maximum' in formula) return { kind: 'orbs', minimum: formula.maximum + 1, negative: false }
    return { kind: 'orbs', exact: formula.exact, negative: true }
  }
  throw Error(`Unsupported formula kind in formatter: ${(formula as { kind: string }).kind}`)
}

type Rules = NonNullable<NonNullable<GraphNode['comment']>['rules']>
type Segment = CommentSelectSegment
const text = (text: string): Segment => ({ kind: 'text', text })

function createFormulaRenderer(
  lang: LangKey,
  index: ReadonlyMap<string, { text: string; sectionId?: string; parentId?: string }>,
  core: Readonly<Record<string, string>>,
  options?: {
    previousVisit?: Segment[]
    contextFor?: (id: string) => Segment[]
    flagEndings?: ReadonlyMap<number, readonly string[]>
  },
) {
  const flagEndings = options?.flagEndings ?? clearEndings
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
  return function render(item: Normalized, nested = false): Segment[] {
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
    if (item.kind === 'flag') {
      const key = item.negative ? `formula.flag.${item.flag}.not` : `formula.flag.${item.flag}`
      const template = core[key]
      if (!template) throw Error(`Missing formula flag template ${key}`)
      if (!/\{\d+\}/.test(template)) return [text(template)]
      const endings = flagEndings.get(item.flag) ?? []
      const segments: Segment[] = []
      let cursor = 0
      for (const match of template.matchAll(/\{(\d+)\}/g)) {
        const start = match.index ?? 0
        if (start > cursor) segments.push(text(template.slice(cursor, start)))
        const nodeId = endings[Number(match[1])]
        const target = nodeId ? index.get(nodeId) : undefined
        if (!nodeId || !target?.sectionId) {
          throw Error(`Missing formula flag ${item.flag} target reference {${match[1]}}`)
        }
        segments.push({ kind: 'ref', ref: { kind: 'node', sectionId: target.sectionId, nodeId }, text: target.text })
        cursor = start + match[0].length
      }
      if (cursor < template.length) segments.push(text(template.slice(cursor)))
      return segments
    }
    if (item.kind === 'orbs') {
      const formatBound = (kind: 'minimum' | 'maximum' | 'exact' | 'notExact', count: number) => {
        const suffix = count === 1 && core[`formula.orbs.${kind}.one`] ? '.one' : '.other'
        const template = core[`formula.orbs.${kind}${suffix}`] ?? core[`formula.orbs.${kind}`]
        if (!template) throw Error(`Missing formula orbs template formula.orbs.${kind}`)
        return [text(template.replace('{count}', String(count)))]
      }
      if (item.minimum !== undefined) return formatBound('minimum', item.minimum)
      if (item.maximum !== undefined) return formatBound('maximum', item.maximum)
      if (item.exact !== undefined) return formatBound(item.negative ? 'notExact' : 'exact', item.exact)
      throw Error('Invalid orbs formula leaf')
    }
    const { ref, negative } = item
    const date = ref.sectionId.match(/^public\/apr-(\d+)$/)
    const segments = date ? [text('4/' + date[1] + localeSeparator(lang))] : []
    const observed = item.kind === 'observed'
    const source = observed ? ref.nodeId : index.get(ref.nodeId)?.parentId
    if (!source) throw Error('Missing formula menu for ' + ref.nodeId)
    if (observed && !negative && options?.previousVisit) {
      return [
        ...options.previousVisit.flatMap((step, i) => (i ? [text(' → '), step] : [step])),
        text(core['formula.revisit']),
        link(ref),
      ]
    }
    if (observed) segments.push(text(negative ? labels.absent : labels.observed))
    if (observed || !negative) {
      for (const step of options?.contextFor?.(source) ?? []) segments.push(step, text(' → '))
    }
    if (observed) return [...segments, link(ref)]
    segments.push(link({ sectionId: ref.sectionId, nodeId: source }), text(' → '))
    if (negative && labels.exclude) segments.push(text(labels.exclude))
    segments.push(link(ref))
    if (negative) segments.push(text(labels.skipped))
    return segments
  }
}

export function formatConditionFormula(
  formula: ConditionFormula,
  lang: LangKey,
  index: ReadonlyMap<string, { text: string; sectionId?: string; parentId?: string }>,
  core: Readonly<Record<string, string>>,
  {
    trueBranch,
    falseBranch,
    previousVisit,
    contextFor,
    flagEndings,
  }: {
    trueBranch: string
    falseBranch: string
    previousVisit?: Segment[]
    contextFor?: (id: string) => Segment[]
    flagEndings?: ReadonlyMap<number, readonly string[]>
  },
): Rules {
  const render = createFormulaRenderer(lang, index, core, { previousVisit, contextFor, flagEndings })
  const root = normalize(formula)
  if (root.kind === 'atLeast') {
    const rows: Rules = root.items.map((item) => ({
      kind: 'checklist',
      segments: render(item),
    }))
    const outcome = core['formula.atLeastOutcome']
      .replace('{minimum}', String(root.minimum))
      .replace('{total}', String(root.items.length))
      .replace(/\{(yes|no)\}/g, (_, branch) => (branch === 'yes' ? trueBranch : falseBranch))
    rows.push({ kind: 'outcome', segments: [text(outcome)] })
    return rows
  }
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

/**
 * Derive Fuko prank-loop aside note keys (from core.json) for each skill choice
 * and the Master event target directly from the verified `skills` targetRule,
 * its `atLeast` conditionFormula, menu aliases, retry jumps, and event
 * progressRequirement.
 */
export function deriveSkillAsideKeys(
  sections: Iterable<NeutralSection>,
  menuTable: MenuTable,
): Record<string, string[]> {
  const allNodes = new Map<string, NeutralSection['nodes'][number]>()
  for (const section of sections) {
    for (const node of section.nodes) allNodes.set(node.id, node)
  }

  // Group live-choice menu bindings by physical menu occurrence (scriptMenuId + scope/round)
  // so menu aliases (e.g., kappei_0130..0160 for apr25_0220..0250) inherit the same skill tier.
  const live = boundMenus(menuTable).filter((menu) => menu.role === 'live-choice')
  const aliasesByChoice = new Map<string, Set<string>>()
  const menuChoices = new Map<string, Set<string>>()
  for (const menu of live) {
    const scopeKey = JSON.stringify([
      menu.scriptMenuId,
      menu.scope ?? null,
      menu.additionalScope ?? null,
      menu.dateWrites ?? null,
      menu.round ?? null,
    ])
    const peers = live.filter(
      (other) =>
        JSON.stringify([
          other.scriptMenuId,
          other.scope ?? null,
          other.additionalScope ?? null,
          other.dateWrites ?? null,
          other.round ?? null,
        ]) === scopeKey,
    )
    const siblings = new Set<string>()
    for (const choice of menu.choices) if (choice.nodeId) siblings.add(choice.nodeId)
    for (const choice of menu.choices) {
      if (!choice.nodeId) continue
      menuChoices.set(choice.nodeId, siblings)
      const group = aliasesByChoice.get(choice.nodeId) ?? new Set<string>()
      for (const peer of peers) {
        const peerNode = peer.choiceNodes[choice.index]
        if (peerNode) group.add(peerNode)
      }
      aliasesByChoice.set(choice.nodeId, group)
    }
  }

  const out: Record<string, string[]> = {}
  const push = (id: string, key: string) => {
    const list = (out[id] ??= [])
    if (!list.includes(key)) list.push(key)
  }

  for (const node of allNodes.values()) {
    const rule = node.targetRule
    if (rule?.kind !== 'skills') continue
    if (node.progressRequirement?.kind === 'event' && node.progressRequirement.key === 'Master') {
      push(node.id, 'aside.eventMaster')
    }
    const formula = allNodes.get(rule.condition)?.conditionFormula
    if (formula?.kind !== 'all') continue
    const groups = formula.items.filter(
      (item): item is Extract<ConditionFormula, { kind: 'atLeast' }> => item.kind === 'atLeast',
    )
    const allSkillNodes = new Set<string>()
    const entries: { id: string; index: number; minimum: number }[] = []
    for (const group of groups) {
      for (const [index, item] of group.items.entries()) {
        if (item.kind !== 'picked') continue
        const canonical = item.ref.nodeId
        const variants = aliasesByChoice.get(canonical) ?? new Set([canonical])
        for (const id of variants) {
          allSkillNodes.add(id)
          entries.push({ id, index, minimum: group.minimum })
        }
      }
    }
    for (const { id, index, minimum } of entries) {
      const target = allNodes.get(id)
      if (!target) continue
      // Choices whose retry jump already carries localized retry text do not repeat an aside.
      if (target.jumps.some((jump) => jump.kind === 'retry' && jump.retry)) continue
      const hasRetryJump = target.jumps.some((jump) => jump.kind === 'retry')
      if (index >= minimum && !hasRetryJump) {
        push(id, 'aside.prankLevelOrAdvance')
      } else if (index >= minimum - 1) {
        push(id, 'aside.prankLevelOrMaster')
      } else {
        const siblings = menuChoices.get(id)
        const hasOtherSkillSibling = siblings ? [...siblings].some((s) => s !== id && allSkillNodes.has(s)) : false
        if (hasOtherSkillSibling) push(id, 'aside.prankLevelUp')
      }
    }
  }
  return out
}

export function formatAvailabilityFormula(
  formula: ConditionFormula,
  lang: LangKey,
  index: ReadonlyMap<string, { text: string; sectionId?: string; parentId?: string }>,
  core: Readonly<Record<string, string>>,
  options?: { flagEndings?: ReadonlyMap<number, readonly string[]> },
): CommentSelectSegment[] {
  return createFormulaRenderer(lang, index, core, options)(normalize(formula))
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

export function findRouteCommit(section: NeutralSection, node: NeutralSection['nodes'][number]) {
  if (!section.sectionId.startsWith('public/') || node.kind !== 'selection') return undefined
  const byId = new Map(section.nodes.map((item) => [item.id, item]))
  const options = section.edges
    .filter((edge) => edge.from === node.id)
    .map((edge) => byId.get(edge.to))
    .filter((child): child is NeutralSection['nodes'][number] => child?.kind === 'option')
  if (options.length !== 2) return undefined
  const commits: { option: NeutralSection['nodes'][number]; routeId: string }[] = []
  const stays: NeutralSection['nodes'][number][] = []
  for (const option of options) {
    const nexts = section.edges
      .filter((edge) => edge.from === option.id)
      .map((edge) => byId.get(edge.to))
      .filter((item): item is NeutralSection['nodes'][number] => Boolean(item))
    const jump = [option, ...nexts]
      .flatMap((item) => item.jumps)
      .find((item) => item.kind === 'transition' && !item.target.sectionId.startsWith('public/'))
    if (jump) {
      commits.push({ option, routeId: jump.target.sectionId })
    } else {
      const endsRun = nexts.some((item) => item.kind === 'quit')
      const dayJump = [option, ...nexts]
        .flatMap((item) => item.jumps)
        .find((item) => item.kind === 'transition' && item.target.sectionId.startsWith('public/'))
      if (!dayJump && !endsRun) stays.push(option)
    }
  }
  if (commits.length !== 1 || stays.length !== 1) return undefined
  const { option, routeId } = commits[0]
  const leaveOption = stays[0]
  const exitsOthers = option.routeBadges.some((badge) => badge.effect === 'exit')
  return { option, leaveOption, routeId, exitsOthers }
}
