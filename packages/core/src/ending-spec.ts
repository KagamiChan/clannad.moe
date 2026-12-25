import { formulaRefs } from './condition-formula.ts'
import { localeParenPair, localeSeparator, localeSlash, type LangKey } from './language.ts'
import type { ChoiceRef, CommentSelectSegment, ConditionFormula, EndingOrbAward, EndingSpec } from './types.ts'

export type EndingNodeIndex = ReadonlyMap<string, { text: string; parentId?: string }>

type Segment = CommentSelectSegment
const text = (value: string): Segment => ({ kind: 'text', text: value })

export function endingSpecRefs(spec: EndingSpec): ChoiceRef[] {
  const refs: ChoiceRef[] = []
  if (spec.requires) refs.push(...formulaRefs(spec.requires))
  if (spec.orbAward && 'cardRef' in spec.orbAward) refs.push(spec.orbAward.cardRef)
  if (spec.replayBranch) {
    refs.push(spec.replayBranch.clearEndingRef)
    if (spec.replayBranch.firstClear.requires) refs.push(...formulaRefs(spec.replayBranch.firstClear.requires))
    if (spec.replayBranch.firstClear.outcomeRef) refs.push(spec.replayBranch.firstClear.outcomeRef)
    refs.push(...formulaRefs(spec.replayBranch.replay.requires))
    if (spec.replayBranch.replay.alternate) {
      refs.push(spec.replayBranch.replay.alternate.choiceRef)
      refs.push(spec.replayBranch.replay.alternate.endingRef)
    }
  }
  return refs
}

function formulaRoutes(formula: ConditionFormula): string[] {
  switch (formula.kind) {
    case 'picked':
    case 'observed':
    case 'flag':
    case 'orbs':
      return []
    case 'not':
      return formulaRoutes(formula.expr)
    case 'all':
    case 'any':
      return [...(formula.routes ?? []), ...formula.items.flatMap(formulaRoutes)]
    case 'atLeast':
      return formula.items.flatMap(formulaRoutes)
  }
}

export function endingSpecRoutes(spec: EndingSpec): string[] {
  const routes: string[] = []
  if (spec.requires) routes.push(...formulaRoutes(spec.requires))
  if (spec.orbAward && 'routeId' in spec.orbAward) routes.push(spec.orbAward.routeId)
  if (spec.replayBranch) {
    if (spec.replayBranch.firstClear.requires) routes.push(...formulaRoutes(spec.replayBranch.firstClear.requires))
    routes.push(...formulaRoutes(spec.replayBranch.replay.requires))
  }
  return routes
}

type Normalized =
  | { kind: 'picked'; ref: ChoiceRef; negative: boolean }
  | { kind: 'observed'; ref: ChoiceRef; negative: boolean }
  | { kind: 'flag'; flag: number; negative: boolean }
  | { kind: 'orbs'; minimum?: number; maximum?: number; exact?: number; negative: boolean }
  | { kind: 'all'; routes?: string[]; items: Normalized[] }
  | { kind: 'any'; routes?: string[]; items: Normalized[] }
  | { kind: 'atLeast'; minimum: number; items: Normalized[] }

function normalize(formula: ConditionFormula, negative = false): Normalized {
  if (formula.kind === 'not') return normalize(formula.expr, !negative)
  if (formula.kind === 'atLeast') {
    const minimum = negative ? formula.items.length - formula.minimum + 1 : formula.minimum
    return { kind: 'atLeast', minimum, items: formula.items.map((item) => normalize(item, negative)) }
  }
  if (formula.kind === 'all' || formula.kind === 'any') {
    if (formula.kind === 'any' && formula.contextChoice) {
      return normalize(
        formula.items.find((item) => item.kind === 'picked' && item.ref.nodeId === formula.contextChoice)!,
        negative,
      )
    }
    const kind = negative ? (formula.kind === 'all' ? 'any' : 'all') : formula.kind
    return { kind, routes: formula.routes, items: formula.items.map((item) => normalize(item, negative)) }
  }
  if (formula.kind === 'orbs') {
    return {
      kind: 'orbs',
      minimum: 'minimum' in formula ? formula.minimum : undefined,
      maximum: 'maximum' in formula ? formula.maximum : undefined,
      exact: 'exact' in formula ? formula.exact : undefined,
      negative,
    }
  }
  if (formula.kind === 'flag') return { kind: 'flag', flag: formula.flag, negative }
  return { ...formula, negative }
}

function interpolateTemplate(template: string, slots: Readonly<Record<string, Segment[]>>): Segment[] {
  const out: Segment[] = []
  let last = 0
  for (const match of template.matchAll(/\{([a-zA-Z0-9_]+)\}/g)) {
    const at = match.index ?? 0
    if (at > last) out.push(text(template.slice(last, at)))
    const replacement = slots[match[1]]
    if (replacement) out.push(...replacement)
    else out.push(text(match[0]))
    last = at + match[0].length
  }
  if (last < template.length) out.push(text(template.slice(last)))
  return out
}

function renderOrbBound(
  item: Extract<Normalized, { kind: 'orbs' }>,
  core: Readonly<Record<string, string>>,
): Segment[] {
  if (item.exact !== undefined) {
    const key = item.negative ? 'endingSpec.orbs.notExact' : 'endingSpec.orbs.exact'
    return [text((core[key] ?? '{count}').replace('{count}', String(item.exact)))]
  }
  if (item.minimum !== undefined) {
    if (item.negative) {
      const max = Math.max(0, item.minimum - 1)
      return [text((core['endingSpec.orbs.max'] ?? '{count}').replace('{count}', String(max)))]
    }
    if (item.minimum === 1 && core['endingSpec.orbs.minOne']) {
      return [text(core['endingSpec.orbs.minOne'])]
    }
    return [text((core['endingSpec.orbs.min'] ?? '{count}').replace('{count}', String(item.minimum)))]
  }
  const maximum = item.maximum ?? 0
  if (item.negative) {
    return [text((core['endingSpec.orbs.min'] ?? '{count}').replace('{count}', String(maximum + 1)))]
  }
  return [text((core['endingSpec.orbs.max'] ?? '{count}').replace('{count}', String(maximum)))]
}

function renderFlag(item: Extract<Normalized, { kind: 'flag' }>, core: Readonly<Record<string, string>>): Segment[] {
  const key = item.negative ? `endingSpec.flag.${item.flag}.absent` : `endingSpec.flag.${item.flag}`
  const label = core[key]
  if (!label) throw Error(`Missing endingSpec flag label ${key}`)
  return [text(label)]
}

function createSpecFormulaRenderer(lang: LangKey, index: EndingNodeIndex, core: Readonly<Record<string, string>>) {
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
    if (!target) throw Error('Missing endingSpec reference ' + ref.nodeId)
    return { kind: 'ref', ref: { kind: 'node', ...ref }, text: target.text }
  }
  return function render(item: Normalized, nested = false): Segment[] {
    if (item.kind === 'orbs') return renderOrbBound(item, core)
    if (item.kind === 'flag') return renderFlag(item, core)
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
    if (item.kind === 'all' || item.kind === 'any') {
      const segments: Segment[] = []
      const [openParen, closeParen] = localeParenPair(lang)
      if (item.routes?.length) {
        item.routes.forEach((routeId, i) => {
          if (i) segments.push(text(localeSlash(lang)))
          segments.push({
            kind: 'ref',
            ref: { kind: 'route', routeId },
            text: core['route.' + routeId + '.title'] ?? core['route.' + routeId + '.label'] ?? routeId,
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
    if (item.kind === 'observed') {
      const source = index.get(ref.nodeId)?.parentId
      if (source) {
        if (negative) segments.push(text(labels.absent))
        segments.push(link({ sectionId: ref.sectionId, nodeId: source }), text(' → '), link(ref))
        return segments
      }
      segments.push(text(negative ? labels.absent : labels.observed))
      segments.push(link(ref))
      return segments
    }
    const source = index.get(ref.nodeId)?.parentId
    if (!source) {
      if (negative && labels.exclude) segments.push(text(labels.exclude))
      segments.push(link(ref))
      if (negative) segments.push(text(labels.skipped))
      return segments
    }
    segments.push(link({ sectionId: ref.sectionId, nodeId: source }), text(' → '))
    if (negative && labels.exclude) segments.push(text(labels.exclude))
    segments.push(link(ref))
    if (negative) segments.push(text(labels.skipped))
    return segments
  }
}

function routeLink(routeId: string, core: Readonly<Record<string, string>>): Segment {
  const pattern = core.ui_route_name ?? '{route}'
  const key = 'route.' + routeId
  const title = core[key + '.title']
  const label = title ? pattern.replace('{route}', title) : (core[key + '.name'] ?? core[key + '.label'] ?? routeId)
  return { kind: 'ref', ref: { kind: 'route', routeId }, text: label }
}

function nodeLink(ref: ChoiceRef, index: EndingNodeIndex): Segment {
  const target = index.get(ref.nodeId)
  if (!target) throw Error('Missing endingSpec reference ' + ref.nodeId)
  return { kind: 'ref', ref: { kind: 'node', ...ref }, text: target.text }
}

function formatOrbAward(
  award: EndingOrbAward,
  index: EndingNodeIndex,
  core: Readonly<Record<string, string>>,
): Segment[] {
  switch (award.kind) {
    case 'firstClear':
      return interpolateTemplate(core['endingSpec.orb.firstClear'], {
        card: [nodeLink(award.cardRef, index)],
      })
    case 'deferred':
      return interpolateTemplate(core['endingSpec.orb.deferred'], {
        card: [nodeLink(award.cardRef, index)],
        route: [routeLink(award.routeId, core)],
      })
    case 'optional':
      return interpolateTemplate(core['endingSpec.orb.optional'], {
        card: [nodeLink(award.cardRef, index)],
      })
    case 'spend':
      return interpolateTemplate(core['endingSpec.orb.spend'], {
        count: [text(String(award.minOrbs))],
      })
    case 'noneOnReplay':
      return interpolateTemplate(core['endingSpec.orb.noneOnReplay'], {
        route: [routeLink(award.routeId, core)],
      })
  }
}

export function formatEndingSpec(
  spec: EndingSpec,
  lang: LangKey,
  index: EndingNodeIndex,
  core: Readonly<Record<string, string>>,
): { text: string; segments: CommentSelectSegment[] } {
  const renderFormula = createSpecFormulaRenderer(lang, index, core)
  const parts: Segment[][] = []

  if (spec.requires) {
    const rendered = renderFormula(normalize(spec.requires))
    parts.push(interpolateTemplate(core['endingSpec.requires'], { formula: rendered }))
  }

  if (spec.replayBranch) {
    const { clearEndingRef, firstClear, replay } = spec.replayBranch
    if (firstClear.outcomeRef && firstClear.requires) {
      parts.push(
        interpolateTemplate(core['endingSpec.firstClear.requiresOutcome'], {
          formula: renderFormula(normalize(firstClear.requires)),
          outcome: [nodeLink(firstClear.outcomeRef, index)],
        }),
      )
    } else if (firstClear.outcomeRef) {
      parts.push(
        interpolateTemplate(core['endingSpec.firstClear.auto'], {
          outcome: [nodeLink(firstClear.outcomeRef, index)],
        }),
      )
    } else if (firstClear.requires) {
      parts.push(
        interpolateTemplate(core['endingSpec.firstClear.requires'], {
          formula: renderFormula(normalize(firstClear.requires)),
        }),
      )
    }
    parts.push(
      interpolateTemplate(core['endingSpec.replay.requires'], {
        ending: [nodeLink(clearEndingRef, index)],
        formula: renderFormula(normalize(replay.requires)),
      }),
    )
    if (replay.alternate) {
      parts.push(
        interpolateTemplate(core['endingSpec.replay.alternate'], {
          choice: [nodeLink(replay.alternate.choiceRef, index)],
          ending: [nodeLink(replay.alternate.endingRef, index)],
        }),
      )
    }
  }

  if (spec.orbAward) {
    parts.push(formatOrbAward(spec.orbAward, index, core))
  }

  const joiner = lang === 'en' ? ' ' : ''
  const segments: Segment[] = []
  parts.forEach((part, i) => {
    if (i && joiner) segments.push(text(joiner))
    segments.push(...part)
  })
  return {
    text: segments.map((s) => s.text).join(''),
    segments,
  }
}
