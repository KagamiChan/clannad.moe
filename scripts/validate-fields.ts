import { formulaBranches } from '../web/src/condition-formula.ts'
import { z } from 'zod'
import { classifyDetailNode, nodeSchemas } from '../web/src/node-schema.ts'
import type { ConditionFormula, Edge, NeutralSection, NeutralComment, NeutralNode } from '../web/src/types.ts'

// Required-field guards shared by the canonical validator and its focused
// malformed-input regression. TypeScript made the old unchecked accesses look
// safe, so these checks keep missing manual/route fields a hard failure.

export type Check = (condition: unknown, message: string) => void

export interface ManualEntryFields {
  id?: string
  labelId?: unknown
  textId?: unknown
  jumps?: unknown
  comment?: unknown
}

export interface ManualFields {
  header?: { dateId?: unknown }
  contents?: unknown
  legendText?: unknown
  legendComments?: unknown
  credits?: { textId?: unknown }
}

export interface RouteSectionFields {
  sectionId?: string
  titleId?: unknown
}

export interface RouteFields {
  id?: string
  labelId?: unknown
  sections?: unknown
}

function entriesOf(value: unknown): ManualEntryFields[] {
  return Array.isArray(value) ? (value as ManualEntryFields[]) : []
}

function isText(value: unknown): value is string {
  return typeof value === 'string' && value.length > 0
}

export function checkManualRequiredFields(manual: ManualFields, check: Check): void {
  check(Array.isArray(manual.contents), 'manual.contents missing')
  check(Array.isArray(manual.legendText), 'manual.legendText missing')
  check(Array.isArray(manual.legendComments), 'manual.legendComments missing')
  if (manual.header)
    check(isText(manual.header.dateId), 'manual.header.dateId missing')
  for (const entry of entriesOf(manual.contents)) {
    check(isText(entry.labelId), `manual contents ${entry.id} labelId missing`)
    check(Array.isArray(entry.jumps), `manual contents ${entry.id} jumps missing`)
  }
  for (const entry of entriesOf(manual.legendText))
    check(isText(entry.textId), `manual legendText ${entry.id} textId missing`)
  for (const entry of entriesOf(manual.legendComments)) {
    check(isText(entry.textId), `manual legendComments ${entry.id} textId missing`)
    check(!!entry.comment, `manual legendComments ${entry.id} comment missing`)
  }
  if (manual.credits)
    check(isText(manual.credits.textId), 'manual.credits.textId missing')
}

export function checkRouteRequiredFields(
  routes: readonly RouteFields[] | undefined,
  check: Check,
): void {
  for (const route of routes ?? []) {
    const sections = Array.isArray(route.sections)
      ? (route.sections as RouteSectionFields[])
      : []
    for (const section of sections)
      check(
        section.titleId === undefined,
        `route ${route.id} section ${section.sectionId} still carries titleId`,
      )
  }
}

export function checkSectionRouteBadges(
  section: {
    nodes: Pick<NeutralNode, 'id' | 'kind' | 'routeBadges'>[]
    edges: Pick<Edge, 'from' | 'to'>[]
  },
  check: Check,
): void {
  const options = new Map<string, Map<string, string>>()
  for (const node of section.nodes) {
    const effects = new Map<string, string>()
    for (const { key, effect } of node.routeBadges) {
      if (effect !== 'enter' && effect !== 'exit') continue
      check(!effects.has(key), `duplicate route badge ${key} on ${node.id}`)
      effects.set(key, effect)
    }
    if (node.kind === 'option') options.set(node.id, effects)
  }
  for (const menu of section.nodes) {
    if (menu.kind !== 'selection') continue
    const children = new Set(section.edges.filter(edge => edge.from === menu.id)
      .map(edge => options.get(edge.to)).filter(child => child !== undefined))
    if (children.size < 2) continue
    const [first, ...others] = children
    for (const [key, effect] of first)
      check(!others.every(child => child.get(key) === effect),
        `all options of ${menu.id} carry ${effect}:${key}`)
  }
}

// A not-triggered badge can also qualify an actual answer. Only a branch
// devoted entirely to the skipped menu can omit the option reference.
export function matchesMenuTitle(lang: string, title: string, source: string): boolean {
  if (!title || !source) return false
  return lang === 'en'
    ? title.toLowerCase().endsWith(source.toLowerCase())
    : title.endsWith(source)
}

export function checkMenuBranch(
  child: Pick<NeutralNode, 'id' | 'choiceRef' | 'skippedOnly'>,
  label: string | undefined,
  check: Check,
) {
  if (child.skippedOnly === true) {
    check(!child.choiceRef, `skippedOnly conflicts with choiceRef on ${child.id}`)
  } else if (label !== 'Yes' && label !== 'No') {
    check(!!child.choiceRef, `missing choiceRef on menu condition branch ${child.id}`)
  }
}

export function checkConditionFormula(
  formula: ConditionFormula,
  nodes: ReadonlyMap<string, { sectionId: string; node: { kind: string } }>,
  parents: ReadonlyMap<string, string>,
  routes: ReadonlySet<string>,
  check: Check,
) {
  function visit(expr: ConditionFormula) {
    switch (expr?.kind) {
      case 'picked':
      case 'observed': {
        const target = nodes.get(expr.ref?.nodeId)
        check(target && target.sectionId === expr.ref.sectionId, `invalid ${expr.kind} reference ${expr.ref?.nodeId}`)
        if (expr.kind === 'picked') {
          check(target?.node.kind === 'option' && parents.has(expr.ref.nodeId), 'expected a live menu option')
        }
        break
      }
      case 'not': visit(expr.expr); break
      case 'all':
      case 'any':
        if (expr.routes !== undefined) {
          check(Array.isArray(expr.routes) && expr.routes.length, 'empty or invalid routes list')
          if (Array.isArray(expr.routes)) {
            for (const route of expr.routes) check(routes.has(route), `invalid route ${route}`)
          }
        }
        check(Array.isArray(expr.items) && expr.items.length, `empty or invalid ${expr.kind} group`)
        if (Array.isArray(expr.items)) expr.items.forEach(visit)
        break
      default: check(false, 'unknown condition formula')
    }
  }
  visit(formula)
}

export function validCommentTarget(color: 'red' | 'blue', kind: string): boolean {
  return kind === 'option' || (color === 'blue' && ['selection', 'condition', 'quit'].includes(kind))
}

export function checkCommentTemplates(comment: NeutralComment, values: Record<string, string>, check: Check) {
  const refs = comment.selectRefs ?? []
  const used = new Set<number>()
  const ids = [comment.selectId, comment.cautionId, comment.eventNoteId,
    ...comment.optionGroups.map(group => group.eventNoteId), ...comment.rules?.map(rule => rule.textId) ?? []]
  for (const id of ids) {
    if (!id) continue
    const template = values[id]
    check(typeof template === 'string', `missing comment template ${id}`)
    if (typeof template !== 'string') continue
    if (comment.rules?.some(rule => rule.textId === id)) check(!!template.trim(), `empty rule ${id}`)
    for (const match of template.matchAll(/\{(\d+)\}/g)) {
      const index = Number(match[1])
      used.add(index)
      check(index < refs.length, `${id} placeholder {${index}} out of range`)
    }
    check(!/[<>{}]/.test(template.replace(/\{\d+\}/g, '')), `${id} contains stray markup`)
    for (const match of template.matchAll(/请参见「([^」]+)」路线攻略|Continue in the (.+?) route guide|「([^」]+)」ルートを参照/g)) {
      const token = (match[1] ?? match[2] ?? match[3]).match(/^\{(\d+)\}$/)
      check(token && refs[Number(token[1])]?.kind === 'route', `${id} contains an unlinked route guide`)
    }
  }
  for (let i = 0; i < refs.length; i++) check(used.has(i), `drops selectRefs[${i}]`)
}

export const schemas = nodeSchemas(z)

export function checkNodeSchema(section: NeutralSection, liveMenus: ReadonlySet<string>, check: Check) {
  for (const node of section.nodes) {
    if (node.conditionFormula) formulaBranches(section, node.id)
    const { semanticKind } = classifyDetailNode(node, section, liveMenus)
    const result = schemas.semantic.safeParse({ ...node, semanticKind, live: liveMenus.has(node.id) })
    if (!result.success) check(false, `${node.id} (${semanticKind}): ${result.error.message}`)
  }
}

const steamText = z.strictObject({ title: z.string().trim().min(1), description: z.string().trim().min(1) })
const steamBase = {
  id: z.string().regex(/^ACH_[A-Z_]+$/), flag: z.int(), hidden: z.boolean(),
  'zh-CN': steamText, en: steamText, ja: steamText,
}
export const steamCatalogSchema = z.array(z.discriminatedUnion('kind', [
  z.strictObject({ ...steamBase, kind: z.literal('target'), targetId: z.string().min(1), clearFlag: z.literal(2).optional() }),
  z.strictObject({ ...steamBase, kind: z.literal('orbs'), requiredOrbs: z.literal([1, 13]) }),
  z.strictObject({ ...steamBase, kind: z.literal('prologue'), nodeId: z.string().min(1) }),
  z.strictObject({ ...steamBase, kind: z.literal('all-achievements') }),
])).length(22).refine(items => new Set(items.map(a => a.id)).size === 22 &&
  items.every((a, i) => a.flag === 101 + i && a.hidden === (i >= 2) &&
    (i === 0 ? a.kind === 'prologue' && a.id === 'ACH_PROLOGUE'
      : i === 1 ? a.kind === 'all-achievements' && a.id === 'ACH_SCENARIO_CLEAR'
      : i === 13 || i === 14 ? a.kind === 'orbs' && a.requiredOrbs === (i === 13 ? 1 : 13)
      : a.kind === 'target' && a.clearFlag === (a.id === 'ACH_FUKO' ? 2 : undefined))),
'Expected unique Steam achievements in flag order with official visibility and kinds')
