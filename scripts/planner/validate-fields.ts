import {
  formulaBranches,
  formulaOutcomes,
  isDisplayableFormula,
  isFormattableFormula,
} from '@clannad/core/condition-formula'
import { z } from 'zod'
import { classifyDetailNode, nodeSchemas } from '@clannad/core/node-schema'
import type { ChoiceRef, ConditionFormula, Edge, NeutralSection, NeutralNode } from '@clannad/core/types'

export type Check = (condition: unknown, message: string) => void

interface RouteSectionFields {
  sectionId?: string
  titleId?: unknown
}

export interface RouteFields {
  id?: string
  labelId?: unknown
  sections?: unknown
}

export function checkRouteRequiredFields(routes: readonly RouteFields[] | undefined, check: Check): void {
  for (const route of routes ?? []) {
    const sections = Array.isArray(route.sections) ? (route.sections as RouteSectionFields[]) : []
    for (const section of sections)
      check(section.titleId === undefined, `route ${route.id} section ${section.sectionId} still carries titleId`)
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
    const children = new Set(
      section.edges
        .filter((edge) => edge.from === menu.id)
        .map((edge) => options.get(edge.to))
        .filter((child) => child !== undefined),
    )
    if (children.size < 2) continue
    const exits = new Set<string>()
    for (const child of children) {
      for (const [key, effect] of child) if (effect === 'exit') exits.add(key)
    }
    for (const key of exits)
      check(
        [...children].some((child) => child.get(key) === 'enter'),
        `${menu.id}:missing-enter:${key}`,
      )
    const [first, ...others] = children
    for (const [key, effect] of first)
      check(!others.every((child) => child.get(key) === effect), `all options of ${menu.id} carry ${effect}:${key}`)
  }
}

// A not-triggered badge can also qualify an actual answer. Only a branch
// devoted entirely to the skipped menu can omit the option reference.
export function checkMenuBranch(child: Pick<NeutralNode, 'id' | 'choiceRef' | 'skippedOnly'>, check: Check) {
  if (child.skippedOnly === true) {
    check(!child.choiceRef, `skippedOnly conflicts with choiceRef on ${child.id}`)
  } else {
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
      case 'flag':
        check(Number.isInteger(expr.flag) && expr.flag >= 0, 'invalid persistent flag')
        break
      case 'orbs': {
        const bounds = [
          'minimum' in expr ? expr.minimum : undefined,
          'maximum' in expr ? expr.maximum : undefined,
          'exact' in expr ? expr.exact : undefined,
        ].filter((v) => v !== undefined)
        check(
          bounds.length === 1 && Number.isInteger(bounds[0]) && bounds[0] >= 0,
          'expected exactly one non-negative orb bound',
        )
        break
      }
      case 'not':
        visit(expr.expr)
        break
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
      case 'atLeast':
        check(
          Number.isInteger(expr.minimum) &&
            expr.minimum >= 1 &&
            Array.isArray(expr.items) &&
            expr.minimum <= expr.items.length,
          'invalid atLeast formula',
        )
        if (Array.isArray(expr.items)) expr.items.forEach(visit)
        break
      default:
        check(false, 'unknown condition formula')
    }
  }
  visit(formula)
}

export function checkSelectionHint(
  node: NeutralNode,
  nodes: ReadonlyMap<string, { sectionId: string; node: { kind: string } }>,
  parents: ReadonlyMap<string, string>,
  routes: ReadonlySet<string>,
  values: Readonly<Record<string, string>>,
  core: Readonly<Record<string, string>>,
  check: Check,
): void {
  const hint = node.selectionHint
  if (!hint) return
  const checkRef = (ref: ChoiceRef | undefined, label: string) => {
    if (!ref) return
    const target = nodes.get(ref.nodeId)
    check(
      target && target.sectionId === ref.sectionId,
      `${node.id}: invalid selectionHint ${label} reference ${ref.sectionId}/${ref.nodeId}`,
    )
  }
  const checkRoute = (routeId: string | undefined, label: string) => {
    if (!routeId) return
    check(routes.has(routeId) || routeId === 'koumura', `${node.id}: invalid selectionHint ${label} route ${routeId}`)
  }
  // Hard gate: selectionHint may never coexist with legacy selectId, cautionId, or asideNoteIds overrides for the same rule.
  check(node.comment?.selectId === undefined, `${node.id}: selectionHint conflicts with legacy comment.selectId`)
  const surface = 'surface' in hint && hint.surface ? hint.surface : 'select'
  if (surface === 'caution') {
    check(
      node.comment?.cautionId === undefined,
      `${node.id}: selectionHint (caution) conflicts with legacy comment.cautionId`,
    )
  } else if (node.comment?.cautionId) {
    check(
      !(values[node.comment.cautionId] ?? '').trim(),
      `${node.id}: selectionHint conflicts with non-empty legacy comment.cautionId`,
    )
  }
  if (surface === 'aside') {
    check(
      node.asideNoteIds.length === 0 && node.asideRefs === undefined,
      `${node.id}: selectionHint (aside) conflicts with legacy asideNoteIds`,
    )
  }
  switch (hint.kind) {
    case 'routeCommit':
      checkRef(hint.option, 'option')
      checkRef(hint.exitOption, 'exitOption')
      checkRoute(hint.route, 'route')
      break
    case 'formulaSummary':
      check(node.conditionFormula !== undefined, `${node.id}: formulaSummary requires conditionFormula on the node`)
      if (node.conditionFormula && Object.keys(core).length > 0) {
        check(
          isFormattableFormula(node.conditionFormula, core),
          `${node.id}: formulaSummary conditionFormula is not formattable with core templates`,
        )
      }
      checkRef(hint.reference, 'reference')
      break
    case 'lastChance':
      checkRef(hint.option, 'option')
      checkRoute(hint.route, 'route')
      checkRef(hint.target, 'target')
      checkRef(hint.earlierOption, 'earlierOption')
      checkRef(hint.exitOption, 'exitOption')
      checkRef(hint.replacedOption, 'replacedOption')
      for (const step of hint.followUp ?? []) checkRef(step, 'followUp')
      for (const r of hint.additionalRoutes ?? []) checkRoute(r, 'additionalRoutes')
      if (hint.alternateOption) {
        checkRef(hint.alternateOption.option, 'alternateOption.option')
        for (const r of hint.alternateOption.routes) checkRoute(r, 'alternateOption.routes')
      }
      if (hint.when) checkConditionFormula(hint.when, nodes, parents, routes, check)
      break
    case 'endingExclusion':
      checkRef(hint.choice, 'choice')
      for (const e of hint.excludedEndings) checkRef(e, 'excludedEndings')
      for (const e of hint.remainingEndings ?? []) checkRef(e, 'remainingEndings')
      checkRef(hint.alternativeChoice, 'alternativeChoice')
      checkRef(hint.condition, 'condition')
      checkRoute(hint.route, 'route')
      checkRoute(hint.enteredRoute, 'enteredRoute')
      checkRoute(hint.alternativeRoute, 'alternativeRoute')
      if (hint.when) checkConditionFormula(hint.when, nodes, parents, routes, check)
      break
  }
}

export function validCommentTarget(kind: string): boolean {
  return ['option', 'selection', 'condition', 'quit'].includes(kind)
}

/**
 * Strictly shrinking legacy allowlist of nodes permitted to carry unverified
 * `comment.rules` prose, mapped to their maximum allowed rule count.
 * Never add new node IDs or increase counts; delete entries as nodes migrate.
 */
export const LEGACY_COMMENT_RULES_ALLOWLIST: Readonly<Record<string, number>> = {
  apr15_0110: 2,
  apr17_0450: 3,
  apr18_0290: 2,
  apr20_0270: 3,
}

export function checkFormulaRef(
  sectionId: string,
  section: NeutralSection,
  node: NeutralNode,
  nodeIndex: ReadonlyMap<string, { sectionId: string; node: NeutralNode }>,
  check: Check,
): void {
  if (node.formulaRef === undefined) return
  const target = nodeIndex.get(node.formulaRef.nodeId)
  check(
    target !== undefined && target.sectionId === node.formulaRef.sectionId,
    `${node.id}: formulaRef target ${node.formulaRef.sectionId}/${node.formulaRef.nodeId} does not exist`,
  )
  check(
    node.formulaRef.sectionId === sectionId,
    `${node.id}: formulaRef must target a condition in the same section (${sectionId})`,
  )
  const validTarget =
    target?.node.kind === 'condition' &&
    target.node.conditionFormula !== undefined &&
    isDisplayableFormula(target.node.conditionFormula)
  check(
    validTarget,
    `${node.id}: formulaRef target ${node.formulaRef.nodeId} must be a condition with a displayable conditionFormula`,
  )
  if (validTarget && node.formulaRef.sectionId === sectionId && node.kind === 'condition') {
    try {
      formulaOutcomes(section, node.id, target.node.id)
    } catch (error) {
      check(false, `${node.id}: ${error instanceof Error ? error.message : String(error)}`)
    }
  }
}

export const schemas = nodeSchemas(z, { commentRulesAllowlist: LEGACY_COMMENT_RULES_ALLOWLIST })

export function checkNodeSchema(section: NeutralSection, liveMenus: ReadonlySet<string>, check: Check) {
  const local = new Map(section.nodes.map((n) => [n.id, n]))
  const childrenOf = (id: string) => new Set(section.edges.filter((e) => e.from === id).map((e) => e.to))
  const quizMenus = new Set<string>()
  const quizWrongOptions = new Set<string>()
  for (const node of section.nodes) {
    if (node.conditionFormula) formulaBranches(section, node.id)
    const { semanticKind } = classifyDetailNode(node, section, liveMenus)
    const result = schemas.semantic.safeParse({ ...node, semanticKind, live: liveMenus.has(node.id) })
    if (!result.success) check(false, `${node.id} (${semanticKind}): ${result.error.message}`)
    const quiz = node.shrinkingQuiz
    if (!quiz) continue
    check(quiz.menus[0] === node.id, `shrinkingQuiz owner mismatch on ${node.id}`)
    for (let i = 0; i < quiz.menus.length; i++) {
      const menuId = quiz.menus[i]
      const winId = quiz.winningChoices[i]
      check(local.get(menuId)?.kind === 'selection' && liveMenus.has(menuId), `invalid shrinkingQuiz menu ${menuId}`)
      check(
        local.get(winId)?.kind === 'option' && childrenOf(menuId).has(winId),
        `invalid shrinkingQuiz winning choice ${winId} for ${menuId}`,
      )
      quizMenus.add(menuId)
      if (i < quiz.menus.length - 1) {
        for (const childId of childrenOf(menuId)) {
          if (childId !== winId && local.get(childId)?.kind === 'option') quizWrongOptions.add(childId)
        }
      }
    }
    const firstChildren = childrenOf(quiz.menus[0])
    check(
      new Set(quiz.wrongChoices).size === quiz.wrongChoices.length &&
        quiz.wrongChoices.every(
          (id) => id !== quiz.winningChoices[0] && local.get(id)?.kind === 'option' && firstChildren.has(id),
        ),
      `invalid shrinkingQuiz wrongChoices on ${node.id}`,
    )
    const allWrongOptions = new Set<string>(quizWrongOptions)
    const lastMenuId = quiz.menus[quiz.menus.length - 1]
    const lastWinId = quiz.winningChoices[quiz.winningChoices.length - 1]
    for (const childId of childrenOf(lastMenuId)) {
      if (childId !== lastWinId && local.get(childId)?.kind === 'option') allWrongOptions.add(childId)
    }
    const goodNode = local.get(quiz.goodEnding)
    const badNode = local.get(quiz.badEnding)
    check(
      goodNode?.kind === 'quit' &&
        goodNode.endingKind !== 'bad' &&
        badNode?.kind === 'quit' &&
        badNode.endingKind === 'bad' &&
        quiz.goodEnding !== quiz.badEnding &&
        childrenOf(lastWinId).has(quiz.goodEnding) &&
        allWrongOptions.size > 0 &&
        [...allWrongOptions].every((id) => childrenOf(id).has(quiz.badEnding)),
      `invalid shrinkingQuiz endings on ${node.id}`,
    )
  }
  for (const node of section.nodes) {
    if (!quizMenus.has(node.id) && !quizWrongOptions.has(node.id)) continue
    check(
      !node.comment?.rules && !node.comment?.cautionId && !node.asideNoteIds.length,
      `shrinkingQuiz node ${node.id} must not declare manual rules, cautionId, or asideNoteIds`,
    )
  }
}

const steamBase = {
  id: z.string().regex(/^ACH_[A-Z_]+$/),
  flag: z.int(),
  hidden: z.boolean(),
}
export const steamCatalogSchema = z
  .array(
    z.discriminatedUnion('kind', [
      z.strictObject({
        ...steamBase,
        kind: z.literal('target'),
        targetId: z.string().min(1),
        independent: z.literal(true).optional(),
      }),
      z.strictObject({ ...steamBase, kind: z.literal('orbs'), requiredOrbs: z.literal([1, 13]) }),
      z.strictObject({ ...steamBase, kind: z.literal('prologue'), nodeId: z.string().min(1) }),
      z.strictObject({ ...steamBase, kind: z.literal('all-achievements') }),
    ]),
  )
  .length(22)
  .refine(
    (items) =>
      new Set(items.map((a) => a.id)).size === 22 &&
      items.every(
        (a, i) =>
          a.flag === 101 + i &&
          a.hidden === i >= 2 &&
          (i === 0
            ? a.kind === 'prologue' && a.id === 'ACH_PROLOGUE'
            : i === 1
              ? a.kind === 'all-achievements' && a.id === 'ACH_SCENARIO_CLEAR'
              : i === 13 || i === 14
                ? a.kind === 'orbs' && a.requiredOrbs === (i === 13 ? 1 : 13)
                : a.kind === 'target' && !!a.independent === (a.id === 'ACH_GAMEBOOK' || a.id === 'ACH_JET_SAITOU')),
      ),
    'Expected unique Steam achievements in flag order with official visibility and kinds',
  )

// Resolve the guide predicate independently of the wording of either answer.
export function resolveBranches(
  section: import('@clannad/core/node-schema').StoredSection,
  branches: Map<string, boolean>,
) {
  for (const node of section.nodes) {
    if (node.kind !== 'condition') continue
    const ids = new Set(section.edges.filter((e) => e.from === node.id).map((e) => e.to))
    const children = section.nodes.filter((child) => ids.has(child.id))
    const match = node.conditionMatch
    const guard = node.persistentGuard
    if (guard?.kind === 'flag' && match) throw Error('Redundant branch mapping at ' + node.id)
    if (
      guard?.kind === 'flag' &&
      !node.scriptPoints?.some((p) => {
        const site = p.predicate ?? p
        return site.scene === guard.scene && site.line === guard.line
      })
    )
      throw Error('Persistent guard moved at ' + node.id)
    if (node.progressRequirement) throw Error('Unexpected progressRequirement on condition ' + node.id)
    if (node.conditionFormula && guard) throw Error('Conflicting predicates at ' + node.id)
    if (!node.conditionFormula && !children.some((c) => !c.choiceRef && !c.skippedOnly)) {
      if (match) throw Error('Unexpected branch mapping at ' + node.id)
      continue
    }
    if (children.length !== 2) throw Error('Expected binary condition at ' + node.id)
    const values = children.map((child) => new Set(child.scriptPoints?.map((p) => p.branch)))
    const binary =
      values.every((set) => set.size === 1 && !set.has(undefined)) && values[0].has(true) !== values[1].has(true)
    if (!binary) {
      if (
        !node.conditionFormula ||
        match?.kind !== 'stage' ||
        !ids.has(match.matched) ||
        !node.scriptPoints?.every((p) => p.stage !== undefined)
      )
        throw Error('Missing or ambiguous stage outcome at ' + node.id)
      for (const child of children) branches.set(child.id, child.id === match.matched)
      continue
    }
    const allowsInvert =
      !!node.conditionRef || node.conditionFormula?.kind === 'orbs' || node.conditionFormula?.kind === 'atLeast'
    if (match && (match.kind !== 'inverted' || !allowsInvert)) throw Error('Redundant branch mapping at ' + node.id)
    for (const [i, child] of children.entries()) branches.set(child.id, values[i].has(true) !== !!match)
  }
}
