import { conditionFormulaSchema } from './node-schema.ts'
import type { Edge, NeutralNode, NeutralSection } from './types.ts'
import type { z } from 'zod'

export type AvailabilityRole = 'condition-summary' | 'side-effect' | 'downstream-chain'

export function menuSchema(zod: typeof z) {
  const z = zod
  const id = z.string().regex(/^\S+$/)
  const scene = z.string().regex(/^seen\d+\.ss$/)
  const line = z.int().nonnegative()
  const coordinate = z.strictObject({ scene, line })
  const serial = z.string().regex(/^\d{8}$/)
  const promptSource = coordinate.extend({ serial, trailingSilence: serial.optional() })
  const scope = coordinate.extend({ taken: z.boolean() })
  const scriptGuard = scope.extend({ conjunct: line.optional(), disjunct: line.optional() })
  const availabilityGuards = z
    .array(scriptGuard.extend({ scope: scriptGuard.optional() }))
    .min(1)
    .optional()
  const formula = conditionFormulaSchema(z)
  const availabilityRole = z.enum(['condition-summary', 'side-effect', 'downstream-chain'])
  const alternate = z.strictObject({ availability: formula, promptSource })
  const alternatePrompt = z.union([
    alternate.extend({ promptId: id }),
    alternate.extend({ returnGuard: scriptGuard, returnNextMenuId: id }),
  ])
  const choice = z.strictObject({ serial: id, index: line, line: line.nullish(), textId: id.optional() })
  const variant = z.strictObject({
    id,
    partnerId: id,
    partnerNodeId: id,
    promptId: id.optional(),
    promptSource: promptSource.optional(),
    active: z.boolean(),
    choices: z.array(choice.extend({ textId: id })).min(1),
  })
  const menu = z.strictObject({
    scene,
    menuLine: line,
    promptId: id.optional(),
    promptSource: promptSource.optional(),
    sectionId: id.optional(),
    visibility: z.literal('hidden').optional(),
    variants: z.array(variant).optional(),
    choices: z
      .array(
        choice.extend({
          extra: z.boolean().optional(),
          outcome: z
            .strictObject({
              kind: z.enum(['advance', 'exit']),
              textId: id,
            })
            .optional(),
        }),
      )
      .min(1),
  })
  const noteRef = z.discriminatedUnion('kind', [
    z.strictObject({ kind: z.literal('node'), sectionId: id, nodeId: id, textId: id.optional() }),
    z.strictObject({ kind: z.literal('route'), routeId: id, effect: z.literal('enter') }),
  ])
  const binding = z.strictObject({
    scriptMenuId: id,
    parentId: id,
    promptId: id.optional(),
    promptSource: promptSource.optional(),
    role: z.enum(['live-choice', 'historical-choice', 'historical-reference']),
    noteId: id.optional(),
    noteRefs: z.array(noteRef).min(1).optional(),
    variantNoteId: id.optional(),
    variantNoteRefs: z.array(noteRef).min(1).optional(),
    availability: formula.optional(),
    availabilityGuards,
    choiceNodes: z.array(id.nullable()),
    alternateScriptMenuIds: z.array(id).optional(),
    scope: scope.optional(),
    additionalScope: z.array(scope).min(1).optional(),
    dateWrites: z.array(coordinate).min(1).optional(),
    round: z.strictObject({ resetLine: line, count: line }).optional(),
  })
  return z.strictObject({
    schemaVersion: z.literal(2),
    menus: z.record(id, menu),
    alternatePrompts: z.record(serial, z.array(alternatePrompt).min(1)),
    bindings: z.array(binding),
    nodes: z.record(
      id,
      z.strictObject({
        returnMenuId: id.optional(),
        availability: formula.optional(),
        availabilityRole: availabilityRole.optional(),
        availabilityGuards,
        availabilityTarget: id.optional(),
        restoreCandidate: id.optional(),
        menuRefs: z.array(id).optional(),
      }),
    ),
  })
}

export type MenuTable = Omit<z.infer<ReturnType<typeof menuSchema>>, 'schemaVersion'>

export function boundMenus(table: MenuTable) {
  return table.bindings.flatMap((binding) => {
    const menu = table.menus[binding.scriptMenuId]
    if (menu.visibility === 'hidden') return []
    const source = binding.promptSource ?? menu.promptSource
    return [
      {
        ...menu,
        ...binding,
        alternatePrompts: source && table.alternatePrompts[source.serial],
        choices: menu.choices.map((choice) => ({ ...choice, nodeId: binding.choiceNodes[choice.index] })),
      },
    ]
  })
}

export type BoundMenu = ReturnType<typeof boundMenus>[number]

export function choiceParents(table: MenuTable) {
  const parents = new Map<string, string>()
  for (const menu of boundMenus(table)) {
    if (menu.role !== 'live-choice') continue
    for (const choice of menu.choices) if (choice.nodeId) parents.set(choice.nodeId, menu.parentId)
  }
  return parents
}

/** Retries use the source card's return link. Inactive final-shot options
 * appear in the menu's formation list instead of the active choice diagram. */
export function isDrawnEdge(edge: Edge): boolean {
  return edge.source !== 'retry' && edge.source !== 'variant'
}

type MenuHint =
  | { kind: 'reduced'; exit: NeutralNode; detours: NeutralNode[] }
  | { kind: 'master' }
  | { kind: 'return'; date: NeutralNode; event: NeutralNode; menu: NeutralNode }
  | {
      kind: 'search'
      menu: NeutralNode
      rooms: number
      check: NeutralNode
      choice: NeutralNode
      yes: NeutralNode
      no: NeutralNode
    }

/** Resolve loop instructions once, using the same menu bindings and edges as planning. */
export function menuHints(section: NeutralSection) {
  const hints = new Map<string, MenuHint>()
  const nodes = new Map(section.nodes.map((n) => [n.id, n]))
  const children = new Map<string, NeutralNode[]>()
  const parents = new Map<string, NeutralNode | undefined>()
  for (const edge of section.edges) {
    if (!isDrawnEdge(edge)) continue
    const to = nodes.get(edge.to)
    if (!to) continue
    if (!children.has(edge.from)) children.set(edge.from, [])
    children.get(edge.from)!.push(to)
    parents.set(edge.to, parents.has(edge.to) ? undefined : nodes.get(edge.from))
  }
  function onlyChild(id: string) {
    const list = children.get(id)
    return list?.length === 1 ? list[0] : undefined
  }
  for (const node of section.nodes) {
    const options = children.get(node.id) ?? []
    const detours = options.filter((option) => option.returnsToReducedMenu)
    if (detours.length) {
      const exits = options.filter((option) => !option.returnsToReducedMenu)
      if (exits.length !== 1 || detours.length !== 2) throw Error('Invalid reduced menu at ' + node.id)
      hints.set(node.id, { kind: 'reduced', exit: exits[0], detours })
    }
    for (const jump of node.jumps) {
      // A panel with a retry-only option needs per-choice outcomes.
      if (
        jump.kind === 'retry' &&
        !node.retryAfter &&
        children.get(jump.target.nodeId)?.every((option) => children.has(option.id))
      )
        hints.set(jump.target.nodeId, { kind: 'master' })
      if (jump.kind !== 'menuReturn') continue
      const menu = nodes.get(jump.target.nodeId)
      if (!menu) continue
      if (menu.searchRooms) {
        const check = onlyChild(node.id)
        const arms = (check && children.get(check.id)) ?? []
        const picked = arms.find((arm) => arm.choiceRef && !arm.includesSkipped)
        const skipped = arms.find((arm) => arm.includesSkipped)
        const choice = picked?.choiceRef && nodes.get(picked.choiceRef.nodeId)
        const yes = picked && onlyChild(picked.id)
        const no = skipped && onlyChild(skipped.id)
        if (!check || arms.length !== 2 || !choice || !yes || !no)
          throw Error('Invalid search continuation at ' + node.id)
        hints.set(node.id, { kind: 'search', menu, rooms: menu.searchRooms.length, check, choice, yes, no })
      } else if (node.comment && !options.length) {
        const event = parents.get(menu.id)
        const date = event && parents.get(event.id)
        if (event && date?.kind === 'date') hints.set(node.id, { kind: 'return', date, event, menu })
      }
    }
  }
  return hints
}

export function uncardedExit(menu: BoundMenu, edges: Edge[]) {
  if (!menu.choices.some((choice) => !choice.nodeId && choice.outcome?.kind === 'exit')) return
  const exits = edges.filter(
    (edge) => edge.from === menu.parentId && isDrawnEdge(edge) && !menu.choiceNodes.includes(edge.to),
  )
  if (exits.length !== 1) throw Error('Expected one unbound exit for ' + menu.parentId)
  return exits[0].to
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
      if (dayJump || endsRun) return undefined
    }
  }
  if (commits.length !== 1) return undefined
  const { option, routeId } = commits[0]
  const exitsOthers = option.routeBadges.some((badge) => badge.effect === 'exit')
  return { option, routeId, exitsOthers }
}
