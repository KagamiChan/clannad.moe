import { isDeepStrictEqual } from 'node:util'
import { readFileSync, readdirSync } from 'node:fs'
import { z } from 'zod'
import {
  uncardedExit,
  boundMenus,
  choiceParents,
  menuHints,
  menuSchema,
  type MenuTable,
} from '@clannad/core/menu-table'
import type { StoredSection } from '@clannad/core/node-schema'
import type { PlannerTarget } from '@clannad/core/planner-types'
import { nodeLabels, routeIdForBadge } from '@clannad/core/node-labels'
import type { ConditionFormula, Manifest, NodeIndexEntry, RouteGuidance } from '@clannad/core/types'
import { formulaRefs } from '@clannad/core/condition-formula'
import { catalogSchema, type Catalog } from './catalog-schema.ts'
import { compileRouteGuidance, localizeRouteGuidance } from './route-guidance.ts'
import {
  checkFormulaRef,
  checkNodeSchema,
  resolveBranches,
  steamCatalogSchema,
  schemas,
  validCommentTarget,
} from './validate-fields.ts'

export const CANONICAL = {
  public: [
    'public/apr-14',
    'public/apr-15',
    'public/apr-16',
    'public/apr-17',
    'public/apr-18',
    'public/apr-19',
    'public/apr-20',
    'public/apr-21',
    'public/apr-22',
    'public/apr-23',
    'public/apr-24',
    'public/apr-25',
    'public/apr-26',
  ],
  misae: ['misae'],
  tomoyo: ['tomoyo'],
  yukine: ['yukine'],
  fujibayashi: ['fujibayashi'],
  kappei: ['kappei'],
  sunohara: ['sunohara'],
  kotomi: ['kotomi'],
  fuuko: ['fuuko'],
  nagisa: ['nagisa'],
  gunfight: ['gunfight'],
  'after-story': ['after-story'],
}

export const languages = ['zh', 'en', 'ja'] as const
const root = new URL('../../data/', import.meta.url)
export function readGuideJson(file: string, directory = root): unknown {
  return JSON.parse(readFileSync(new URL(file, directory), 'utf8'))
}

export class GuideValidationError extends Error {
  constructor(message: string) {
    super(message)
    this.name = 'GuideValidationError'
  }
}

function check(ok: unknown, message: string): asserts ok {
  if (!ok) throw new GuideValidationError(message)
}

const tableSchema = menuSchema(z)
const chunkSchema = z.looseObject({
  schemaVersion: z.literal(2),
  lang: z.enum(languages),
  sectionId: z.string().optional(),
  values: z.record(z.string(), z.string()),
})

export function liveQuestions(table: MenuTable) {
  const live = boundMenus(table)
    .filter((menu) => menu.role === 'live-choice')
    .sort((a, b) => a.parentId.localeCompare(b.parentId) || a.scriptMenuId.localeCompare(b.scriptMenuId))
  const firstBySite = new Map<string, (typeof live)[number]>()
  return live.map((menu) => {
    // The same instruction can host different days, conditional scenes, or
    // game rounds. Only bindings with the same occurrence scope share history.
    const site = JSON.stringify([
      menu.scriptMenuId,
      menu.scope,
      menu.additionalScope?.slice().sort((a, b) => a.scene.localeCompare(b.scene) || a.line - b.line),
      menu.dateWrites,
      menu.round,
    ])
    const first = firstBySite.get(site) ?? menu
    firstBySite.set(site, first)
    return { menu, first }
  })
}

function checkMenus(table: MenuTable, owners: Map<string, string>, sections: Map<string, StoredSection>) {
  const { menus, bindings } = table
  const prompts = new Set<string>()
  function checkPromptSource(id: string, item: { promptId?: string; promptSource?: unknown }) {
    check(!!item.promptId === !!item.promptSource, 'expected paired promptId and promptSource in ' + id)
  }
  function checkChoices(id: string, menu: { choices: { index: number }[]; promptId?: string }) {
    check(
      menu.choices.every((choice, i) => choice.index === i),
      'non-contiguous choice.index in ' + id,
    )
    if (menu.promptId !== undefined) {
      check(menu.promptId === 'menu.' + id + '.prompt', 'invalid promptId in ' + id)
      prompts.add(menu.promptId)
    }
  }
  for (const [id, menu] of Object.entries(menus)) {
    check(id === menu.scene.slice(4, -3) + ':' + menu.menuLine, 'invalid physical menu ' + id)
    if (menu.sectionId) check(sections.has(menu.sectionId), 'unknown menu section ' + menu.sectionId)
    check(menu.visibility === 'hidden' || menu.promptId, 'missing promptId on visible menu ' + id)
    checkPromptSource(id, menu)
    checkChoices(id, menu)
    const variants = new Set<string>()
    const partners = new Set<string>()
    for (const variant of menu.variants ?? []) {
      check(!variants.has(variant.id), 'duplicate variant in ' + id)
      variants.add(variant.id)
      check(owners.has(variant.partnerNodeId) && !partners.has(variant.partnerNodeId), 'invalid partner in ' + id)
      partners.add(variant.partnerNodeId)
      checkPromptSource(variant.id, variant)
      checkChoices(id + '.variant.' + variant.id, variant)
    }
  }
  const occurrences = new Set<string>()
  const parents = new Map<string, string>()
  for (const binding of bindings) {
    const { scriptMenuId, parentId, choiceNodes, scope, additionalScope, dateWrites, round } = binding
    checkPromptSource(parentId, binding)
    if (binding.promptId) prompts.add(binding.promptId)
    check(owners.has(parentId), 'missing menu parent ' + parentId)
    check(!additionalScope || scope, 'additionalScope without scope at ' + parentId)
    const guards = [...(scope ? [scope] : []), ...(additionalScope ?? [])]
    check(new Set(guards.map((g) => g.scene + ':' + g.line)).size === guards.length, 'duplicate scope at ' + parentId)
    for (const id of [scriptMenuId, ...(binding.alternateScriptMenuIds ?? [])]) {
      check(Object.hasOwn(menus, id), 'unknown physical menu ' + id)
      check(menus[id].choices.length === choiceNodes.length, 'choice binding arity mismatch at ' + parentId)
      const key = JSON.stringify([id, guards, dateWrites, round, parentId])
      check(!occurrences.has(key), 'duplicate menu binding at ' + parentId)
      occurrences.add(key)
    }
    // Several physical sites can ask one question. Historical displays do
    // not own the live choice, even when they cite the same instruction.
    const choices = new Set<string>()
    for (const id of choiceNodes) {
      if (id === null) continue
      check(owners.has(id), 'unknown menu choice ' + id)
      check(!choices.has(id), 'duplicate menu choice ' + id)
      choices.add(id)
      if (binding.role !== 'live-choice') continue
      check(!parents.has(id) || parents.get(id) === parentId, 'ambiguous choice parent for ' + id)
      parents.set(id, parentId)
    }
  }
  for (const [id, node] of Object.entries(table.nodes)) {
    check(owners.has(id), 'unknown menu node ' + id)
    for (const ref of [node.returnMenuId, ...(node.menuRefs ?? [])])
      if (ref) check(Object.hasOwn(menus, ref), 'unknown menu reference ' + ref)
  }
  return prompts
}

const flag = z.int().positive()
const id = z.string().min(1)
export const markup = /\{(?:\d+|route)\}|<\/?(?:blue|red)>/
export function isLabel(value: unknown): value is string {
  return typeof value === 'string' && !!value.trim() && !markup.test(value)
}

const label = z.string().refine(isLabel)
const labels = z
  .array(label)
  .min(1)
  .refine((items) => new Set(items).size === items.length)
export const aliasSchema = z.strictObject({
  routes: z.record(id, labels),
  cards: z.array(z.strictObject({ sectionId: id, nodeId: id, aliases: labels, achievementAlias: label.optional() })),
})

function validateSearchAliases(value: unknown, routes: ReadonlySet<string>, targets: ReadonlyMap<string, string>) {
  const aliases = aliasSchema.parse(value)
  const routeAliases = new Map(Object.entries(aliases.routes))
  for (const route of routeAliases.keys()) check(routes.has(route), 'invalid alias route ' + route)
  const cards = new Map<string, string[]>()
  const achievementAliases = new Map<string, string>()
  for (const { sectionId, nodeId, aliases: terms, achievementAlias } of aliases.cards) {
    check(targets.get(nodeId) === sectionId && !cards.has(nodeId), 'missing or repeated alias target ' + nodeId)
    if (achievementAlias) {
      check(!achievementAliases.has(achievementAlias), 'duplicate achievement alias ' + achievementAlias)
      achievementAliases.set(achievementAlias, nodeId)
    }
    cards.set(nodeId, terms)
  }
  return { routeAliases, cards, achievementAliases }
}

const manualText = z.strictObject({ id, textId: id })
export const manualSchema = z.strictObject({
  schemaVersion: z.literal(2),
  header: z.strictObject({ route: id, routeC: id, routeE: id, dateId: id, dateE: id }),
  contents: z
    .array(
      z.strictObject({
        id,
        labelId: id,
        labelE: z.string().optional(),
        pageNumber: z.string().optional(),
        jumps: z.array(
          z.strictObject({
            kind: z.literal('gotopage'),
            line: z.int(),
            clickLine: z.int(),
            title: id,
            target: z.strictObject({ sectionId: id, nodeId: z.string() }),
          }),
        ),
      }),
    )
    .min(1),
  legendText: z.array(manualText).min(1),
  legendComments: z
    .array(
      manualText.extend({
        comment: schemas.comment.omit({ selectRefs: true }).extend({
          titleId: id,
          summaryId: id,
          optionGroups: z.array(
            schemas.comment.shape.optionGroups.element.extend({
              choices: z.array(z.strictObject({ style: z.enum(['+', '-']), textId: id })).min(1),
              eventNoteId: id,
            }),
          ),
        }),
      }),
    )
    .min(1),
  credits: manualText,
})

const preferencesSchema = z.strictObject({
  preferred: z.array(id),
  explore: z.array(id),
  schoolOrder: z.array(flag),
  afterOrbOrder: z.array(flag),
})

const slots = z.array(flag).min(1)
const clear = { flag, unlock: z.literal(true).optional() }
const saveSchema = z.strictObject({
  steamState: z.strictObject({
    comboCurrent: flag,
    extra: flag,
    ending: flag,
    finalFlag: flag,
    schoolF23: flag,
    schoolF610: flag,
    schoolF831: flag,
    achievementCount: flag,
    mode: flag,
    comboBest: flag,
  }),
  slotScenes: z.array(z.strictObject({ scene: z.int().min(0).max(9999), sections: z.array(id).min(1) })).min(1),
  clears: z.array(
    z.discriminatedUnion('kind', [
      z.strictObject({
        ...clear,
        kind: z.literal('clear'),
        replay: z.literal(true).optional(),
        endings: z.array(id).min(1),
      }),
      z.strictObject({ ...clear, kind: z.literal('orb') }),
      z.strictObject({
        flag,
        kind: z.literal('counter'),
        guard: id,
        maximum: flag,
        advanceChoice: id,
        complaint: z.strictObject({ scene: z.string().regex(/^seen\d{4}\.ss$/), line: flag }),
      }),
      z.strictObject({ flag, kind: z.literal('spend'), requires: flag, enables: slots }),
    ]),
  ),
  school: z.strictObject({
    requires: flag,
    overwriteAnswer: z.boolean(),
    records: z.array(
      z.strictObject({
        question: id,
        answers: z
          .array(z.strictObject({ flags: slots, require: slots.optional(), absent: slots.optional(), value: id }))
          .min(1),
        fallback: id.nullable(),
      }),
    ),
  }),
  targets: z.array(
    z.strictObject({
      id,
      both: slots.optional(),
      realLive: slots.optional(),
      steam: z.literal(true).optional(),
      addOnly: z.literal(true).optional(),
    }),
  ),
  events: z.array(
    z.strictObject({
      target: id,
      key: id,
      fact: z.enum(['master', 'hit64']),
      both: slots.optional(),
      realLive: slots.optional(),
      counter: z.strictObject({ flag, minimum: flag, bonus: z.int().positive(), recordChoice: id }).optional(),
    }),
  ),
})

export type SaveBindings = z.infer<typeof saveSchema>

export function loadGuide(source: URL | typeof readGuideJson = root) {
  const directory = source instanceof URL ? source : root
  const read = typeof source === 'function' ? source : (file: string) => readGuideJson(file, directory)
  const manifest = read('manifest.json') as Manifest
  check(manifest.schemaVersion === 2 && Array.isArray(manifest.routes), 'invalid manifest schema')
  const order = manifest.routes.map((route) => [route.id, route.sections.map((s) => s.sectionId)])
  check(JSON.stringify(order) === JSON.stringify(Object.entries(CANONICAL)), 'invalid manifest section order')
  const sections = new Map<string, StoredSection>()
  const owners = new Map<string, string>()
  const nodeIndex = new Map<string, { sectionId: string; node: StoredSection['nodes'][number] }>()
  for (const route of manifest.routes) {
    for (const { sectionId } of route.sections) {
      const section = schemas.section.parse(read('sections/' + sectionId + '.json'))
      check(section.sectionId === sectionId && section.route === route.id, 'section mismatch at ' + sectionId)
      sections.set(sectionId, section)
      for (const node of section.nodes) {
        check(!owners.has(node.id), 'duplicate node ID ' + node.id)
        owners.set(node.id, sectionId)
        nodeIndex.set(node.id, { sectionId, node })
      }
    }
  }
  for (const file of readdirSync(new URL('sections/', directory), { recursive: true, encoding: 'utf8' }))
    if (file.endsWith('.json'))
      check(sections.has(file.slice(0, -5).replaceAll('\\', '/')), 'unexpected section ' + file)

  const branches = new Map<string, boolean>()
  for (const section of sections.values()) resolveBranches(section, branches)
  const clauses = new Map<string, ConditionFormula>()
  function collect(formula: ConditionFormula) {
    if (formula.kind === 'not') collect(formula.expr)
    if (!('items' in formula)) return
    if ('clauseId' in formula && formula.clauseId) {
      check(!clauses.has(formula.clauseId), 'Duplicate clause ' + formula.clauseId)
      clauses.set(formula.clauseId, formula)
    }
    formula.items.forEach(collect)
  }
  const atLeastChoices = new Set<string>()
  for (const { node } of nodeIndex.values()) {
    if (node.conditionFormula) collect(node.conditionFormula)
    if (node.conditionFormula?.kind === 'atLeast') {
      for (const ref of formulaRefs(node.conditionFormula)) atLeastChoices.add(ref.nodeId)
    }
  }
  const routes = new Set(manifest.routes.map((route) => route.id))
  function resolve(ref: { sectionId: string; nodeId: string }, kind: string) {
    const target = nodeIndex.get(ref.nodeId)
    check(target?.sectionId === ref.sectionId, `dangling ${kind} at ${ref.sectionId}/${ref.nodeId}`)
    return target.node
  }
  // Attribution names the routes supported by positive entry badges.
  // A bypass can satisfy a disjunction without itself entering a route.
  function attributed(f: ConditionFormula): Set<string> {
    if (f.kind === 'picked')
      return new Set(
        resolve(f.ref, 'condition pick')
          .routeBadges.filter((b) => b.effect === 'enter')
          .map((b) => routeIdForBadge(b.key)),
      )
    if (f.kind === 'not') {
      attributed(f.expr)
      return new Set()
    }
    if (!('items' in f)) return new Set()
    const positive = f.items.map(attributed).filter((_, i) => f.items[i].kind !== 'not')
    const keys = new Set(positive.flatMap((set) => [...set]))
    if (f.kind === 'all') for (const key of keys) if (!positive.every((set) => set.has(key))) keys.delete(key)
    const labels = 'routes' in f && f.routes
    if (labels)
      check(
        labels.length === keys.size && [...keys].every((key) => labels.includes(key)),
        'Route label disagrees with entry badges',
      )
    return keys
  }
  const menuTable = tableSchema.parse(read('menus.json'))
  const prompts = checkMenus(menuTable, owners, sections)
  const optionParents = choiceParents(menuTable)
  for (const section of sections.values()) {
    for (const id of menuHints(section).keys())
      check(!nodeIndex.get(id)?.node.comment?.selectId, 'Loop hint must be derived at ' + id)
  }
  const optionLink = z.strictObject({ sectionId: id, nodeId: id })
  const optionLinks = z
    .record(z.enum(['64HIT', 'Spell', 'Storage', 'FakeGF', 'Master', 'Graduation']), optionLink)
    .parse(manifest.assets?.optionLinks)
  for (const link of Object.values(optionLinks)) resolve(link, 'option event')
  for (const { sectionId, node } of nodeIndex.values()) {
    check(node.textId === 'node.' + node.id + '.text', 'invalid textId at ' + node.id)
    for (const { target } of node.jumps) if (target.sectionId !== 'manual') resolve(target, 'jump')
    if (node.requiresClause) {
      check(clauses.has(node.requiresClause), 'Unknown clause at ' + node.id)
      check(optionParents.has(node.id), 'Expected a menu option at ' + node.id)
    }
    if (node.returnsToReducedMenu) {
      const reduced = menuTable.menus[node.returnsToReducedMenu]
      check(reduced?.visibility === 'hidden' && reduced.sectionId === sectionId, 'Invalid reduced menu at ' + node.id)
    }
    for (const id of [
      node.repeatObservation,
      node.requiresVisit,
      ...(node.searchRooms ?? []),
      ...(node.retryAfter ?? []),
    ])
      if (id) check(owners.has(id), 'Unknown rule operand ' + id)
    for (const deadline of node.routeDeadlines ?? []) {
      if (deadline.kind !== 'hasLaterChance' || !deadline.lockoutBranch) continue
      const choice = resolve(deadline.lockoutBranch, 'deadline lockout').choiceRef
      check(
        choice?.sectionId === sectionId && sections.get(sectionId)!.edges.some((e) => e.to === choice.nodeId),
        'Deadline lockout must use a choice from the source section at ' + node.id,
      )
    }
    if (node.conditionRef) resolve(node.conditionRef, 'conditionRef')
    if (node.conditionFormula) for (const ref of formulaRefs(node.conditionFormula)) resolve(ref, 'conditionFormula')
    if (node.formulaRef) checkFormulaRef(sectionId, sections.get(sectionId)!, node, nodeIndex, check)
    if (node.choiceRef) {
      const target = resolve(node.choiceRef, 'choiceRef')
      check(
        (target.kind === 'option' || target.kind === 'selection') && !target.choiceRef,
        'invalid choiceRef at ' + node.id,
      )
    }
    if (node.comment?.optionGroups.length) {
      check(
        node.comment.eventNoteId === undefined && node.comment.events === undefined,
        'redundant comment event metadata on optionGroups node ' + node.id,
      )
    }
    for (const group of node.comment?.optionGroups ?? []) {
      const active = (key: string) => Boolean(group.events[manifest.assets?.eventMarks?.indexOf(key) ?? -1])
      const roles = new Set<string>()
      for (const role of group.eventRoles ?? []) {
        const { event } = role
        check(active(event) && !roles.has(event), 'invalid or duplicate event role at ' + node.id)
        roles.add(event)
        if (role.role === 'alternative') {
          const target = resolve(role.bypass, 'event bypass')
          check(
            !group.choices.some(({ choiceRef }) => choiceRef.nodeId === target.id),
            'circular event bypass at ' + node.id,
          )
          const condition = event === 'Graduation' && group.graduationGuest === 'koukoStory'
          check(
            condition
              ? target.conditionFormula?.kind === 'any'
              : target.kind === 'option' && owners.get(optionParents.get(target.id) ?? '') === role.bypass.sectionId,
            'invalid bypass at ' + node.id,
          )
        }
      }
      check(active('Graduation') === Boolean(group.graduationGuest), 'missing or extra Graduation effect at ' + node.id)
      check(active('Spell') === Boolean(group.spellScene), 'missing or extra spell scene at ' + node.id)
      const appearances = group.appearances ?? []
      check(
        new Set(appearances).size === appearances.length &&
          appearances.every((key) => active(key) && (key === 'Graduation' || !roles.has(key))),
        'invalid event appearance at ' + node.id,
      )
      if (appearances.includes('Graduation'))
        check(
          ['meiAndMisae', 'koukoSchool', 'koukoStory'].includes(group.graduationGuest ?? ''),
          'unsupported attendance at ' + node.id,
        )
      if (appearances.some((mark) => mark !== 'Graduation'))
        check(group.participants?.length === 1, 'missing appearance subject at ' + node.id)
      if (group.sistersScene) {
        check(
          group.spellScene === 'storage' && active('FakeGF') && !group.participants && !appearances.length,
          'invalid sisters scene at ' + node.id,
        )
      }
      if (group.participants) {
        check(new Set(group.participants).size === group.participants.length, 'duplicate participant at ' + node.id)
      }
      for (const { choiceRef } of group.choices) {
        const target = resolve(choiceRef, 'option chip')
        check(target.kind === 'option' && target.id !== node.id, 'invalid option chip at ' + node.id)
      }
    }
    for (const ref of node.comment?.selectRefs ?? []) {
      if (ref.kind === 'node') resolve(ref, 'comment reference')
      else check(routes.has(ref.routeId), 'unknown route in ' + sectionId + '/' + node.id)
    }
    for (const ref of node.asideRefs ?? []) {
      if (ref.kind === 'node') resolve(ref, 'aside reference')
      else check(routes.has(ref.routeId), 'unknown route in ' + sectionId + '/' + node.id)
    }
  }
  for (const { sectionId, edges } of sections.values()) {
    for (const { from, to } of edges)
      check(owners.get(from) === sectionId && owners.get(to) === sectionId, 'dangling edge ' + from + '--' + to)
  }

  const achievements = steamCatalogSchema.parse(read('steam-achievements.json'))
  const catalogs = {} as Record<(typeof languages)[number], Catalog>
  const sources = new Set(
    menuTable.bindings.map((b) => (b.promptSource ?? menuTable.menus[b.scriptMenuId].promptSource)?.serial),
  )
  for (const [serial, alts] of Object.entries(menuTable.alternatePrompts)) {
    check(sources.has(serial), `unbound alternate prompts for ${serial}`)
    for (const alt of alts) {
      for (const ref of formulaRefs(alt.availability)) resolve(ref, 'alternate prompt availability')
      if ('promptId' in alt) prompts.add(alt.promptId)
      else check(menuTable.menus[alt.returnNextMenuId], `unknown return destination at ${serial}`)
    }
  }
  for (const binding of menuTable.bindings) {
    check(
      Boolean(binding.availability) === Boolean(binding.availabilityGuards),
      `missing availability or guards at ${binding.scriptMenuId}`,
    )
    if (binding.availability) {
      for (const ref of formulaRefs(binding.availability)) resolve(ref, 'menu availability')
      attributed(binding.availability)
    }
    for (const [kind, label, noteId, refs] of [
      ['menu note', 'menu note', binding.noteId, binding.noteRefs],
      ['variant', 'variant note', binding.variantNoteId, binding.variantNoteRefs],
    ] as const) {
      for (const ref of refs ?? []) {
        check(noteId, `missing ${label} at ${binding.parentId}`)
        if (ref.kind === 'route') check(routes.has(ref.routeId), `unknown ${kind} route ${ref.routeId}`)
        else {
          const target = resolve(ref, label)
          check(validCommentTarget(target.kind), `invalid ${kind} reference ${target.id}`)
          if (ref.textId)
            check(
              menuTable.bindings.some(({ scriptMenuId, choiceNodes }) =>
                menuTable.menus[scriptMenuId].choices.some(
                  (c) => c.textId === ref.textId && choiceNodes[c.index] === ref.nodeId,
                ),
              ),
              `unbound ${kind} wording ${ref.textId}`,
            )
        }
      }
    }
  }
  for (const [nodeId, metadata] of Object.entries(menuTable.nodes)) {
    check(
      Boolean(metadata.availability) === Boolean(metadata.availabilityGuards),
      `missing availability or guards at ${nodeId}`,
    )
    if (metadata.availability) {
      for (const ref of formulaRefs(metadata.availability)) resolve(ref, 'node availability')
    }
    if (metadata.availabilityTarget) {
      check(Boolean(metadata.availability), `availabilityTarget without availability at ${nodeId}`)
      check(
        owners.has(metadata.availabilityTarget),
        `unknown availabilityTarget ${metadata.availabilityTarget} at ${nodeId}`,
      )
    }
    if (metadata.availabilityRole) {
      check(Boolean(metadata.availability), `availabilityRole without availability at ${nodeId}`)
    }
    check(
      (metadata.availabilityRole === 'side-effect') === Boolean(metadata.restoreCandidate),
      `invalid restoration at ${nodeId}`,
    )
    if (metadata.restoreCandidate)
      check(
        owners.has(metadata.restoreCandidate) && !metadata.availabilityTarget,
        `invalid recovery target at ${nodeId}`,
      )
  }
  // Match the named positive conjuncts and the explicit exclusion on
  // every variant. MenuAvailability certifies the predicates in the VM.
  function terms(f: ConditionFormula): ConditionFormula[] {
    return f.kind === 'all' ? f.items.flatMap(terms) : [f]
  }
  for (const [id, parent] of optionParents) {
    const menus = menuTable.bindings.filter((m) => m.role === 'live-choice' && m.parentId === parent)
    const matches = [...clauses].filter(([, clause]) => {
      if (menus.every((m) => m.choiceNodes.includes(id))) return false
      if (clause.kind !== 'all' && clause.kind !== 'any') return false
      const condition = { kind: clause.kind, items: clause.items }
      return menus.every((m) => {
        if (!m.availability) return false
        const facts = terms(m.availability)
        const required = m.choiceNodes.includes(id) ? terms(condition) : [{ kind: 'not', expr: condition }]
        return required.every((t) => facts.some((f) => isDeepStrictEqual(t, f)))
      })
    })
    check(
      matches.length <= 1 && matches[0]?.[0] === nodeIndex.get(id)!.node.requiresClause,
      'Wrong availability clause at ' + id,
    )
  }
  const liveMenus = new Set(menuTable.bindings.filter((m) => m.role === 'live-choice').map((m) => m.parentId))
  for (const section of sections.values()) checkNodeSchema(section, liveMenus, check)
  for (const { node } of nodeIndex.values()) {
    for (const group of node.comment?.optionGroups ?? []) {
      const point = group.choices.length === 1 && atLeastChoices.has(group.choices[0].choiceRef.nodeId)
      check(
        point === Boolean(group.events[manifest.assets?.eventMarks?.indexOf('Impression') ?? -1]) &&
          (!point || group.events.filter(Boolean).length === 1),
        'invalid affection point at ' + node.id,
      )
    }
  }
  const saves = saveSchema.parse(read('save-bindings.json'))
  const flags = new Map(saves.clears.map((c) => [c.flag, c]))
  check(flags.size === saves.clears.length, 'Duplicate clear flag')
  const awards = [...sections.values()].flatMap((section) => section.clearAwards ?? [])
  const costs = new Set([...sections.values()].flatMap((s) => s.lightOutcomes?.map((o) => o.cardId) ?? []))
  for (const award of awards)
    check(flags.get(award.flag)?.kind === (costs.has(award.cardId) ? 'spend' : 'orb'), 'Invalid award ' + award.cardId)
  for (const role of ['spend', 'replay', 'shared']) {
    const matches = saves.clears.filter((c) =>
      role === 'spend'
        ? c.kind === 'spend'
        : role === 'replay'
          ? c.kind === 'clear' && c.replay
          : c.kind === 'clear' && c.endings.length > 1,
    )
    check(matches.length === 1, 'Expected one ' + role + ' binding')
  }
  const endingIds = saves.clears.flatMap((c) => (c.kind === 'clear' ? c.endings : []))
  check(new Set(endingIds).size === endingIds.length, 'Duplicate ending flag')
  for (const c of saves.clears) {
    if (c.kind === 'spend') {
      check(flags.get(c.requires)?.kind === 'clear', 'Invalid spend prerequisite')
      check(
        c.enables.every((f) => flags.get(f)?.kind === 'orb'),
        'Invalid spend awards',
      )
    }
    if (c.kind === 'orb' || c.kind === 'spend')
      check(
        awards.some((a) => a.flag === c.flag),
        'Missing award ' + c.flag,
      )
    if (c.kind === 'counter') check(owners.has(c.guard), 'Missing counter guard')
    if (c.kind === 'clear')
      for (const end of c.endings) check(nodeIndex.get(end)?.node.kind === 'quit', 'Invalid ending flag ' + end)
  }
  const options = new Set(menuTable.bindings.flatMap((m) => (m.role === 'live-choice' ? m.choiceNodes : [])))
  const eventKeys = new Map(saves.events.map((e) => [e.target, e.key]))
  const steam = new Set<string>()
  const standalone = new Map<string, { id: string; flag: number }>()
  for (const a of achievements) {
    if (a.kind !== 'target') continue
    check(!steam.has(a.targetId), 'Duplicate achievement target ' + a.targetId)
    steam.add(a.targetId)
    const card = nodeIndex.get(a.targetId)?.node
    check(card, 'Unknown achievement target ' + a.targetId)
    if (!card.endingMeta && !eventKeys.has(a.targetId)) standalone.set(a.targetId, a)
  }
  for (const { node } of nodeIndex.values()) {
    const rule = node.targetRule
    if (rule) {
      check(node.progressRequirement?.kind === 'event' || standalone.has(node.id), 'Unbound target rule ' + node.id)
      if (rule.kind === 'skills') {
        resolve(rule.referenceRoomAfter, 'prank location')
        const source = nodeIndex.get(rule.condition)?.node.conditionFormula
        check(
          source?.kind === 'all' &&
            source.items.some((item) => item.kind === 'atLeast') &&
            (rule.exclude ?? []).every((id) => options.has(id)),
          'Invalid target choice at ' + node.id,
        )
      } else {
        const operands = [...rule.groups.flat(), ...(rule.exactlyOne ?? []), ...(rule.exclude ?? [])]
        check(
          operands.every((id) => id && options.has(id)),
          'Invalid target choice at ' + node.id,
        )
        if (rule.clear) check(flags.has(rule.clear), 'Invalid target flag')
      }
    }
    if (node.eventMark)
      check(
        manifest.assets?.eventMarks?.includes(node.eventMark) && !node.eventTarget && !node.progressRequirement,
        'Invalid event mark at ' + node.id,
      )
    if (node.requiresVisit) check(options.has(node.requiresVisit), 'Invalid visit option')
    if (node.repeatObservation)
      check(node.conditionFormula && branches.get(node.repeatObservation), 'Invalid repeated test')
    const guard = node.persistentGuard
    if (guard?.kind === 'flag') check(flags.has(guard.flag), 'Unknown persistent flag')
    if (node.conditionFormula) {
      const checkFormulaFlags = (expr: ConditionFormula) => {
        if (expr.kind === 'flag') check(flags.has(expr.flag), 'Unknown persistent flag')
        else if (expr.kind === 'not') checkFormulaFlags(expr.expr)
        else if ('items' in expr) expr.items.forEach(checkFormulaFlags)
      }
      checkFormulaFlags(node.conditionFormula)
      attributed(node.conditionFormula)
    }
  }
  for (const t of saves.targets) check(owners.has(t.id) && (!t.steam || steam.has(t.id)), 'Invalid save target')
  const steamFlags = new Set(achievements.map((a) => a.flag))
  for (const event of saves.events) {
    const eventFlags = [...(event.both ?? []), ...(event.realLive ?? [])]
    check(eventFlags.length > 0, 'Missing save event flags')
    check(
      eventFlags.every((slot) => !steamFlags.has(slot)),
      'Steam achievement used as a save event flag',
    )
    const req = nodeIndex.get(event.target)?.node.progressRequirement
    check(steam.has(event.target) && req?.kind === 'event' && req.key === event.key, 'Invalid event flag')
  }
  const awardFlags = new Map(awards.map((a) => [a.cardId, a.flag]))
  const targets: PlannerTarget[] = []
  for (const { node } of nodeIndex.values()) {
    const { id, endingKind, progressRequirement: req } = node
    const event = eventKeys.get(id)
    if (req?.kind === 'event') check(event === req.key, 'Unbound event requirement at ' + id)
    if (endingKind) targets.push({ id, kind: endingKind })
    const flag = awardFlags.get(id)
    if (flag && !costs.has(id)) targets.push({ id, kind: 'orb', flag })
    if (event) targets.push({ id, kind: 'event', eventKey: event, eventMark: event })
    else if (costs.has(id) || node.eventMark || node.eventTarget)
      targets.push({ id, kind: 'event', eventMark: node.eventMark })
  }
  const writable = saves.targets.filter(
    (t) => !t.addOnly && (t.both || t.realLive) && nodeIndex.get(t.id)?.node.endingKind === 'ending',
  )
  check(
    writable.length === 1 && nodeIndex.get(writable[0].id)?.node.endingMeta,
    'Expected one writable RealLive ending with metadata',
  )
  const saveEnding = writable[0].id
  check(flags.has(saves.school.requires), 'Unknown transfer guard')
  for (const { question, answers, fallback } of saves.school.records) {
    const menus = menuTable.bindings.filter((m) => m.role === 'live-choice' && m.parentId === question)
    for (const value of [...answers.map((a) => a.value), fallback])
      if (value)
        check(
          menus.length ? menus.some((m) => m.choiceNodes.includes(value)) : value === question && owners.has(value),
          'Invalid school answer ' + value,
        )
  }
  // A graph choice can override the canonical wording in just one locale.
  const overrides = new Set(
    menuTable.bindings.flatMap(({ scriptMenuId, choiceNodes }) =>
      menuTable.menus[scriptMenuId].choices.flatMap((c) => (c.textId && choiceNodes[c.index] ? [c.textId] : [])),
    ),
  )
  const chunks = new Map<string, Record<string, string>>()
  const signatures = new Map<string, string>()
  const live = liveQuestions(menuTable)
  const preferences = preferencesSchema.parse(read('planner-preferences.json'))
  for (const [name, values] of Object.entries(preferences))
    check(new Set<string | number>(values).size === values.length, 'Duplicate ' + name)
  const parents = new Map(
    live.flatMap(({ menu, first }) =>
      menu.choices.flatMap((choice) =>
        choice.nodeId && !choice.extra ? [[choice.nodeId, first.parentId] as const] : [],
      ),
    ),
  )
  const preferredMenus = new Set<string>()
  for (const id of preferences.preferred) {
    const parent = parents.get(id)
    check(parent && nodeIndex.get(id)?.node.kind === 'option', 'Invalid preferred choice ' + id)
    check(!preferredMenus.has(parent), 'Conflicting preferences at ' + parent)
    preferredMenus.add(parent)
  }
  const targetIds = new Set(targets.map((t) => t.id))
  for (const id of preferences.explore) check(targetIds.has(id), 'Invalid explore target ' + id)
  const school = new Set(saves.clears.flatMap((c) => ('unlock' in c && c.unlock ? [c.flag] : [])))
  for (const flag of preferences.schoolOrder) check(school.delete(flag), 'Invalid school flag ' + flag)
  check(!school.size, 'Missing school flags')
  const afterOrbs = new Set(saves.clears.flatMap((c) => (c.kind === 'orb' && !c.unlock ? [c.flag] : [])))
  for (const flag of preferences.afterOrbOrder) check(afterOrbs.delete(flag), 'Invalid After Story orb ' + flag)
  check(!afterOrbs.size, 'Missing After Story orbs')
  const exits = new Map<string, string>()
  for (const { menu } of live) {
    const exit = uncardedExit(menu, sections.get(owners.get(menu.parentId)!)!.edges)
    if (exit) exits.set(menu.parentId, exit)
  }
  const indexes = new Map<string, Record<string, NodeIndexEntry>>()
  const skipCauses = schemas.skipCauses.parse(read('skip-causes.json'))
  const book = achievements.find((a) => a.id === 'ACH_GAMEBOOK')
  check(book?.kind === 'target', 'Missing ACH_GAMEBOOK target')
  const { rules: guidance, counts } = compileRouteGuidance(
    sections,
    nodeIndex,
    optionParents,
    saves,
    menuTable,
    optionLinks,
    skipCauses,
    book.targetId,
    check,
  )
  for (const { node } of nodeIndex.values()) {
    if (node.comment && !node.comment.summaryId)
      check(
        guidance.get(node.id)?.some((row) => row.kind === 'summary'),
        'Missing comment summary at ' + node.id,
      )
  }
  const safeTags: Record<string, { slot: string; count?: number }> = {}
  const routeRules = new Map<string, Record<string, RouteGuidance>>()
  for (const lang of languages) {
    function loadChunk(name: string, sectionId?: string) {
      const key = lang + '/' + name
      const chunk = chunkSchema.parse(read('locales/' + key + '.json'))
      check(chunk.lang === lang && chunk.sectionId === sectionId, 'invalid locale chunk ' + key)
      const { values } = chunk
      chunks.set(key, values)
      return values
    }
    function parity(name: string, values: Record<string, string>) {
      const keys = new Set<string>()
      for (const key of Object.keys(values)) {
        if (name === 'menus' && overrides.has(key)) continue
        const plural = name === 'core' && /^(ui\..+)_(one|other)$/.exec(key)
        if (plural) {
          for (const form of new Intl.PluralRules(lang).resolvedOptions().pluralCategories)
            check(Object.hasOwn(values, plural[1] + '_' + form), 'missing plural form for ' + key)
          keys.add(plural[1] + ':plural')
        } else keys.add(key)
      }
      const signature = JSON.stringify([...keys].sort())
      check(!signatures.has(name) || signatures.get(name) === signature, 'locale key mismatch in ' + lang + '/' + name)
      signatures.set(name, signature)
    }
    const catalog = (catalogs[lang] = catalogSchema.parse(read('locales/' + lang + '/catalog.json')))
    function exactKeys(name: string, entries: object, ids: string[]) {
      check(
        Object.keys(entries).length === ids.length && ids.every((id) => Object.hasOwn(entries, id)),
        'invalid ' + lang + ' catalog owners for ' + name,
      )
    }
    exactKeys(
      'achievements',
      catalog.achievements,
      achievements.map((a) => a.id),
    )
    for (const id of Object.keys(catalog.eventAliases)) check(owners.has(id), 'unknown alias owner ' + id)
    parity('eventAliases', catalog.eventAliases)
    const core = loadChunk('core')
    parity('core', core)
    parity('manual', loadChunk('manual'))
    const menus = loadChunk('menus')
    parity('menus', menus)
    for (const prompt of prompts) check(menus[prompt]?.trim(), 'missing ' + lang + ' prompt ' + prompt)
    const direct = new Map<string, string>()
    for (const [sectionId, section] of sections) {
      const name = 'sections/' + sectionId
      const values = loadChunk(name, sectionId)
      const tags = new Set<string>()
      const owned = new Set<string>()
      for (const node of section.nodes) {
        const prefix = 'node.' + node.id + '.'
        const meta = node.endingMeta
        if (meta) {
          check(
            meta.safeTagId === prefix + 'safeTag' && isLabel(values[meta.safeTagId]),
            'invalid ' + lang + ' safeTagId at ' + node.id,
          )
          const key = meta.safeTagId
          const template = values[key]
          const token = /^\{([a-zA-Z]+)\}$/.exec(template)?.[1]
          const slot = token ?? (node.kind === 'quit' && node.presentation ? 'presentation' : 'site')
          const bound = counts.get(key)
          const count = bound?.[slot]
          if (bound) check(count !== undefined, 'Missing {' + Object.keys(bound)[0] + '} in ' + lang + ' ' + key)
          check(!safeTags[key] || safeTags[key].slot === slot, 'Inconsistent safeTag slot at ' + key)
          safeTags[key] = count === undefined ? { slot } : { slot, count }
          if (token) {
            const phrase = core['safeTag.' + slot]
            check(isLabel(phrase), 'Missing safeTag slot at ' + key)
            if (count !== undefined) check(phrase.includes('{count}'), 'Missing safeTag count at ' + key)
            values[key] = count === undefined ? phrase : phrase.replace('{count}', String(count))
          }
          const label = values[key]
          check(isLabel(label) && !/[{}]/.test(label), 'Invalid safeTag template at ' + key)
          check(!tags.has(label), 'Duplicate safeTag in ' + lang + ' at ' + key)
          tags.add(label)
          owned.add(key)
        }
        if (node.choiceRef) {
          check(!Object.hasOwn(values, node.textId), 'duplicate choiceRef text at ' + node.id)
          continue
        }
        for (const id of [node.textId, node.comment?.summaryId]) {
          if (!id) continue
          for (const [key, value] of Object.entries(counts.get(id) ?? {})) {
            const slot = '{' + key + '}'
            check(values[id]?.includes(slot), 'Missing ' + slot + ' in ' + lang + ' ' + id)
            values[id] = values[id].replaceAll(slot, String(value))
          }
        }
        const text = values[node.textId]
        check(text?.trim(), 'missing or blank ' + lang + ' textId ' + node.textId)
        direct.set(node.id, text)
      }
      for (const key of Object.keys(values)) {
        check(!key.includes('.comment.optionNote.'), 'obsolete option note ' + key)
        if (/\.(safeTag|guideNote)$/.test(key)) check(owned.has(key), 'unowned node label ' + key)
      }
      parity(name, values)
    }
    // Emit in manifest order, retaining the display owner for references.
    const index = Object.fromEntries(
      [...nodeIndex].map(([id, { sectionId, node }]) => {
        const text = direct.get(node.choiceRef?.nodeId ?? id)!
        const entry: NodeIndexEntry = {
          sectionId,
          text,
          ...nodeLabels(node, chunkValues(lang, 'sections/' + sectionId)),
        }
        return [id, entry]
      }),
    )
    routeRules.set(
      lang,
      Object.fromEntries(
        [...guidance].map(([id, rows]) => [id, localizeRouteGuidance(rows, index, chunkValues(lang, 'core'), check)]),
      ),
    )
    indexes.set(lang, index)
  }
  function buildNodeIndex(lang: string) {
    const index = indexes.get(lang)
    check(index, 'unknown language ' + lang)
    return index
  }
  function chunkValues(lang: string, name: string) {
    const values = chunks.get(lang + '/' + name)
    check(values, 'unknown locale chunk ' + lang + '/' + name)
    return values
  }
  const manual = manualSchema.parse(read('manual.json'))
  const searchAliases = validateSearchAliases(
    read('search-aliases.json'),
    new Set(manifest.routes.map((r) => r.id)),
    owners,
  )
  for (const id of searchAliases.achievementAliases.keys())
    check(
      achievements.some((item) => item.id === id && item.kind === 'target'),
      'unknown achievement alias ' + id,
    )
  return {
    preferences,
    targets,
    saveEnding,
    exits: Object.fromEntries(exits),
    saves,
    branches,
    clauses,
    manual,
    skipCauses,
    searchAliases,
    catalogs,
    achievements,
    standalone,
    manifest,
    sections,
    owners,
    nodeIndex,
    menuTable,
    prompts,
    chunkValues,
    buildNodeIndex,
    safeTags,
    routeRules,
  }
}
