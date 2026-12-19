import { readFileSync, readdirSync } from 'node:fs'
import { z } from 'zod'
import { uncardedExit } from '../web/src/presentation.ts'
import { boundMenus, menuSchema, type MenuTable } from '../web/src/menu-table.ts'
import type { StoredSection } from '../web/src/node-schema.ts'
import type { Manifest } from '../web/src/types.ts'
import { formulaRefs } from '../web/src/condition-formula.ts'
import { catalogSchema, endingMetaSchema, type Catalog } from './catalog-schema.ts'
import { steamCatalogSchema, schemas } from './validate-fields.ts'

export const CANONICAL = {
  public: ['public/apr-14', 'public/apr-15', 'public/apr-16', 'public/apr-17', 'public/apr-18', 'public/apr-19', 'public/apr-20', 'public/apr-21', 'public/apr-22', 'public/apr-23', 'public/apr-24', 'public/apr-25', 'public/apr-26'],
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
const root = new URL('../data/', import.meta.url)
export function readGuideJson(file: string): unknown {
  return JSON.parse(readFileSync(new URL(file, root), 'utf8'))
}

function check(ok: unknown, message: string): asserts ok {
  if (!ok) throw new Error(message)
}

const tableSchema = menuSchema(z)
const chunkSchema = z.looseObject({
  schemaVersion: z.literal(2), lang: z.enum(languages), sectionId: z.string().optional(),
  values: z.record(z.string(), z.string()),
})
type Entry = { sectionId: string; text: string }

function checkMenus(table: MenuTable, owners: Map<string, string>, sections: Map<string, StoredSection>) {
  const { menus, bindings } = table
  const prompts = new Set<string>()
  function checkChoices(id: string, menu: { choices: { index: number }[]; promptId?: string }) {
    check(menu.choices.every((choice, i) => choice.index === i), 'non-contiguous choice.index in ' + id)
    if (menu.promptId !== undefined) {
      check(menu.promptId === 'menu.' + id + '.prompt', 'invalid promptId in ' + id)
      prompts.add(menu.promptId)
    }
  }
  for (const [id, menu] of Object.entries(menus)) {
    check(id === menu.scene.slice(4, -3) + ':' + menu.menuLine,
      'invalid physical menu ' + id)
    if (menu.sectionId) check(sections.has(menu.sectionId), 'unknown menu section ' + menu.sectionId)
    checkChoices(id, menu)
    const variants = new Set<string>()
    for (const variant of menu.variants ?? []) {
      check(!variants.has(variant.id), 'duplicate variant in ' + id)
      variants.add(variant.id)
      checkChoices(id + '.variant.' + variant.id, variant)
    }
  }
  const occurrences = new Set<string>()
  const parents = new Map<string, string>()
  for (const binding of bindings) {
    const { scriptMenuId, parentId, choiceNodes, scope, additionalScope, dateWrites, round } = binding
    check(owners.has(parentId), 'missing menu parent ' + parentId)
    check(!additionalScope || scope, 'additionalScope without scope at ' + parentId)
    const guards = [...(scope ? [scope] : []), ...additionalScope ?? []]
    check(new Set(guards.map(g => g.scene + ':' + g.line)).size === guards.length, 'duplicate scope at ' + parentId)
    for (const id of [scriptMenuId, ...binding.alternateScriptMenuIds ?? []]) {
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
    for (const ref of [node.returnMenuId, ...node.menuRefs ?? []])
      if (ref) check(Object.hasOwn(menus, ref), 'unknown menu reference ' + ref)
  }
  return prompts
}

export function loadGuide(read = readGuideJson) {
  const manifest = read('manifest.json') as Manifest
  check(manifest.schemaVersion === 2 && Array.isArray(manifest.routes), 'invalid manifest schema')
  const order = manifest.routes.map(route => [route.id, route.sections.map(s => s.sectionId)])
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
  for (const file of readdirSync(new URL('sections/', root), { recursive: true, encoding: 'utf8' }))
    if (file.endsWith('.json')) check(sections.has(file.slice(0, -5).replaceAll('\\', '/')), 'unexpected section ' + file)

  const routes = new Set(manifest.routes.map(route => route.id))
  function resolve(ref: { sectionId: string; nodeId: string }, kind: string) {
    const target = nodeIndex.get(ref.nodeId)
    check(target?.sectionId === ref.sectionId, `dangling ${kind} at ${ref.sectionId}/${ref.nodeId}`)
    return target.node
  }
  for (const { sectionId, node } of nodeIndex.values()) {
    check(node.textId === 'node.' + node.id + '.text', 'invalid textId at ' + node.id)
    for (const { target } of node.jumps) if (target.sectionId !== 'manual') resolve(target, 'jump')
    if (node.conditionRef) resolve(node.conditionRef, 'conditionRef')
    if (node.conditionFormula) for (const ref of formulaRefs(node.conditionFormula)) resolve(ref, 'conditionFormula')
    if (node.choiceRef) {
      const target = resolve(node.choiceRef, 'choiceRef')
      check((target.kind === 'option' || target.kind === 'selection') && !target.choiceRef, 'invalid choiceRef at ' + node.id)
    }
    for (const group of node.comment?.optionGroups ?? []) {
      for (const { choiceRef } of group.choices) {
        const target = resolve(choiceRef, 'option chip')
        check(target.kind === 'option' && target.id !== node.id, 'invalid option chip at ' + node.id)
      }
    }
    for (const ref of node.comment?.selectRefs ?? []) {
      if (ref.kind === 'node') resolve(ref, 'comment reference')
      else check(routes.has(ref.routeId), 'unknown route in ' + sectionId + '/' + node.id)
    }
  }
  for (const { sectionId, edges } of sections.values()) {
    for (const { from, to } of edges)
      check(owners.get(from) === sectionId && owners.get(to) === sectionId, 'dangling edge ' + from + '--' + to)
  }

  const achievements = steamCatalogSchema.parse(read('steam-achievements.json'))
  const metadata = endingMetaSchema.parse(read('ending-meta.json'))
  const endings = Object.keys(metadata.endings)
  for (const id of [...endings, ...metadata.maskedNodes]) check(owners.has(id), 'unknown ending or mask ' + id)
  const catalogs = {} as Record<typeof languages[number], Catalog>
  const menuTable = tableSchema.parse(read('menus.json'))
  const prompts = checkMenus(menuTable, owners, sections)
  // A graph choice can override the canonical wording in just one locale.
  const overrides = new Set(menuTable.bindings.flatMap(({ scriptMenuId, choiceNodes }) =>
    menuTable.menus[scriptMenuId].choices.flatMap(c => c.textId && choiceNodes[c.index] ? [c.textId] : [])))
  const chunks = new Map<string, Record<string, string>>()
  const signatures = new Map<string, string>()
  const live = boundMenus(menuTable).filter(menu => menu.role === 'live-choice')
  const exits = new Map<string, string>()
  for (const menu of live) {
    const exit = uncardedExit(menu, sections.get(owners.get(menu.parentId)!)!.edges)
    if (exit) exits.set(menu.parentId, exit)
  }
  const indexes = new Map<string, Record<string, Entry>>()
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
    const catalog = catalogs[lang] = catalogSchema.parse(read('locales/' + lang + '/catalog.json'))
    function exactKeys(name: string, entries: object, ids: string[]) {
      check(Object.keys(entries).length === ids.length && ids.every(id => Object.hasOwn(entries, id)),
        'invalid ' + lang + ' catalog owners for ' + name)
    }
    exactKeys('achievements', catalog.achievements, achievements.map(a => a.id))
    exactKeys('masks', catalog.masks, metadata.maskedNodes)
    exactKeys('endings', catalog.endings, endings)
    for (const [id, entry] of Object.entries(catalog.endings)) {
      check(entry[metadata.endings[id]] && Object.keys(entry).length === 2, 'invalid ending note at ' + lang + '/' + id)
    }
    for (const id of Object.keys(catalog.eventAliases)) check(owners.has(id), 'unknown alias owner ' + id)
    parity('eventAliases', catalog.eventAliases)
    parity('core', loadChunk('core'))
    parity('manual', loadChunk('manual'))
    const menus = loadChunk('menus')
    parity('menus', menus)
    for (const prompt of prompts) check(menus[prompt]?.trim(), 'missing ' + lang + ' prompt ' + prompt)
    const direct = new Map<string, string>()
    for (const [sectionId, section] of sections) {
      const name = 'sections/' + sectionId
      const values = loadChunk(name, sectionId)
      for (const node of section.nodes) {
        if (node.choiceRef) {
          check(!Object.hasOwn(values, node.textId), 'duplicate choiceRef text at ' + node.id)
          continue
        }
        const text = values[node.textId]
        check(text?.trim(), 'missing or blank ' + lang + ' textId ' + node.textId)
        direct.set(node.id, text)
      }
      parity(name, values)
    }
    // Emit in manifest order, retaining the display owner for references.
    const index = Object.fromEntries([...nodeIndex].map(([id, { sectionId, node }]) => {
      const text = direct.get(node.choiceRef?.nodeId ?? id)!
      return [id, { sectionId, text }]
    }))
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
  const searchAliases = read('search-aliases.json')
  return { exits: Object.fromEntries(exits), searchAliases, catalogs, metadata, achievements, manifest, sections, owners, nodeIndex, menuTable, chunkValues, buildNodeIndex }
}
