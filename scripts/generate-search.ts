import type { Catalog } from './catalog-schema.ts'
import { achievementVisibility, permitted } from '../web/src/visibility.ts'
import { endingNote, maskedBadgeLabel } from '../web/src/ending-meta.ts'
import { displayKinds, presentChapter } from '../web/src/presentation.ts'
import type { SourcedDoc } from '../web/src/search-match.ts'
import { loadGuide } from './guide-loader.ts'
import { readFileSync } from 'node:fs'
import { languageFromPrefix } from '../web/src/language.ts'
import { selectSegmentText } from '../web/src/comment-template.ts'
import { liveChoiceNodes, localizeMenus, localizeSection, routeTextResolver, type SteamMenu } from '../web/src/localize-guide.ts'
import { boundMenus, choiceParents } from '../web/src/menu-table.ts'
import { searchLocales, type SearchDoc, type SearchField, type SearchIndex, type SearchLocale, type SearchSection } from '../web/src/search-types.ts'
import type { NeutralSection, NodeRef } from '../web/src/types.ts'

const markup = /\{(?:\d+|route)\}|<\/?(?:blue|red)>/
const kana = /^[\p{Script=Hiragana}ー]+$/u

function check(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error('Search index: ' + message)
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return !!value && typeof value === 'object' && !Array.isArray(value)
}

function isLabel(value: unknown): value is string {
  return typeof value === 'string' && !!value.trim() && !markup.test(value)
}

function labels(value: unknown): value is string[] {
  return Array.isArray(value) && value.length > 0 && value.every(isLabel) && new Set(value).size === value.length
}

export function validateSearchAliases(value: unknown, routes: ReadonlySet<string>, targets: ReadonlyMap<string, string>) {
  const context = 'data/search-aliases.json'
  check(isRecord(value) && Object.keys(value).length === 3 && isRecord(value.routes) &&
    isRecord(value.readings) && Array.isArray(value.cards), `invalid editorial schema in ${context}`)
  const routeAliases = new Map<string, string[]>()
  for (const [route, terms] of Object.entries(value.routes)) {
    check(routes.has(route) && labels(terms), `invalid alias route "${route}" in ${context}`)
    routeAliases.set(route, terms)
  }
  const readings = new Map<string, string>()
  for (const [term, reading] of Object.entries(value.readings)) {
    check(isLabel(term) && /\p{Script=Han}/u.test(term) && typeof reading === 'string' && kana.test(reading),
      `invalid reading for "${term}" in ${context}`)
    readings.set(term, reading)
  }
  const cards = new Map<string, string[]>()
  const achievementAliases = new Map<string, string>()
  for (const card of value.cards as unknown[]) {
    check(isRecord(card) && Object.keys(card).every(key => ['sectionId', 'nodeId', 'aliases', 'achievementAlias'].includes(key)) && typeof card.sectionId === 'string' &&
      typeof card.nodeId === 'string' && labels(card.aliases), `invalid card alias in ${context}`)
    check(targets.get(card.nodeId) === card.sectionId && !cards.has(card.nodeId),
      `missing or repeated alias target ${card.sectionId}/${card.nodeId} in ${context}`)
    if (card.achievementAlias !== undefined) {
      check(isLabel(card.achievementAlias) && !achievementAliases.has(card.achievementAlias), 'invalid achievement alias')
      achievementAliases.set(card.achievementAlias, card.nodeId)
    }
    cards.set(card.nodeId, card.aliases)
  }
  return { routeAliases, readings, cards, achievementAliases }
}

type LocaleSource = {
  core: Record<string, string>
  menus: Record<string, string>
  sections: Map<string, Record<string, string>>
  nodeIndex: Map<string, { sectionId: string; text: string }>
}

function loadSource(guide: ReturnType<typeof loadGuide>, lang: SearchLocale, sections: NeutralSection[]): LocaleSource {
  const values = new Map(sections.map(({ sectionId }) => [
    sectionId, guide.chunkValues(lang, 'sections/' + sectionId),
  ]))
  const nodeIndex = new Map(Object.entries(guide.buildNodeIndex(lang)))
  for (const { sectionId, nodes } of sections) {
    const texts = values.get(sectionId)!
    for (const node of nodes) {
      const comment = node.comment
      if (comment) {
        const templates = [comment.selectId, comment.cautionId, comment.eventNoteId,
          ...comment.optionGroups.map(group => group.eventNoteId), ...comment.rules?.map(rule => rule.textId) ?? []]
        for (const key of [comment.titleId, comment.summaryId, ...templates]) {
          if (!key) continue
          const value = texts[key]
          check(typeof value === 'string', `${lang} missing comment value ${key} in ${sectionId}`)
          if (templates.includes(key)) {
            for (const [, index] of value.matchAll(/\{(\d+)\}/g)) {
              check(comment.selectRefs?.[Number(index)], `${lang} unknown comment placeholder {${index}} in ${key}`)
            }
          }
        }
      }
      check(isLabel(nodeIndex.get(node.id)?.text), `${lang} missing label or unresolved markup at ${sectionId}/${node.id}`)
    }
  }
  return { core: guide.chunkValues(lang, 'core'), menus: guide.chunkValues(lang, 'menus'), sections: values, nodeIndex }
}

const unique = (values: string[]) => [...new Set(values)]
const refKey = (ref: Omit<NodeRef, 'kind'>) => ref.sectionId + '/' + ref.nodeId

function sectionAncestors(section: ReturnType<typeof localizeSection>) {
  const parents = new Map<string, string[]>()
  for (const { from, to } of section.edges) {
    const incoming = parents.get(to) ?? []
    incoming.push(from)
    parents.set(to, incoming)
  }
  return function* layers(id: string) {
    const seen = new Set<string>()
    let layer = [id]
    while (layer.length) {
      yield layer
      for (const node of layer) seen.add(node)
      layer = [...new Set(layer.flatMap(node => parents.get(node) ?? []))].filter(node => !seen.has(node))
    }
  }
}

type Ancestors = ReturnType<typeof sectionAncestors>

function groupBy<T>(items: T[], key: (item: T) => string) {
  const groups = new Map<string, T[]>()
  for (const item of items) {
    const label = key(item)
    const group = groups.get(label) ?? []
    group.push(item)
    groups.set(label, group)
  }
  return groups
}

function distinguishResults(docs: SourcedDoc[], ancestors: Ancestors, catalog: Catalog, branches: ReadonlyMap<string, boolean>) {
  const byId = new Map(docs.map(doc => [doc.nodeId, doc]))
  const groups = groupBy(docs, doc => JSON.stringify([doc.kind, doc.text, doc.date]))

  function* contexts(doc: SourcedDoc) {
    const tag = catalog.endings[doc.nodeId]?.safeTag
    if (tag) yield { id: doc.nodeId, text: tag }
    for (const layer of ancestors(doc.nodeId)) {
      const node = layer.map(id => byId.get(id)).find(node => node && node.kind !== 'date' &&
        node.text !== doc.text && !branches.has(node.nodeId))
      if (node) yield { id: node.nodeId, text: node.text }
    }
  }

  // Keep only the levels that split a group. Repeated menus can require
  // both the menu title and an earlier choice to identify the occurrence.
  for (const group of groups.values()) {
    if (group.length < 2) continue
    const pending = [group.map(doc => ({ doc, path: contexts(doc) }))]
    while (pending.length) {
      const rows = pending.pop()!
      const next = rows.map(row => ({ ...row, label: row.path.next().value }))
      if (!next.some(row => row.label)) continue
      const parts = groupBy(next, row => row.label?.text ?? '')
      if (parts.size > 1) {
        for (const { doc, label } of next) {
          if (!label) continue
          if (doc.parent) (doc.ancestors ??= []).push(label)
          else {
            doc.parent = label.text
            doc.parentNodeId = label.id
          }
        }
      }
      for (const part of parts.values()) if (part.length > 1) pending.push(part)
    }
  }
}

function sectionDates(section: ReturnType<typeof localizeSection>, ancestors: Ancestors) {
  const anchors = new Map(section.nodes.filter(node => node.kind === 'date')
    .map(node => [node.id, node.text.match(/(?:\d{1,2}月\d{1,2}日|[A-Za-z]+ \d{1,2})$/)?.[0] ?? '']))
  const result = new Map<string, { date: string; dateNodeId: string }>()
  for (const { id } of section.nodes) {
    for (const layer of ancestors(id)) {
      const dates = new Set(layer.filter(node => anchors.has(node)).map(node => anchors.get(node)!))
      if (dates.size) {
        const date = dates.values().next().value
        if (dates.size === 1 && date) result.set(id, { date, dateNodeId: layer.find(node => anchors.get(node) === date)! })
        break
      }
    }
  }
  return result
}

function addField(doc: SearchDoc, kind: SearchField['kind'], text: string | null | undefined, source?: string) {
  if (!text?.trim() || text === doc.text) return
  check(!markup.test(text), `unresolved text markup at ${doc.sectionId}/${doc.nodeId} (${kind})`)
  const fields = doc.fields ??= []
  if (!fields.some(field => field.kind === kind && field.text === text && field.source === source)) {
    fields.push({ kind, text, source })
  }
}

function addMenuFields(doc: SearchDoc, menu: SteamMenu, direct: boolean) {
  const source = menu.scriptMenuId + '@' + menu.parentId
  for (const choice of menu.choices) {
    check(isLabel(choice.text), `unresolved menu choice in ${source}, option ${choice.index + 1}`)
    // A linked option gets its own occurrence wording. Its callers carry the
    // same wording as a related label so that the option itself ranks first.
    addField(doc, direct && !choice.nodeId ? 'choice' : 'reference', choice.text, source)
    addField(doc, 'note', choice.outcome?.text)
  }
  for (const variant of menu.variants ?? []) {
    for (const choice of variant.choices) {
      check(isLabel(choice.text), `unresolved variant ${variant.id} choice in ${source}`)
      addField(doc, direct ? 'choice' : 'reference', choice.text, source + '/' + variant.id)
    }
    addField(doc, 'note', variant.partner)
    addField(doc, 'note', variant.prompt)
  }
  addField(doc, 'note', menu.prompt)
  addField(doc, 'note', menu.note)
  addField(doc, 'note', menu.variantNote)
}

function addReadings(doc: SearchDoc, readings: ReadonlyMap<string, string>, used: Set<string>) {
  const originals = unique([doc.text, ...(doc.fields ?? [])
    .filter(field => field.kind === 'title' || field.kind === 'choice').map(field => field.text)])
  const forms = new Set<string>()
  for (const original of originals) {
    const substitutions = [...readings].filter(([term]) => original.includes(term))
    let combined = original
    for (const [term, reading] of substitutions) {
      used.add(term)
      combined = combined.replaceAll(term, reading)
    }
    for (const text of unique([combined, ...substitutions.map(([term, reading]) => original.replaceAll(term, reading))])) {
      if (text === original || forms.has(text)) continue
      forms.add(text)
      const docForms = doc.forms ??= []
      docForms.push({ kind: 'reading', text, original: original === doc.text ? undefined : original })
    }
  }
}

function addLegacyAliases(doc: SearchDoc, lang: SearchLocale) {
  const extra: string[] = []
  if (lang === 'ja') {
    const mapped = doc.text
      .replaceAll('グッドエンド', ' good ending')
      .replaceAll('バッドエンド', ' bad ending')
      .replaceAll('トゥルーエンド', ' true ending')
      .replace(/エンド$/, ' ending')
      .replace(/\s+/g, ' ')
      .trim()
    if (mapped !== doc.text) extra.push(mapped)
  } else if (lang === 'en') {
    if (doc.kind === 'quit') {
      const possessive = doc.text.replace(/^([A-Z][a-z]+) (Good|True|Bad) Ending\b/, "$1's $2 Ending")
      if (possessive !== doc.text) extra.push(possessive)
    }
    if (/\bLight Orbs?\b/.test(doc.text)) {
      extra.push(doc.text.replace(/\bLight Orbs\b/g, 'orbs of light').replace(/\bLight Orb\b/g, 'orb of light'))
    }
  }
  for (const text of extra) {
    if (text === doc.text) continue
    const forms = doc.forms ??= []
    if (!forms.some(form => form.text === text)) forms.push({ kind: 'alias', text })
  }
}

export function generateSearchIndexes(guide = loadGuide()): Record<SearchLocale, SearchIndex> {
  const { manifest, owners: targets, menuTable } = guide
  const neutralSections = [...guide.sections.values()]
  const routes = new Set(manifest.routes.map(route => route.id))
  const editorial = validateSearchAliases(guide.searchAliases, routes, targets)
  for (const id of editorial.achievementAliases.keys()) {
    check(guide.achievements.some(item => item.id === id && item.kind === 'target'), 'unknown achievement alias ' + id)
  }
  const liveMenuIds = boundMenus(menuTable).filter(binding => binding.role === 'live-choice').map(binding => binding.parentId)
  const choices = liveChoiceNodes(menuTable)
  const parents = choiceParents(menuTable)
  const sources = { zh: loadSource(guide, 'zh', neutralSections), en: loadSource(guide, 'en', neutralSections), ja: loadSource(guide, 'ja', neutralSections) }
  const routeTerms = new Map(manifest.routes.map(({ id, labelId }) => [id, unique([
    id.replaceAll('-', ' '),
    ...searchLocales.flatMap(lang => {
      const values = sources[lang].core
      return [values[`route.${id}.title`], ...(values[labelId ?? `route.${id}.label`] ?? '').split(/[/／]/)]
    }),
    ...(editorial.routeAliases.get(id) ?? []),
  ].map(value => value?.trim()).filter(isLabel))]))
  const usedReadings = new Set<string>()
  const indexes = {} as Record<SearchLocale, SearchIndex>

  for (const lang of searchLocales) {
    const catalog = guide.catalogs[lang]
    const locale = languageFromPrefix(lang)!
    const messages = new URL(`../web/messages/${locale}.json`, import.meta.url)
    const ui = JSON.parse(readFileSync(messages, 'utf8'))
    const sectionInfo: Record<string, SearchSection> = {}

    // Project source labels before resolving references, grouping repeated titles,
    // extracting dates or deriving readings. Each pass sees only permitted inputs.
    function compile(shield: boolean) {
      const source = sources[lang]
      const values = new Map(source.sections)
      const labels = new Map(source.nodeIndex)
      const allowSpoilers = permitted('spoilerProtected', shield, 'search')
      if (!allowSpoilers) {
        for (const [id, mask] of Object.entries(catalog.masks)) {
          const { sectionId, node } = guide.nodeIndex.get(id)!
          labels.set(id, { sectionId, text: mask.maskedTitle })
          values.set(sectionId, { ...values.get(sectionId), [node.textId]: mask.maskedTitle })
        }
      }
      const nodeIndex = new Map([...labels].map(([id, entry]) => [id, { ...entry, parentId: parents.get(id) }]))
      const docs = new Map<string, SourcedDoc>()
      const sections = neutralSections.map(section => {
        try {
          return localizeSection(section, values.get(section.sectionId)!, {
            lang, liveMenuIds, choices, core: source.core, nodeIndex, routeText: routeTextResolver(source.core),
          })
        } catch (error) {
          throw new Error(`Search index: unable to localize ${lang}/${section.sectionId}`, { cause: error })
        }
      })

      for (const section of sections) {
        const { sectionId, route, title } = section
        const routeLabel = source.core[`route.${route}.label`]
        check(isLabel(routeLabel) && isLabel(source.core[`section.${sectionId}.title`]),
          `${lang} missing route or section label in ${sectionId}`)
        sectionInfo[sectionId] = { title, routeId: route, route: routeLabel, routeTerms: routeTerms.get(route)! }
        const ancestors = sectionAncestors(section)
        const dates = sectionDates(section, ancestors)
        const kinds = displayKinds(section)
        const { reading, attribution } = presentChapter(section)
        for (const node of reading) {
          if (node.visibility === 'hidden') continue
          const marks = attribution.eventMarksByNode.get(node.id)
          docs.set(node.id, {
            sectionId, nodeId: node.id, text: node.text, kind: kinds.get(node.id)!, endingKind: node.endingKind,
            eventMarks: marks?.length ? marks : undefined, ...dates.get(node.id),
          })
        }
        distinguishResults(reading.flatMap(node => docs.get(node.id) ?? []), ancestors, catalog, guide.branches)
      }

      for (const section of sections) {
        for (const node of section.nodes) {
          const doc = docs.get(node.id)
          if (!doc) continue
          function addSegments(kind: SearchField['kind'], parts: Parameters<typeof selectSegmentText>[0], date?: string) {
            const prefix = date ? date + ' ' : ''
            addField(doc!, kind, prefix + selectSegmentText(parts))
          }
          const comment = node.comment
          const rows = node.formulaRules ?? comment?.rules
          for (const row of rows ?? []) addSegments('comment', row.segments, row.date)
          if (comment || rows) {
            const segments = [
              ...comment?.selectSegments ?? [],
              ...comment?.cautionSegments ?? [],
              ...comment?.eventNoteSegments ?? [],
              ...comment?.optionGroups.flatMap(group => group.eventNoteSegments ?? []) ?? [],
              ...rows?.flatMap(row => row.segments) ?? [],
            ]
            for (const segment of segments) {
              if (segment.kind !== 'ref') continue
              const ref = segment.ref
              addField(doc, 'reference', segment.text, ref.kind === 'node' ? refKey(ref) : 'route.' + ref.routeId)
            }
          }
          if (comment) {
            addField(doc, 'title', comment.title)
            addField(doc, 'comment', comment.summary)
            if (comment.cautionSegments) addSegments('caution', comment.cautionSegments)
            else addField(doc, 'caution', comment.caution)
            addSegments('comment', comment.selectSegments)
            if (comment.eventNoteSegments) addSegments('note', comment.eventNoteSegments)
            else addField(doc, 'note', comment.eventNote)
            for (const group of comment.optionGroups) {
              for (const choice of group.choices) {
                addField(doc, 'reference', choice.text, choice.ref && refKey(choice.ref))
              }
              if (group.eventNoteSegments) addSegments('note', group.eventNoteSegments)
              else addField(doc, 'note', group.eventNote)
            }
          }
          for (const note of node.asideNotes ?? []) addField(doc, 'note', note)
          for (const badge of node.routeBadges) {
            const safe = maskedBadgeLabel(badge.key, shield, ui.ui_spoiler_hidden_character, doc.sectionId, 'search')
            addField(doc, 'reference', safe ?? badge.label, 'badge.' + badge.key)
          }
          if (node.conditionRef) {
            const ref = node.conditionRef
            addField(doc, 'condition', labels.get(ref.nodeId)?.text, refKey(ref))
          }
          for (const { target } of node.jumps) {
            addField(doc, 'reference', labels.get(target.nodeId)?.text, refKey(target))
          }
        }
        // Successor indexing follows graph semantics even when a choice displays as an event or orb.
        const rawKinds = new Map(section.nodes.map(node => [node.id, node.kind]))
        for (const { from, to } of section.edges) {
          const parent = docs.get(from)
          const child = docs.get(to)
          if (!parent || !child) continue
          if (rawKinds.get(to) === 'option') {
            if (!child.parent && (rawKinds.get(from) === 'selection' || rawKinds.get(from) === 'condition')) {
              child.parent = parent.text
              child.parentNodeId = parent.nodeId
            }
            const key = child.sectionId + '/' + child.nodeId
            addField(parent, 'successor', child.text, key)
            // Keep Chinese successor labels from the public guide in every locale.
            if (lang !== 'zh') {
              const mask = guide.catalogs.zh.masks[to]
              addField(parent, 'successor', mask && !allowSpoilers ? mask.maskedTitle : sources.zh.nodeIndex.get(to)?.text, key)
            }
          }
          if (rawKinds.get(from) === 'condition') {
            addField(child, 'condition', parent.text, parent.sectionId + '/' + parent.nodeId)
          }
        }
      }

      const menus = localizeMenus(menuTable, source.menus, labels, guide.exits)
      const referenced = new Map<string, SteamMenu[]>()
      for (const menu of menus.menus) {
        const parent = docs.get(menu.parentId)
        if (parent) addMenuFields(parent, menu, menu.role === 'live-choice')
        if (menu.role === 'live-choice') {
          const occurrences = referenced.get(menu.scriptMenuId) ?? []
          occurrences.push(menu)
          referenced.set(menu.scriptMenuId, occurrences)
        }
        for (const choice of menu.choices) {
          const target = choice.nodeId ? docs.get(choice.nodeId) : undefined
          if (target) addField(target, 'choice', choice.text, menu.scriptMenuId + '@' + menu.parentId)
        }
      }
      for (const [nodeId, node] of Object.entries(menus.nodes)) {
        const doc = docs.get(nodeId)
        if (!doc) continue
        addField(doc, 'note', node.scriptNote)
        for (const id of node.menuRefs ?? []) {
          for (const menu of referenced.get(id) ?? []) addMenuFields(doc, menu, false)
        }
      }
      for (const doc of docs.values()) {
        const ending = catalog.endings[doc.nodeId]
        if (ending) {
          addField(doc, 'catalog', ending.safeTag)
          addField(doc, 'catalog', endingNote(ending, shield, 'search'))
        }
        const mask = catalog.masks[doc.nodeId]
        for (const text of mask?.safeAliases ?? []) (doc.forms ??= []).push({ kind: 'alias', text })
        if (mask && !allowSpoilers) continue
        if (lang === 'ja') addReadings(doc, editorial.readings, usedReadings)
        addLegacyAliases(doc, lang)
        for (const text of [...editorial.cards.get(doc.nodeId) ?? [], ...searchLocales.map(key => guide.catalogs[key].eventAliases[doc.nodeId])]) {
          if (text && text !== doc.text) (doc.forms ??= []).push({ kind: 'alias', text })
        }
      }
      const aggregates: SearchDoc[] = []
      for (const item of guide.achievements) {
        const { title, description, safeAliases } = catalog.achievements[item.id]
        const visible = permitted(achievementVisibility(item.hidden), shield, 'search')
        if (item.kind === 'orbs' || item.kind === 'all-achievements') {
          if (visible) aggregates.push({
            kind: 'achievement', achievementId: item.id, sectionId: '', nodeId: '', text: title,
            fields: [{ kind: 'note', text: description }],
          })
          continue
        }
        const doc = docs.get(item.kind === 'target' ? item.targetId : item.nodeId)
        check(doc, 'missing achievement destination ' + item.id)
        for (const text of safeAliases ?? []) (doc.forms ??= []).push({ kind: 'alias', text })
        if (visible) {
          addField(doc, 'catalog', title, item.id)
          addField(doc, 'catalog', description, item.id)
          const alias = editorial.achievementAliases.get(item.id)
          if (alias) {
            const forms = docs.get(alias)!.forms ??= []
            for (const key of searchLocales) {
              forms.push({ kind: 'alias', text: guide.catalogs[key].achievements[item.id].title })
            }
          }
        }
      }
      return { docs: [...docs.values()], aggregates }
    }
    const { docs, aggregates } = compile(false)
    const safe = compile(true)
    indexes[lang] = {
      schemaVersion: 4, lang, sections: sectionInfo, docs, aggregates, achievementLabel: ui.ui_steam,
      publicDocs: safe.docs.map((doc, i) => JSON.stringify(doc) === JSON.stringify(docs[i]) ? i : doc),
      publicAggregates: safe.aggregates,
    }
  }
  for (const term of editorial.readings.keys()) {
    check(usedReadings.has(term), `reading "${term}" has no Japanese title or choice in data/search-aliases.json`)
  }
  return indexes
}

export function serializeSearchIndex(index: SearchIndex): string {
  return JSON.stringify(index)
}
