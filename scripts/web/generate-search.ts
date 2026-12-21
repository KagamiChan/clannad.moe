import {
  achievementVisibility,
  endingNote,
  visibleBadge,
  visibleText,
  permitted,
} from '../../packages/web/src/visibility.ts'
import { displayKinds, presentChapter } from '../../packages/web/src/presentation.ts'
import { resultContext, type SourcedDoc } from '../../packages/web/src/search-match.ts'
import { loadGuide, isLabel, markup } from '../planner/guide-loader.ts'
import { readFileSync } from 'node:fs'
import { languageFromPrefix } from '@clannad/core/language'
import { selectSegmentText } from '../../packages/web/src/comment-template.ts'
import {
  liveChoiceNodes,
  localizeMenus,
  localizeSection,
  routeTextResolver,
  type SteamMenu,
} from '../../packages/web/src/localize-guide.ts'
import { boundMenus, choiceParents } from '@clannad/core/menu-table'
import {
  searchLocales,
  type SearchDoc,
  type SearchField,
  type SearchIndex,
  type SearchLocale,
  type SearchSection,
} from '../../packages/web/src/search-types.ts'
import type { NeutralSection, NodeRef, NodeIndexEntry } from '@clannad/core/types'

function check(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error('Search index: ' + message)
}

type LocaleSource = {
  core: Record<string, string>
  menus: Record<string, string>
  sections: Map<string, Record<string, string>>
  nodeIndex: Map<string, NodeIndexEntry>
}

function loadSource(guide: ReturnType<typeof loadGuide>, lang: SearchLocale, sections: NeutralSection[]): LocaleSource {
  const values = new Map(sections.map(({ sectionId }) => [sectionId, guide.chunkValues(lang, 'sections/' + sectionId)]))
  const nodeIndex = new Map(Object.entries(guide.buildNodeIndex(lang)))
  for (const { sectionId, nodes } of sections) {
    const texts = values.get(sectionId)!
    for (const node of nodes) {
      const comment = node.comment
      if (comment) {
        const templates = [
          comment.selectId,
          comment.cautionId,
          comment.eventNoteId,
          ...comment.optionGroups.map((group) => group.eventNoteId),
          ...(comment.rules?.map((rule) => rule.textId) ?? []),
        ]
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
      check(
        isLabel(nodeIndex.get(node.id)?.text),
        `${lang} missing label or unresolved markup at ${sectionId}/${node.id}`,
      )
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
      layer = [...new Set(layer.flatMap((node) => parents.get(node) ?? []))].filter((node) => !seen.has(node))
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

function distinguishResults(
  docs: SourcedDoc[],
  ancestors: Ancestors,
  labels: ReadonlyMap<string, NodeIndexEntry>,
  branches: ReadonlyMap<string, boolean>,
) {
  const byId = new Map(docs.map((doc) => [doc.nodeId, doc]))
  const groups = groupBy(docs, (doc) => JSON.stringify([doc.kind, doc.text, doc.date]))

  function* contexts(doc: SourcedDoc) {
    const tag = labels.get(doc.nodeId)?.endingMeta?.safeTag
    if (tag) yield { id: doc.nodeId, text: tag }
    for (const layer of ancestors(doc.nodeId)) {
      const node = layer
        .map((id) => byId.get(id))
        .find((node) => node && node.kind !== 'date' && node.text !== doc.text && !branches.has(node.nodeId))
      if (node) yield { id: node.nodeId, text: node.text }
    }
  }

  // Keep only the levels that split a group. Repeated menus can require
  // both the menu title and an earlier choice to identify the occurrence.
  for (const group of groups.values()) {
    if (group.length < 2) continue
    const pending = [group.map((doc) => ({ doc, path: contexts(doc) }))]
    while (pending.length) {
      const rows = pending.pop()!
      const next = rows.map((row) => ({ ...row, label: row.path.next().value }))
      if (!next.some((row) => row.label)) continue
      const parts = groupBy(next, (row) => row.label?.text ?? '')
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
  const anchors = new Map(
    section.nodes
      .filter((node) => node.kind === 'date')
      .map((node) => [node.id, node.text.match(/(?:\d{1,2}月\d{1,2}日|[A-Za-z]+ \d{1,2})$/)?.[0] ?? '']),
  )
  const result = new Map<string, { date: string; dateNodeId: string }>()
  for (const { id } of section.nodes) {
    for (const layer of ancestors(id)) {
      const dates = new Set(layer.filter((node) => anchors.has(node)).map((node) => anchors.get(node)!))
      if (dates.size) {
        const date = dates.values().next().value
        if (dates.size === 1 && date)
          result.set(id, { date, dateNodeId: layer.find((node) => anchors.get(node) === date)! })
        break
      }
    }
  }
  return result
}

function addField(doc: SearchDoc, kind: SearchField['kind'], text: string | null | undefined, source?: string) {
  if (!text?.trim() || text === doc.text) return
  check(!markup.test(text), `unresolved text markup at ${doc.sectionId}/${doc.nodeId} (${kind})`)
  const fields = (doc.fields ??= [])
  if (!fields.some((field) => field.kind === kind && field.text === text && field.source === source)) {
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

export function generateSearchIndexes(
  guide = loadGuide(),
  messageRoot = new URL('../../packages/web/messages/', import.meta.url),
): Record<SearchLocale, SearchIndex> {
  const { manifest, searchAliases: editorial, menuTable } = guide
  const neutralSections = [...guide.sections.values()]
  const liveMenuIds = boundMenus(menuTable)
    .filter((binding) => binding.role === 'live-choice')
    .map((binding) => binding.parentId)
  const choices = liveChoiceNodes(menuTable)
  const parents = choiceParents(menuTable)
  const sources = {
    zh: loadSource(guide, 'zh', neutralSections),
    en: loadSource(guide, 'en', neutralSections),
    ja: loadSource(guide, 'ja', neutralSections),
  }
  const routeTerms = new Map(
    manifest.routes.map(({ id, labelId }) => [
      id,
      unique(
        [
          id.replaceAll('-', ' '),
          ...searchLocales.flatMap((lang) => {
            const values = sources[lang].core
            return [values[`route.${id}.title`], ...(values[labelId ?? `route.${id}.label`] ?? '').split(/[/／]/)]
          }),
          ...(editorial.routeAliases.get(id) ?? []),
        ]
          .map((value) => value?.trim())
          .filter(isLabel),
      ),
    ]),
  )
  const indexes = {} as Record<SearchLocale, SearchIndex>

  for (const lang of searchLocales) {
    const catalog = guide.catalogs[lang]
    const locale = languageFromPrefix(lang)!
    const messages = new URL(`${locale}.json`, messageRoot)
    const ui = JSON.parse(readFileSync(messages, 'utf8'))
    const sectionInfo: Record<string, SearchSection> = {}

    // Project source labels before resolving references, grouping repeated titles,
    // extracting dates. Each pass sees only permitted inputs.
    function compile(shield: boolean) {
      const source = sources[lang]
      const values = new Map(source.sections)
      const labels = new Map(source.nodeIndex)
      const allowSpoilers = permitted('spoilerProtected', shield, 'search')
      if (!allowSpoilers) {
        for (const section of neutralSections) {
          const projected = { ...values.get(section.sectionId) }
          for (const node of section.nodes) {
            const entry = labels.get(node.id)!
            if (!entry.spoiler) continue
            labels.set(node.id, { ...entry, text: ui.ui_spoiler_hidden })
            projected[node.textId] = ui.ui_spoiler_hidden
          }
          values.set(section.sectionId, projected)
        }
      }
      const nodeIndex = new Map([...labels].map(([id, entry]) => [id, { ...entry, parentId: parents.get(id) }]))
      const docs = new Map<string, SourcedDoc>()
      const sections = neutralSections.map((section) => {
        try {
          return localizeSection(section, values.get(section.sectionId)!, {
            lang,
            liveMenuIds,
            choices,
            core: source.core,
            nodeIndex,
            routeText: routeTextResolver(source.core),
          })
        } catch (error) {
          throw new Error(`Search index: unable to localize ${lang}/${section.sectionId}`, { cause: error })
        }
      })

      for (const section of sections) {
        const { sectionId, route, title } = section
        const routeLabel = source.core[`route.${route}.label`]
        check(
          isLabel(routeLabel) && isLabel(source.core[`section.${sectionId}.title`]),
          `${lang} missing route or section label in ${sectionId}`,
        )
        sectionInfo[sectionId] = { title, routeId: route, route: routeLabel, routeTerms: routeTerms.get(route)! }
        const ancestors = sectionAncestors(section)
        const dates = sectionDates(section, ancestors)
        const kinds = displayKinds(section)
        const { reading, attribution } = presentChapter(section, manifest.assets?.eventMarks ?? [])
        for (const node of reading) {
          if (node.visibility === 'hidden') continue
          const marks = attribution.eventMarksByNode.get(node.id)
          docs.set(node.id, {
            sectionId,
            nodeId: node.id,
            text: node.text,
            spoiler: node.spoiler,
            kind: kinds.get(node.id)!,
            endingKind: node.endingKind,
            eventMarks: marks?.length ? marks : undefined,
            ...dates.get(node.id),
          })
        }
        distinguishResults(
          reading.flatMap((node) => docs.get(node.id) ?? []),
          ancestors,
          labels,
          guide.branches,
        )
      }

      for (const section of sections) {
        for (const node of section.nodes) {
          const doc = docs.get(node.id)
          if (!doc) continue
          function addSegments(
            kind: SearchField['kind'],
            parts: Parameters<typeof selectSegmentText>[0],
            date?: string,
          ) {
            const prefix = date ? date + ' ' : ''
            addField(doc!, kind, prefix + selectSegmentText(parts))
          }
          const comment = node.comment
          const rows = node.formulaRules ?? comment?.rules
          for (const row of rows ?? []) addSegments('comment', row.segments, row.date)
          if (comment || rows) {
            const segments = [
              ...(comment?.selectSegments ?? []),
              ...(comment?.cautionSegments ?? []),
              ...(comment?.eventNoteSegments ?? []),
              ...(comment?.optionGroups.flatMap((group) => group.eventNoteSegments ?? []) ?? []),
              ...(rows?.flatMap((row) => row.segments) ?? []),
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
            addField(
              doc,
              'reference',
              visibleBadge(badge, shield, ui.ui_spoiler_hidden),
              shield && badge.spoiler ? undefined : 'badge.' + badge.key,
            )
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
        const rawKinds = new Map(section.nodes.map((node) => [node.id, node.kind]))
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
              addField(
                parent,
                'successor',
                visibleText(sources.zh.nodeIndex.get(to)!, shield, ui.ui_spoiler_hidden),
                key,
              )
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
        if (doc.parentNodeId) doc.parentSpoiler = labels.get(doc.parentNodeId)?.spoiler
        if (doc.dateNodeId) doc.dateSpoiler = labels.get(doc.dateNodeId)?.spoiler
        for (const ancestor of doc.ancestors ?? []) ancestor.spoiler = labels.get(ancestor.id)?.spoiler
        const { endingMeta: ending } = labels.get(doc.nodeId)!
        if (ending) {
          addField(doc, 'catalog', ending.safeTag)
          addField(doc, 'catalog', endingNote(ending, shield, 'search'))
        }
        if (doc.spoiler && !allowSpoilers) continue
        for (const text of [
          ...(editorial.cards.get(doc.nodeId) ?? []),
          ...searchLocales.map((key) => guide.catalogs[key].eventAliases[doc.nodeId]),
        ]) {
          if (text && text !== doc.text) (doc.aliases ??= []).push(text)
        }
      }
      // Number only results that still coincide after the shield hides their distinguishing context.
      const collisions = groupBy([...docs.values()], (doc) => {
        const { route, title } = sectionInfo[doc.sectionId]
        const context = resultContext({ ...doc, routeLabel: route, sectionTitle: title }, ui.ui_spoiler_hidden, true)
        return JSON.stringify([doc.sectionId, doc.kind, visibleText(doc, true, ui.ui_spoiler_hidden), context])
      })
      for (const group of collisions.values()) {
        if (group.length > 1)
          group.forEach((doc, i) => {
            doc.shieldOrdinal = i + 1
          })
      }
      const aggregates: SearchDoc[] = []
      for (const item of guide.achievements) {
        const { title, description, safeAliases } = catalog.achievements[item.id]
        const visible = permitted(achievementVisibility(item.hidden), shield, 'search')
        if (item.kind === 'orbs' || item.kind === 'all-achievements') {
          if (visible)
            aggregates.push({
              kind: 'achievement',
              achievementId: item.id,
              sectionId: '',
              nodeId: '',
              text: title,
              fields: [{ kind: 'note', text: description }],
            })
          continue
        }
        const doc = docs.get(item.kind === 'target' ? item.targetId : item.nodeId)
        check(doc, 'missing achievement destination ' + item.id)
        for (const text of safeAliases ?? []) (doc.aliases ??= []).push(text)
        if (visible) {
          addField(doc, 'catalog', title, item.id)
          addField(doc, 'catalog', description, item.id)
          const alias = editorial.achievementAliases.get(item.id)
          if (alias) {
            const aliases = (docs.get(alias)!.aliases ??= [])
            for (const key of searchLocales) {
              aliases.push(guide.catalogs[key].achievements[item.id].title)
            }
          }
        }
      }
      return { docs: [...docs.values()], aggregates }
    }
    const { docs, aggregates } = compile(false)
    const safe = compile(true)
    indexes[lang] = {
      schemaVersion: 5,
      lang,
      sections: sectionInfo,
      docs,
      aggregates,
      achievementLabel: ui.ui_steam,
      publicDocs: safe.docs.map((doc, i) => (JSON.stringify(doc) === JSON.stringify(docs[i]) ? i : doc)),
      publicAggregates: safe.aggregates,
    }
  }
  return indexes
}

export function serializeSearchIndex(index: SearchIndex): string {
  return JSON.stringify(index)
}
