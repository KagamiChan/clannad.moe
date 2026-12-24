import { attachRetryOutcomes, displayKinds, presentChapter } from '../../packages/web/src/presentation.ts'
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
import { buildScopeFormulaIndex } from '@clannad/core/condition-formula'
import { boundMenus, choiceParents } from '@clannad/core/menu-table'
import { deriveSkillAsideKeys } from '@clannad/core/condition-formula'
import {
  compactSearchIndex,
  searchLocales,
  type SearchDoc,
  type SearchField,
  type SearchIndex,
  type SearchLocale,
  type SearchSection,
} from '../../packages/web/src/search-types.ts'
import { formatEndingSummary } from '@clannad/core/ending-projection'
import type { EndingSummaryNote } from '@clannad/core/node-labels'
import type { EndingSummaryProjection } from '@clannad/core/planner-types'
import { generatePlanner } from '../planner/generate-planner.ts'
import type { GraphNode, NeutralSection, NodeIndexEntry } from '@clannad/core/types'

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
          comment.summaryId,
          comment.cautionId,
          comment.eventNoteId,
          ...comment.optionGroups.map((group) => group.eventNoteId),
          ...(comment.rules?.map((rule) => rule.textId) ?? []),
        ]
        for (const key of [comment.titleId, ...templates]) {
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
      for (const key of node.asideNoteIds) {
        const value = texts[key]
        check(typeof value === 'string', `${lang} missing aside value ${key} in ${sectionId}`)
        for (const [, index] of value.matchAll(/\{(\d+)\}/g)) {
          check(node.asideRefs?.[Number(index)], `${lang} unknown aside placeholder {${index}} in ${key}`)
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
  docs: SearchDoc[],
  ancestors: Ancestors,
  labels: ReadonlyMap<string, NodeIndexEntry>,
  branches: ReadonlyMap<string, boolean>,
) {
  const byId = new Map(docs.map((doc) => [doc.nodeId, doc]))
  const groups = groupBy(docs, (doc) => JSON.stringify([doc.kind, doc.text, doc.date]))

  function* contexts(doc: SearchDoc) {
    const tag = labels.get(doc.nodeId)?.endingMeta?.safeTag
    if (tag) yield tag
    for (const layer of ancestors(doc.nodeId)) {
      const node = layer
        .map((id) => byId.get(id))
        .find((node) => node && node.kind !== 'date' && node.text !== doc.text && !branches.has(node.nodeId))
      if (node) yield node.text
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
      const parts = groupBy(next, (row) => row.label ?? '')
      if (parts.size > 1) {
        for (const { doc, label } of next) {
          if (!label) continue
          if (doc.parent) (doc.ancestors ??= []).push(label)
          else doc.parent = label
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
  const result = new Map<string, string>()
  for (const { id } of section.nodes) {
    for (const layer of ancestors(id)) {
      const dates = new Set(layer.filter((node) => anchors.has(node)).map((node) => anchors.get(node)!))
      if (dates.size) {
        const date = dates.values().next().value
        if (dates.size === 1 && date) result.set(id, date)
        break
      }
    }
  }
  return result
}

function isBodyFieldKind(kind: SearchField['kind']): boolean {
  return kind !== 'catalog' && kind !== 'choice' && kind !== 'title'
}

function addField(doc: SearchDoc, kind: SearchField['kind'], text: string | null | undefined) {
  if (!text?.trim() || text === doc.text) return
  check(!markup.test(text), `unresolved text markup at ${doc.sectionId}/${doc.nodeId} (${kind})`)
  const fields = (doc.fields ??= [])
  if (isBodyFieldKind(kind)) {
    const existing = fields.find((field) => isBodyFieldKind(field.kind) && field.text === text)
    if (existing) {
      if (kind === 'successor') existing.kind = 'successor'
      return
    }
    fields.push({ kind, text })
    return
  }
  if (!fields.some((field) => field.kind === kind && field.text === text)) {
    fields.push({ kind, text })
  }
}

function addMenuFields(doc: SearchDoc, menu: SteamMenu, direct: boolean) {
  const source = menu.scriptMenuId + '@' + menu.parentId
  for (const choice of menu.choices) {
    check(isLabel(choice.text), `unresolved menu choice in ${source}, option ${choice.index + 1}`)
    // A linked option gets its own occurrence wording. Its callers carry the
    // same wording as a related label so that the option itself ranks first.
    addField(doc, direct && !choice.nodeId ? 'choice' : 'reference', choice.text)
    addField(doc, 'note', choice.outcome?.text)
  }
  for (const variant of menu.variants ?? []) {
    for (const choice of variant.choices) {
      check(isLabel(choice.text), `unresolved variant ${variant.id} choice in ${source}`)
      addField(doc, direct ? 'choice' : 'reference', choice.text)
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
  endingSummaries: readonly EndingSummaryProjection[] = generatePlanner(guide).endingSummaries ?? [],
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

    const source = sources[lang]
    const { sections: values, nodeIndex: baseLabels } = source
    const summaryMap = new Map<string, EndingSummaryNote>()
    const labels = new Map<string, NodeIndexEntry>(baseLabels)
    for (const summary of endingSummaries) {
      const entry = baseLabels.get(summary.id)
      if (!entry?.endingMeta) continue
      const formatted = formatEndingSummary(summary, lang, baseLabels, source.core)
      const note: EndingSummaryNote = { guideNote: formatted.text, guideNoteSegments: formatted.segments }
      summaryMap.set(summary.id, note)
      labels.set(summary.id, { ...entry, endingMeta: { safeTag: entry.endingMeta.safeTag, ...note } })
    }
    const nodeIndex = new Map([...labels].map(([id, entry]) => [id, { ...entry, parentId: parents.get(id) }]))
    const derivedAsides = deriveSkillAsideKeys(neutralSections, guide.menuTable)
    const docs = new Map<string, SearchDoc>()
    const sections = neutralSections.map((section) => {
      try {
        return localizeSection(section, values.get(section.sectionId)!, {
          lang,
          liveMenuIds,
          choices,
          derivedAsides,
          core: source.core,
          nodeIndex,
          endingSummaries: summaryMap,
          routeText: routeTextResolver(source.core),
          eventMarks: manifest.assets?.eventMarks,
        })
      } catch (error) {
        throw new Error(`Search index: unable to localize ${lang}/${section.sectionId}`, { cause: error })
      }
    })

    const localizedNodes: GraphNode[] = []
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
      const outgoing = new Set(section.edges.map((edge) => edge.from))
      const { reading, attribution } = presentChapter(section, manifest.assets?.eventMarks ?? [])
      for (const node of reading) {
        if (node.visibility === 'hidden') continue
        const kind = kinds.get(node.id)!
        const isTransitionStub =
          kind === 'date' &&
          !outgoing.has(node.id) &&
          node.jumps.some((jump) => jump.kind === 'transition' && jump.target.sectionId !== sectionId) &&
          !node.comment &&
          !node.asideNotes?.length &&
          !node.routeBadges.length &&
          !node.conditionRef &&
          !node.conditionFormula &&
          !node.formulaRules?.length
        if (isTransitionStub) continue
        const marks = attribution.eventMarksByNode.get(node.id)
        docs.set(node.id, {
          sectionId,
          nodeId: node.id,
          text: node.text,
          kind,
          endingKind: node.endingKind,
          eventMarks: marks?.length ? marks : undefined,
          date: dates.get(node.id),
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
        function addSegments(kind: SearchField['kind'], parts: Parameters<typeof selectSegmentText>[0], date?: string) {
          const prefix = date ? date + ' ' : ''
          addField(doc!, kind, prefix + selectSegmentText(parts))
        }
        const comment = node.comment
        const rows = node.formulaRules ?? comment?.rules
        for (const row of rows ?? []) addSegments('comment', row.segments, row.date)
        if (comment || rows) {
          const segments = [
            ...(comment?.selectSegments ?? []),
            ...(comment?.summarySegments ?? []),
            ...(comment?.cautionSegments ?? []),
            ...(!comment?.optionGroups.length ? (comment?.eventNoteSegments ?? []) : []),
            ...(comment?.optionGroups.flatMap((group) => group.eventNoteSegments ?? []) ?? []),
            ...(rows?.flatMap((row) => row.segments) ?? []),
          ]
          for (const segment of segments) {
            if (segment.kind !== 'ref') continue
            addField(doc, 'reference', segment.text)
          }
        }
        if (comment) {
          addField(doc, 'title', comment.title)
          if (comment.summarySegments) addSegments('comment', comment.summarySegments)
          else addField(doc, 'comment', comment.summary)
          if (comment.cautionSegments) addSegments('caution', comment.cautionSegments)
          else addField(doc, 'caution', comment.caution)
          addSegments('comment', comment.selectSegments)
          if (!comment.optionGroups.length) {
            if (comment.eventNoteSegments) addSegments('note', comment.eventNoteSegments)
            else addField(doc, 'note', comment.eventNote)
          }
          for (const group of comment.optionGroups) {
            for (const choice of group.choices) {
              addField(doc, 'reference', choice.text)
            }
            if (group.eventNoteSegments) addSegments('note', group.eventNoteSegments)
            else addField(doc, 'note', group.eventNote)
          }
        }
        for (const note of node.asideNotes ?? []) addField(doc, 'note', note)
        for (const segments of node.asideNoteSegments ?? []) {
          for (const segment of segments ?? []) {
            if (segment.kind === 'ref') addField(doc, 'reference', segment.text)
          }
        }
        for (const badge of node.routeBadges) {
          addField(doc, 'reference', badge.label)
        }
        if (node.conditionRef) {
          addField(doc, 'condition', labels.get(node.conditionRef.nodeId)?.text)
        }
        localizedNodes.push(node)
        for (const { target, retry } of node.jumps) {
          addField(doc, 'reference', labels.get(target.nodeId)?.text)
          if (retry) addField(doc, 'note', retry.text)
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
          }
          addField(parent, 'successor', child.text)
        }
        if (rawKinds.get(from) === 'condition') {
          addField(child, 'condition', parent.text)
        }
      }
    }

    const scopeFormulas = buildScopeFormulaIndex(guide.sections.values())
    const menus = localizeMenus(menuTable, source.menus, labels, guide.exits, source.core, lang, scopeFormulas)
    const referenced = new Map<string, SteamMenu[]>()
    for (const menu of attachRetryOutcomes(menus.menus, localizedNodes)) {
      const parent = docs.get(menu.parentId)
      if (parent) addMenuFields(parent, menu, menu.role === 'live-choice')
      if (menu.role === 'live-choice') {
        const occurrences = referenced.get(menu.scriptMenuId) ?? []
        occurrences.push(menu)
        referenced.set(menu.scriptMenuId, occurrences)
      }
      for (const choice of menu.choices) {
        const target = choice.nodeId ? docs.get(choice.nodeId) : undefined
        if (target) addField(target, 'choice', choice.text)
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
      const { endingMeta: ending } = labels.get(doc.nodeId)!
      if (ending) {
        addField(doc, 'catalog', ending.safeTag)
        addField(doc, 'catalog', ending.guideNote)
      }
      for (const text of [
        ...(editorial.cards.get(doc.nodeId) ?? []),
        ...searchLocales.map((key) => guide.catalogs[key].eventAliases[doc.nodeId]),
      ]) {
        if (text && text !== doc.text) (doc.aliases ??= []).push(text)
      }
      if (doc.kind === 'orb' && lang !== 'zh' && !doc.aliases?.includes('光玉')) {
        ;(doc.aliases ??= []).push('光玉')
      }
    }
    const aggregates: SearchDoc[] = []
    for (const item of guide.achievements) {
      const { title, description, safeAliases } = catalog.achievements[item.id]
      if (item.kind === 'orbs' || item.kind === 'all-achievements') {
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
      addField(doc, 'catalog', title)
      addField(doc, 'catalog', description)
      const alias = editorial.achievementAliases.get(item.id)
      if (alias) {
        const aliases = (docs.get(alias)!.aliases ??= [])
        for (const key of searchLocales) {
          aliases.push(guide.catalogs[key].achievements[item.id].title)
        }
      }
    }
    indexes[lang] = {
      schemaVersion: 8,
      lang,
      sections: sectionInfo,
      docs: [...docs.values()],
      aggregates,
      achievementLabel: ui.ui_steam,
    }
  }
  return indexes
}

export function serializeSearchIndex(index: SearchIndex): string {
  return JSON.stringify(compactSearchIndex(index))
}
