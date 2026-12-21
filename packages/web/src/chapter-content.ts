import { isDrawnEdge } from '@clannad/core/menu-table'
import { skipExplanation } from './skip-explanation'
import { qualifyCommentLinks } from './comment-template'
import { distinctNoteTitle, displayKinds, nodeFacts, presentChapter } from './presentation'
import type { ChapterContent, ChapterGroup, ChapterItem, ChapterPart } from './chapter-types'
import { cachedLoad, loadMenuTable, loadNodeIndex, loadSection } from './data'
import { coreValue, kindLabel, loadUi, m, routeLabel, sectionTitle, type Lang } from './i18n'
import { menuHasVisibleDetails, type SteamMenu } from './localize-guide'
import { eventMarks, manifest, routeEntry, sectionExists } from './manifest'
import type { OptionAttribution } from '@clannad/core/option-events'
import type { CommentSelectSegment, GraphNode, Section } from '@clannad/core/types'

const plain = (text: string) => [{ text }]
const item = (text: string): ChapterItem => ({ parts: plain(text) })

// Split only prose, keeping inline links intact and the source ID on the first item.
function proseItems(parts: ChapterPart[], id?: string): ChapterItem[] {
  const items: ChapterItem[] = [{ id, parts: [] }]
  for (const part of parts) {
    if (part.target) {
      items.at(-1)!.parts.push(part)
      continue
    }
    const lines = part.text.split(/\n[•●▪][ \t]+/)
    for (const [index, line] of lines.entries()) {
      if (index) items.push({ parts: [] })
      const row = items.at(-1)!.parts
      const text = row.length ? line : line.replace(/^[•●▪]\s+/, '')
      if (text) row.push({ text })
    }
  }
  return items
}

type Presented = ReturnType<typeof presentChapter>
type Chapter = { section: Section; content: ChapterContent }
const presentations = new Map<string, Promise<Presented>>()
const chapters = new Map<string, Promise<Chapter>>()
const ready = new Map<string, Chapter>()

function loadPresentation(sectionId: string, lang: Lang) {
  return cachedLoad(presentations, lang + ':' + sectionId, async () => {
    const section = await loadSection(sectionId, lang)
    if (!section) throw new Error('Missing published chapter: ' + sectionId)
    return presentChapter(section, eventMarks)
  })
}

// Retain the hydrated chapter across client changes to the node query.
export function cacheChapter(section: Section, content: ChapterContent) {
  const chapter = { section, content }
  ready.set(content.lang + ':' + section.sectionId, chapter)
  return chapter
}

export async function loadPresentedSection(sectionId: string, lang: Lang) {
  const cached = ready.get(lang + ':' + sectionId)
  return cached?.section ?? (await loadPresentation(sectionId, lang)).section
}

export function getCachedChapter(sectionId: string, lang: Lang) {
  return ready.get(lang + ':' + sectionId)?.content
}

export function loadChapter(sectionId: string, lang: Lang) {
  if (!sectionExists(sectionId)) return Promise.resolve(undefined)
  const key = lang + ':' + sectionId
  const cached = ready.get(key)
  if (cached) return Promise.resolve(cached)
  return cachedLoad(chapters, key, async () => {
    const [{ section, reading, attribution }, menus, index] = await Promise.all([
      loadPresentation(sectionId, lang),
      loadMenuTable(lang),
      loadNodeIndex(lang),
      loadUi(lang),
    ])
    const content = buildChapter(section, reading, attribution, lang, menus, index)
    return cacheChapter(section, content)
  })
}

export function buildChapter(
  section: Section,
  reading: GraphNode[],
  attribution: OptionAttribution,
  lang: Lang,
  table: Awaited<ReturnType<typeof loadMenuTable>>,
  index: Awaited<ReturnType<typeof loadNodeIndex>>,
): ChapterContent {
  const locale = { locale: lang }
  const { sectionId } = section
  const kindById = displayKinds(section)
  // The VM's variant wires record the successor after a shot. All lineups
  // reach it through the same choice and consequence cards in the guide.
  const outgoing = new Map<string, string[]>()
  for (const { from, to } of section.edges.filter(isDrawnEdge)) {
    const targets = outgoing.get(from) ?? []
    targets.push(to)
    outgoing.set(from, targets)
  }
  const menuParents = new Map<string, string>()
  for (const menu of table.menus) {
    if (index.get(menu.parentId)?.sectionId !== sectionId || !menuHasVisibleDetails(menu)) continue
    if (menu.role === 'live-choice') {
      for (const choice of menu.choices) if (choice.nodeId) menuParents.set(choice.nodeId, menu.parentId)
    }
  }

  const nodes = new Map(section.nodes.map((node) => [node.id, node]))
  // Keep the same qualifiers on reading headings and incoming branch links.
  const qualifiers = new Map<string, string>()
  const duplicates = new Map<string, GraphNode[]>()
  for (const node of reading) {
    const key = kindById.get(node.id) + ':' + node.text.replace(/[?？]$/, '')
    const peers = duplicates.get(key) ?? []
    peers.push(node)
    duplicates.set(key, peers)
  }
  for (const peers of duplicates.values()) {
    for (const node of peers) {
      if (node.skipBadge) qualifiers.set(node.id, m[node.skipBadge]({}, locale))
      if (peers.length < 2 || qualifiers.has(node.id)) continue
      let context = menuParents.get(node.id)
      if (node.kind === 'condition') {
        // Compare the destinations beyond the answers, which can themselves
        // have identical labels when the same past choice is checked twice.
        const destinations = (id: string) => (outgoing.get(id) ?? []).flatMap((branch) => outgoing.get(branch) ?? [])
        const others = new Set(peers.filter((p) => p !== node).flatMap((p) => destinations(p.id)))
        context = destinations(node.id).find((id) => !others.has(id))
      }
      // A compound title is masked by its owner. Never embed a protected
      // second title in that string.
      if (context && !index.get(context)?.spoiler) {
        const label = index.get(context)?.text
        if (label)
          qualifiers.set(
            node.id,
            nodes.get(context)?.kind === 'date' ? m.ui_branch_date({ date: label }, locale) : label,
          )
      }
    }
  }
  function qualify(id: string, title: string) {
    const context = qualifiers.get(id)
    return context ? title + ' · ' + context : title
  }

  function nodeLink(target: { sectionId: string; nodeId: string }, text?: string): ChapterPart {
    return {
      target: { sectionId: target.sectionId, nodeId: target.nodeId },
      spoiler: index.get(target.nodeId)?.spoiler,
      text: text ?? qualify(target.nodeId, index.get(target.nodeId)?.text ?? target.nodeId),
    }
  }
  function localLink(nodeId: string, text?: string): ChapterPart {
    return nodeLink({ sectionId, nodeId }, text)
  }
  function commentParts(segments: CommentSelectSegment[]): ChapterPart[] {
    return qualifyCommentLinks(segments, (id) => sectionTitle(lang, id)).map((segment) => {
      if (segment.kind !== 'ref') return { text: segment.text }
      if (segment.ref.kind === 'node') return nodeLink(segment.ref, segment.text)
      const target = routeEntry(segment.ref.routeId)
      return {
        text: segment.text,
        target: target ? { sectionId: target } : undefined,
      }
    })
  }
  function makeMenu(menu: SteamMenu, label: string): ChapterGroup[] {
    const choices = [...menu.choices]
      .sort((a, b) => a.index - b.index)
      .map((choice) => {
        const target = choice.nodeId ? index.get(choice.nodeId) : undefined
        const parts =
          target && choice.nodeId
            ? [nodeLink({ sectionId: target.sectionId, nodeId: choice.nodeId }, choice.text)]
            : plain(choice.text)
        if (choice.extra) parts.push({ text: ' · ' + m.ui_choice_extra({}, locale) })
        if (target && target.sectionId !== sectionId) {
          parts.push({ text: ' · ' + sectionTitle(lang, target.sectionId) })
        }
        const outcome = choice.outcome
        if (outcome) {
          parts.push({ text: ' — ' + outcome.text })
          if (outcome.kind === 'retry' || outcome.kind === 'conditional-retry') {
            const parent = index.get(menu.parentId)
            if (parent) {
              const label = outcome.kind === 'retry' ? m.ui_retry_menu : m.ui_conditional_retry
              parts.push(
                { text: ' (' },
                nodeLink({ sectionId: parent.sectionId, nodeId: menu.parentId }, label({}, locale)),
                { text: ')' },
              )
            }
          }
        }
        return { parts }
      })
    const active = menu.variants?.find((variant) => variant.active)
    if (active) label += ' · ' + active.partner + ' · ' + m.ui_variant_active({}, locale)
    const groups: ChapterGroup[] = [
      { label, note: menu.prompt, annotation: menu.note ?? undefined, ordered: true, items: choices },
    ]
    if (menu.variants?.length) {
      groups.push({
        label: m.ui_variants_title({}, locale),
        items: [
          item(menu.variantNote ?? m.ui_variant_reference({}, locale)),
          ...menu.variants
            .filter((variant) => !variant.active)
            .map((variant) => ({
              parts: plain(variant.partner),
              groups: [
                {
                  label: '',
                  note: variant.prompt,
                  ordered: true,
                  items: [...variant.choices]
                    .sort((a, b) => a.index - b.index)
                    .map((choice) => ({
                      parts: choice.nodeId ? [localLink(choice.nodeId, choice.text)] : plain(choice.text),
                    })),
                },
              ],
            })),
        ],
      })
    }
    return groups
  }
  function events(
    group: Pick<NonNullable<GraphNode['comment']>, 'events' | 'eventNote' | 'eventNoteSegments'>,
  ): ChapterItem[] {
    const marks = (manifest.assets?.eventMarks ?? []).filter((_, i) => group.events[i])
    const items = marks.map((mark) => item(coreValue(lang, 'event.' + mark + '.label', mark)))
    if (group.eventNote)
      items.push(
        ...proseItems(group.eventNoteSegments ? commentParts(group.eventNoteSegments) : plain(group.eventNote)),
      )
    return items
  }

  function ruleParts(rule: { segments: CommentSelectSegment[]; date?: string }) {
    const parts = commentParts(rule.segments)
    if (rule.date) parts.unshift({ text: rule.date + ' · ' })
    return parts
  }

  function groupsFor(node: GraphNode, facts: ReturnType<typeof nodeFacts>): ChapterGroup[] {
    const groups: ChapterGroup[] = []
    const covered = new Set<string>()
    const branchLabels = new Map<string, string>()
    const { menus, explanation, returnLabels, continuations, returns } = facts
    for (const historical of [false, true]) {
      const label = historical ? m.ui_historical_menu_title : m.ui_game_menu_title
      const alternatives = menus.filter((menu) => (menu.role !== 'live-choice') === historical)
      alternatives.forEach((menu, i) => {
        const suffix =
          alternatives.length > 1 ? ' · ' + m.ui_alternative({ n: i + 1, total: alternatives.length }, locale) : ''
        const condition =
          suffix && !historical && !menu.variants?.length && menu.variantNote ? ' · ' + menu.variantNote : ''
        const menuGroups = makeMenu(menu, label({}, locale) + suffix + condition)
        // A recalled menu can list the condition's own branches directly.
        if (node.kind === 'condition' && continuations.length) {
          const list = menuGroups[0]
          const targets = list.items.map((item) => item.parts[0].target?.nodeId)
          if (
            continuations.every((target) => targets.includes(target.nodeId)) &&
            targets.length === continuations.length
          )
            list.itemsLabel = m.ui_chapter_branches({}, locale)
          else {
            // Mixed menus also have paths such as skipping the earlier choice.
            targets.forEach((id, index) => {
              if (id) branchLabels.set(id, list.label + ' · ' + (index + 1))
            })
          }
        }
        groups.push(...menuGroups)
        for (const choice of [...menu.choices, ...(menu.variants ?? []).flatMap((v) => v.choices)]) {
          if (choice.nodeId) covered.add(choice.nodeId)
        }
      })
    }
    const { source, reduced } = facts
    if (source)
      groups.push({
        label: m[source.kind]({}, locale),
        kind: 'source',
        items: [{ id: source.id, parts: [nodeLink(source.target)] }],
      })
    if (explanation) {
      groups.push({
        kind: 'skip',
        label: explanation.heading,
        note: explanation.lead + ' ' + explanation.description,
        items: explanation.rules.map((rule) => ({ parts: ruleParts(rule) })),
      })
    }
    const destinations = continuations.filter(
      (target) => !covered.has(target.nodeId) || branchLabels.has(target.nodeId),
    )
    // Follow the recalled menu's order even when chart edges were drawn in reverse.
    if (node.kind === 'condition' && menus.length === 1) {
      const order = new Map(menus[0].choices.map((choice) => [choice.nodeId, choice.index]))
      const position = (target: { nodeId: string }) => {
        const ref = nodes.get(target.nodeId)?.choiceRef
        return ref && order.get(ref.nodeId)
      }
      if (destinations.every((target) => position(target) !== undefined))
        destinations.sort((a, b) => position(a)! - position(b)!)
    }
    const branches: ChapterItem[] = destinations.map((target) => {
      const prefix = returnLabels?.[1] ?? branchLabels.get(target.nodeId)
      return { parts: prefix ? [{ text: prefix + ' · ' }, nodeLink(target)] : [nodeLink(target)] }
    })
    if (reduced)
      branches.unshift({
        id: reduced.id,
        parts: [{ text: m.ui_reduced_return({}, locale) + ' · ' }, nodeLink(reduced.parent)],
      })
    for (const target of returns) {
      if (returnLabels) branches.unshift({ parts: [{ text: returnLabels[0] + ' · ' }, nodeLink(target)] })
      else branches.push({ parts: [{ text: m.ui_chapter_return({}, locale) + ' · ' }, nodeLink(target)] })
    }
    if (branches.length) groups.push({ label: m.ui_chapter_branches({}, locale), items: branches })
    const jumps = facts.jumps.filter((jump) => jump.kind !== 'menuReturn' && sectionExists(jump.target.sectionId))
    if (jumps.length) {
      const labels = {
        retry: m.ui_chapter_retry,
        menuReturn: m.ui_chapter_return,
        transition: m.ui_chapter_transition,
      }
      groups.push({
        label: m.ui_chapter_jumps({}, locale),
        items: jumps.map((jump) => ({
          parts: [{ text: labels[jump.kind]({}, locale) + ' · ' }, nodeLink(jump.target)],
        })),
      })
    }

    const badgeLabels = {
      enter: m.ui_badge_enter_desc,
      exit: m.ui_badge_exit_desc,
      untrigger: m.ui_badge_untrigger_desc,
    }
    const routes = node.routeBadges
    if (routes.length) {
      groups.push({
        label: m.ui_routes({}, locale),
        items: routes.map((badge) => {
          const label = badgeLabels[badge.effect]
          const parts: ChapterPart[] = [{ text: badge.label, spoiler: badge.spoiler }]
          if (label) parts.push({ text: ' · ' + label({}, locale) })
          return { parts }
        }),
      })
    }
    for (const optionGroup of facts.paths) {
      const parts: ChapterPart[] = []
      for (const choice of optionGroup.choices) {
        if (parts.length) parts.push({ text: ' → ' })
        parts.push(choice.ref ? nodeLink(choice.ref, choice.text) : { text: choice.text })
      }
      groups.push({ label: m.ui_choice_path({}, locale), items: [{ parts }] })
      const affected = events(optionGroup)
      if (affected.length) groups.push({ label: m.ui_affected_events({}, locale), items: affected })
    }
    const affected = facts.events.flatMap(events)
    if (affected.length) groups.push({ label: m.ui_affected_events({}, locale), items: affected })
    for (const menu of facts.referenced) groups.push(...makeMenu(menu, m.ui_referenced_menu_title({}, locale)))
    return groups.filter((group) => group.items.length > 0)
  }

  return {
    lang,
    sectionId,
    title: section.title,
    route: routeLabel(lang, section.route),
    nodes: reading.map((node) => {
      const facts = nodeFacts(section, node, lang, {
        attribution,
        steamMenus: table,
        nodeIndex: index,
        skipExplanation,
      })
      const { hint, readingNotes: notes, caution, scriptNote } = facts
      const title = distinctNoteTitle(node)
      const groups = groupsFor(node, facts)
      const rules = {
        require: m.ui_require,
        exclude: m.ui_exclude,
        case: m.ui_case,
        checklist: m.ui_checklist,
        outcome: m.ui_outcome,
      }
      for (const rule of facts.rules ?? []) {
        const row = { id: rule.id, parts: ruleParts(rule) }
        const last = groups.at(-1)
        if (last?.kind === rule.kind) last.items.push(row)
        else groups.push({ kind: rule.kind, label: rules[rule.kind]({}, locale), items: [row] })
      }
      if (hint)
        groups.push({
          kind: 'select',
          label: m.ui_choice_hint({}, locale),
          items: proseItems(commentParts(hint.segments), hint.id),
        })
      if (caution)
        groups.push({
          kind: 'caution',
          label: m.ui_caution({}, locale),
          items: proseItems(caution.segments ? commentParts(caution.segments) : plain(caution.text)),
        })
      if (scriptNote)
        groups.push({ kind: 'scriptNote', label: m.ui_script_note({}, locale), items: proseItems(plain(scriptNote)) })
      const kind = kindLabel(lang, kindById.get(node.id)!, facts.returns.length > 0)
      return {
        id: node.id,
        title: qualify(node.id, node.text),
        spoiler: node.spoiler,
        kind,
        isOption: node.kind === 'option',
        noteHeading: title && m.ui_note_label({}, locale) + ' · ' + title,
        notes,
        groups,
      }
    }),
  }
}
