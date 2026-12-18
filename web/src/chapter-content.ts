import { getEndingMeta, isSpoilerMaskedTitle } from './ending-meta'
import { displayKinds, presentChapter } from './presentation'
import type { ChapterContent, ChapterGroup, ChapterItem, ChapterPart } from './chapter-types'
import { cachedLoad, loadMenuTable, loadNodeIndex, loadSection } from './data'
import { coreValue, kindLabel, loadUi, m, routeLabel, sectionTitle, type Lang } from './i18n'
import { deduplicateVisibleMenus, menuHasVisibleDetails, type SteamMenu } from './localize-guide'
import { manifest, routeEntry, sectionExists } from './manifest'
import type { OptionAttribution } from './option-events'
import { canonicalUrl, chapterPath, localizedPath, markdownPath } from './public-pages'
import type { CommentSelectSegment, GraphNode, Section } from './types'

const plain = (text: string) => [{ text }]
const item = (text: string): ChapterItem => ({ parts: plain(text) })

type Presented = ReturnType<typeof presentChapter>
type Chapter = { section: Section; content: ChapterContent }
const presentations = new Map<string, Promise<Presented>>()
const chapters = new Map<string, Promise<Chapter>>()
const ready = new Map<string, Chapter>()

function loadPresentation(sectionId: string, lang: Lang) {
  return cachedLoad(presentations, lang + ':' + sectionId, async () => {
    const section = await loadSection(sectionId, lang)
    if (!section) throw new Error('Missing published chapter: ' + sectionId)
    return presentChapter(section)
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

function buildChapter(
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
  const outgoing = new Map<string, { to: string; variant: boolean }[]>()
  for (const { from, to, source } of section.edges) {
    // Retries have their own labeled jumps. Variant-only edges retain separate scope.
    if (source === 'retry') continue
    const targets = outgoing.get(from) ?? []
    targets.push({ to, variant: source === 'variant' })
    outgoing.set(from, targets)
  }
  const menuParents = new Map<string, string>()
  const ownedMenus = new Map<string, SteamMenu[]>()
  for (const menu of table.menus) {
    if (index.get(menu.parentId)?.sectionId !== sectionId || !menuHasVisibleDetails(menu)) continue
    if (menu.role === 'live-choice') {
      for (const choice of menu.choices) if (choice.nodeId) menuParents.set(choice.nodeId, menu.parentId)
    }
    const list = ownedMenus.get(menu.parentId) ?? []
    list.push(menu)
    ownedMenus.set(menu.parentId, list)
  }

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
      if (node.includesSkipped) qualifiers.set(node.id, m.ui_includes_skipped({}, locale))
      else if (node.skippedOnly || node.routeBadges.some(b => b.effect === 'untrigger')) {
        qualifiers.set(node.id, m.ui_badge_untrigger_desc({}, locale))
      }
      if (peers.length < 2 || qualifiers.has(node.id)) continue
      let context = menuParents.get(node.id)
      if (node.kind === 'condition') {
        // Compare the destinations beyond the answers, which can themselves
        // have identical labels when the same past choice is checked twice.
        const destinations = (id: string) => (outgoing.get(id) ?? [])
          .flatMap(branch => outgoing.get(branch.to) ?? [])
          .map(edge => edge.to)
        const others = new Set(peers.filter(p => p !== node).flatMap(p => destinations(p.id)))
        context = destinations(node.id).find(id => !others.has(id))
      }
      // A compound title is masked by its owner. Never embed a protected
      // second title in that string.
      if (context && !isSpoilerMaskedTitle(context, true)) {
        const label = index.get(context)?.text
        if (label) qualifiers.set(node.id, label)
      }
    }
  }
  function qualify(id: string, title: string) {
    const context = qualifiers.get(id)
    return context ? title + ' · ' + context : title
  }

  function nodeLink(target: { sectionId: string; nodeId: string }, text?: string): ChapterPart {
    return {
      nodeId: target.nodeId,
      text: text ?? qualify(target.nodeId, index.get(target.nodeId)?.text ?? target.nodeId),
      href: canonicalUrl(lang, chapterPath(target.sectionId)) + '#' + encodeURIComponent(target.nodeId),
    }
  }
  function localLink(nodeId: string, text?: string): ChapterPart {
    return nodeLink({ sectionId, nodeId }, text)
  }
  function commentParts(segments: CommentSelectSegment[]): ChapterPart[] {
    const sections = new Map<string, Set<string>>()
    for (const segment of segments) {
      if (segment.kind !== 'ref' || segment.ref.kind !== 'node') continue
      const ids = sections.get(segment.text) ?? new Set<string>()
      sections.set(segment.text, ids.add(segment.ref.sectionId))
    }
    return segments.map(segment => {
      if (segment.kind !== 'ref') return { text: segment.text }
      if (segment.ref.kind === 'node') {
        const label = sections.get(segment.text)!.size > 1
          ? sectionTitle(lang, segment.ref.sectionId) + ' · ' + segment.text : segment.text
        return nodeLink(segment.ref, label)
      }
      const target = routeEntry(segment.ref.routeId)
      return {
        text: segment.text,
        href: target ? canonicalUrl(lang, chapterPath(target)) : undefined,
      }
    })
  }
  function makeMenu(menu: SteamMenu, label: string): ChapterGroup[] {
    const choices = [...menu.choices].sort((a, b) => a.index - b.index).map(choice => {
      const target = choice.nodeId ? index.get(choice.nodeId) : undefined
      const parts = target && choice.nodeId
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
    const active = menu.variants?.find(variant => variant.active)
    if (active) label += ' · ' + active.partner + ' · ' + m.ui_variant_active({}, locale)
    const groups: ChapterGroup[] = [{ label, note: [menu.prompt, menu.note].filter(Boolean).join('\n') || undefined, ordered: true, items: choices }]
    if (menu.variants?.length) {
      groups.push({
        label: m.ui_variants_title({}, locale),
        items: [
          item(menu.variantNote ?? m.ui_variant_reference({}, locale)),
          ...menu.variants.filter(variant => !variant.active).map(variant => ({
            parts: plain(variant.partner),
            groups: [{
              label: '',
              ordered: true,
              items: [...variant.choices].sort((a, b) => a.index - b.index).map(choice => ({
                parts: choice.nodeId ? [localLink(choice.nodeId, choice.text)] : plain(choice.text),
              })),
            }],
          })),
        ],
      })
    }
    return groups
  }
  function events(group: Pick<NonNullable<GraphNode['comment']>, 'events' | 'eventNote' | 'eventNoteSegments'>): ChapterItem[] {
    const marks = (manifest.assets?.eventMarks ?? []).filter((_, i) => group.events[i])
    const items = marks.map(mark => item(coreValue(lang, 'event.' + mark + '.label', mark)))
    if (group.eventNote) items.push({ parts: group.eventNoteSegments ? commentParts(group.eventNoteSegments) : plain(group.eventNote) })
    return items
  }

  function groupsFor(node: GraphNode): ChapterGroup[] {
    const groups: ChapterGroup[] = []
    const covered = new Set<string>()
    const menus = deduplicateVisibleMenus(ownedMenus.get(node.id) ?? [])
    for (const historical of [false, true]) {
      const label = historical ? m.ui_historical_menu_title : m.ui_game_menu_title
      const alternatives = menus.filter(menu => (menu.role !== 'live-choice') === historical)
      alternatives.forEach((menu, i) => {
        const suffix = alternatives.length > 1
          ? ' · ' + m.ui_alternative({ n: i + 1, total: alternatives.length }, locale) : ''
        groups.push(...makeMenu(menu, label({}, locale) + suffix))
        for (const choice of [...menu.choices, ...(menu.variants ?? []).flatMap(v => v.choices)]) {
          if (choice.nodeId) covered.add(choice.nodeId)
        }
      })
    }
    if (node.choiceRef) {
      groups.push({ label: m.ui_condition_source({}, locale), items: [{ parts: [nodeLink(node.choiceRef)] }] })
    }
    if (node.conditionRef && node.conditionRef.nodeId !== node.choiceRef?.nodeId) {
      const id = node.conditionRef.nodeId
      const sourceLabel = getEndingMeta(id, lang) ? m.ui_source_ending
        : node.conditionSourceIsChoice ? m.ui_condition_source : m.ui_source_event
      groups.push({ label: sourceLabel({}, locale), kind: 'source', items: [{ parts: [nodeLink(node.conditionRef)] }] })
    }
    const returnLabels = table.nodes[node.id]?.returnLabels
    const branches: ChapterItem[] = (outgoing.get(node.id) ?? []).filter(({ to }) => !covered.has(to))
      .map(({ to, variant }) => ({
        parts: returnLabels ? [{ text: returnLabels[1] + ' · ' }, localLink(to)] : variant
          ? [{ text: m.ui_chapter_variant_branch({}, locale) + ' · ' }, localLink(to)]
          : [localLink(to)],
      }))
    // A reduced follow-up menu is a different VM instruction. Link its guide
    // card without asserting a jump back to the original Steam instruction.
    const returns = node.jumps.filter(jump => jump.kind === 'menuReturn').map(jump => jump.target)
    if (node.returnsToReducedMenu) {
      const parent = menuParents.get(node.id)
      if (!parent) throw new Error('Missing parent menu for ' + node.id)
      returns.push({ sectionId, nodeId: parent })
    }
    for (const target of returns) {
      if (returnLabels) branches.unshift({ parts: [{ text: returnLabels[0] + ' · ' }, nodeLink(target)] })
      else branches.push({ parts: [{ text: m.ui_chapter_return({}, locale) + ' · ' }, nodeLink(target)] })
    }
    if (branches.length) groups.push({ label: m.ui_chapter_branches({}, locale), items: branches })
    const jumps = node.jumps.filter(jump => jump.kind !== 'menuReturn' && sectionExists(jump.target.sectionId))
    if (jumps.length) {
      const labels = {
        retry: m.ui_chapter_retry,
        menuReturn: m.ui_chapter_return,
        transition: m.ui_chapter_transition,
      }
      groups.push({
        label: m.ui_chapter_jumps({}, locale),
        items: jumps.map(jump => ({
          parts: [{ text: labels[jump.kind]({}, locale) + ' · ' }, nodeLink(jump.target)],
        })),
      })
    }

    const badgeLabels = { enter: m.ui_badge_enter_desc, exit: m.ui_badge_exit_desc, untrigger: m.ui_badge_untrigger_desc }
    const routes = node.routeBadges.filter(badge => badge.key !== 'not-triggered')
    if (routes.length) {
      groups.push({
        label: m.ui_routes({}, locale),
        items: routes.map(badge => {
          const label = badgeLabels[badge.effect]
          const parts: ChapterPart[] = [{ text: badge.label, badgeKey: badge.key }]
          if (label) parts.push({ text: ' · ' + label({}, locale) })
          return { parts }
        }),
      })
    }
    for (const optionGroup of attribution.pathGroupsByParent.get(node.id) ?? []) {
      const choices = optionGroup.choices.map(choice => ({
        parts: choice.ref ? [nodeLink(choice.ref, choice.text)] : plain(choice.text),
      }))
      groups.push({
        label: m.ui_choice_path({}, locale),
        ordered: true,
        items: choices,
      })
      const affected = events(optionGroup)
      if (affected.length) groups.push({ label: m.ui_affected_events({}, locale), items: affected })
    }
    const affected = (attribution.attributedGroupsByNode.get(node.id) ?? [])
      .flatMap(events)
    if (node.comment && !node.comment.optionGroups.length) {
      affected.push(...events(node.comment))
    }
    if (affected.length) groups.push({ label: m.ui_affected_events({}, locale), items: affected })
    const refs = table.nodes[node.id]?.menuRefs
    if (refs?.length) {
      const referenced = table.menus.filter(menu => menu.role === 'live-choice' && refs.includes(menu.scriptMenuId))
      for (const menu of deduplicateVisibleMenus(referenced)) groups.push(...makeMenu(menu, m.ui_referenced_menu_title({}, locale)))
    }
    return groups.filter(group => group.items.length > 0)
  }

  return {
    lang,
    sectionId,
    title: section.title,
    route: routeLabel(lang, section.route),
    source: canonicalUrl(lang, chapterPath(sectionId)),
    markdown: localizedPath(lang, markdownPath(sectionId)),
    nodes: reading.map(node => {
      const c = node.comment
      const notes = [...(node.asideNotes ?? []), c?.summary].filter((text): text is string => !!text).map(plain)
      const groups = groupsFor(node)
      const rules = { require: m.ui_require, exclude: m.ui_exclude, case: m.ui_case, checklist: m.ui_checklist, outcome: m.ui_outcome }
      for (const rule of node.formulaRules ?? c?.rules ?? []) {
        const parts = commentParts(rule.segments)
        if (rule.date) parts.unshift({ text: rule.date + ' · ' })
        const last = groups.at(-1)
        if (last?.kind === rule.kind) last.items.push({ parts })
        else groups.push({ kind: rule.kind, label: rules[rule.kind]({}, locale), items: [{ parts }] })
      }
      if (c?.selectSegments.length) groups.push({
        kind: 'select', label: m.ui_choice_hint({}, locale), items: [{ parts: commentParts(c.selectSegments) }],
      })
      if (c?.caution) groups.push({
        kind: 'caution', label: m.ui_caution({}, locale),
        items: [{ parts: c.cautionSegments ? commentParts(c.cautionSegments) : plain(c.caution) }],
      })
      const scriptNote = table.nodes[node.id]?.scriptNote
      if (scriptNote) groups.push({ kind: 'scriptNote', label: m.ui_script_note({}, locale), items: [item(scriptNote)] })
      const kind = node.jumps.some(jump => jump.kind === 'menuReturn') ? m.ui_chapter_return({}, locale)
        : kindLabel(lang, kindById.get(node.id)!)
      return { id: node.id, title: qualify(node.id, node.text), kind, notes, groups }
    }),
  }
}
