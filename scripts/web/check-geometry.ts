#!/usr/bin/env node
// Automatic layout regression checks over the canonical guide sections.
//
//   node scripts/web/check-geometry.ts
//
// Verifies, for every section and every supported language:
//   - every canonical card and flow edge is placed with finite coordinates
//   - no card overlaps another card and no edge crosses an unrelated card
//   - unrelated edge segments never merge into one visual line
//   - no paths sharing a source or target cross
//   - live menu choices follow the Steam choice.index order
//   - cards keep a symmetric 16px canvas inset on both sides
//
// Exits non-zero with a bounded list of failures.
import { buildOptionAttribution } from '@clannad/core/option-events'
import { auditGeometry } from './geometry.ts'
import { generatePlanner } from '../planner/generate-planner.ts'
import { cardSlots } from '../../packages/web/src/card-slots.ts'
import { boundMenus, isDrawnEdge } from '@clannad/core/menu-table'
import fs from 'node:fs'
import path from 'node:path'
import { computeLayout, contractHiddenNodes, measureCardHeight } from '../../packages/web/src/layout.ts'
import type { CardContent, LayoutResult, PlacedNode, SlotBounds } from '../../packages/web/src/layout.ts'
import type { GraphNode, Section } from '@clannad/core/types'
import { loadGuide } from '../planner/guide-loader.ts'
import { liveChoiceNodes, localizeSection, routeTextResolver } from '../../packages/web/src/localize-guide.ts'
import { deriveSkillAsideKeys } from '@clannad/core/condition-formula'

const ROOT = process.cwd()
const LANGS = ['zh', 'en', 'ja'] as const
const problems: Array<{ section: string; lang: string; kind: string; detail: string }> = []
const fail = (section: string, lang: string, kind: string, detail: string): number =>
  problems.push({ section, lang, kind, detail })
const readJson = <T = unknown>(file: string): T => JSON.parse(fs.readFileSync(path.join(ROOT, file), 'utf8')) as T

interface MenuOrder {
  parentId: string
  choices: Array<{ nodeId: string; index: number }>
}

const guide = loadGuide()
const { manifest, sections, menuTable, chunkValues, buildNodeIndex } = guide

// Live menus: the canonical card array is emitted in Steam choice order. The
// verifier independently checks the rendered x positions against that order.
const menuOrders: MenuOrder[] = []
for (const menu of boundMenus(menuTable)) {
  if (menu.role !== 'live-choice') continue
  const choices = (menu.choices ?? [])
    .filter((choice) => choice.nodeId && typeof choice.index === 'number')
    .map((choice) => ({ nodeId: choice.nodeId as string, index: choice.index as number }))
  if (choices.length >= 2) menuOrders.push({ parentId: menu.parentId, choices })
}

let menuChecks = 0
let menuPairs = 0

function verifyMenuOrder(label: string, lang: string, layout: LayoutResult): void {
  for (const menu of menuOrders) {
    if (!layout.nodes[menu.parentId]) continue
    if (menu.choices.some((choice) => !layout.nodes[choice.nodeId])) {
      fail(label, lang, 'menu-order', menu.parentId + ' has a missing choice card')
      continue
    }
    menuChecks += 1
    const sorted = [...menu.choices].sort((a, b) => a.index - b.index)
    for (let index = 1; index < sorted.length; index += 1) {
      menuPairs += 1
      const previous = layout.nodes[sorted[index - 1].nodeId]
      const current = layout.nodes[sorted[index].nodeId]
      if (current.x <= previous.x) {
        fail(
          label,
          lang,
          'menu-order',
          `${menu.parentId}: ${sorted[index].nodeId} (index ${sorted[index].index}) is not strictly right of ${sorted[index - 1].nodeId} (index ${sorted[index - 1].index})`,
        )
      }
    }
  }
}

const crossings: Record<string, number> = {}

function verify(
  label: string,
  lang: string,
  section: Section,
  layout: LayoutResult,
  contentOf: (node: GraphNode) => CardContent,
): void {
  const nodeIds = new Set(section.nodes.map((node) => node.id))
  const placed = Object.keys(layout.nodes)
  if (placed.length !== nodeIds.size) fail(label, lang, 'nodes', `expected ${nodeIds.size}, placed ${placed.length}`)
  for (const id of nodeIds) if (!layout.nodes[id]) fail(label, lang, 'nodes', `missing card ${id}`)

  const measured = []
  for (const [id, card] of Object.entries(layout.nodes)) {
    const finiteKeys = ['x', 'y', 'width', 'height'] as const
    for (const key of finiteKeys) {
      if (!Number.isFinite(card[key])) fail(label, lang, 'finite', `${id}.${key} is not finite`)
    }
    if (card.x < -0.5 || card.y < -0.5) fail(label, lang, 'bounds', `${id} is outside the canvas`)
    if (card.x + card.width > layout.width + 0.5) fail(label, lang, 'bounds', `${id} exceeds canvas width`)
    if (card.y + card.height > layout.height + 0.5) fail(label, lang, 'bounds', `${id} exceeds canvas height`)
    const node = section.nodes.find((entry) => entry.id === id)
    if (!node) continue
    const slots: SlotBounds[] = []
    const expected = measureCardHeight(contentOf(node), { width: card.width, slots })
    measured.push({ ...card, slots })
    if (Math.abs(expected - card.height) > 0.01)
      fail(label, lang, 'height', `${id} height ${card.height} != measured ${expected}`)
  }

  const cards = Object.values(layout.nodes)
  const audit = auditGeometry(section.sectionId, measured, layout.edges)
  crossings[lang] = (crossings[lang] ?? 0) + audit.crossings
  for (const issue of audit.issues) fail(label, lang, issue.kind, issue.detail)

  const drawn = section.edges.filter(isDrawnEdge)
  const routedFlow = layout.edges.filter((edge) => edge.kind === 'flow')
  if (routedFlow.length !== drawn.length)
    fail(label, lang, 'edges', `expected ${drawn.length} flow edges, routed ${routedFlow.length}`)
  const routedById = new Map(routedFlow.map((edge) => [edge.id, edge]))

  for (const edge of drawn) {
    const route = routedById.get(edge.id)
    if (!route) {
      fail(label, lang, 'edges', `missing route ${edge.id}`)
      continue
    }
    if (route.from !== edge.from || route.to !== edge.to) fail(label, lang, 'endpoint', edge.id)
  }

  verifyMenuOrder(label, lang, layout)

  // Root ranking: independent roots in one component are bottom-aligned by
  // their branch height. This prevents a second root from running as a
  // full-height parallel rail beside the main spine.
  const components = new Map<number, PlacedNode[]>()
  for (const card of cards) {
    const list = components.get(card.component) ?? []
    list.push(card)
    components.set(card.component, list)
  }
  for (const list of components.values()) {
    const ids = new Set(list.map((card) => card.id))
    const children = new Map<string, string[]>([...ids].map((id) => [id, [] as string[]]))
    const parents = new Map<string, string[]>([...ids].map((id) => [id, [] as string[]]))
    for (const edge of drawn) {
      if (!ids.has(edge.from) || !ids.has(edge.to)) continue
      children.get(edge.from)?.push(edge.to)
      parents.get(edge.to)?.push(edge.from)
    }
    const height = new Map<string, number>()
    const branchHeight = (id: string): number => {
      const cached = height.get(id)
      if (cached != null) return cached
      const next = children.get(id) ?? []
      const value = next.length ? 1 + Math.max(...next.map(branchHeight)) : 0
      height.set(id, value)
      return value
    }
    const maxLayer = Math.max(...list.map((card) => card.layer))
    for (const card of list) {
      if ((parents.get(card.id) ?? []).length) continue
      const expected = maxLayer - branchHeight(card.id)
      if (card.layer !== expected)
        fail(
          label,
          lang,
          'root-rank',
          `${card.id} at layer ${card.layer}, expected ${expected} (bottom-aligned branch height ${branchHeight(card.id)}, max ${maxLayer})`,
        )
    }
  }

  // Symmetric 16px canvas inset: cards and displaced rails share the same
  // margin, so the canvas can be centred without per-section padding tweaks.
  let minX = Infinity
  let maxX = -Infinity
  for (const card of cards) {
    minX = Math.min(minX, card.x)
    maxX = Math.max(maxX, card.x + card.width)
  }
  for (const route of layout.edges) {
    for (const point of route.points) {
      minX = Math.min(minX, point.x)
      maxX = Math.max(maxX, point.x)
    }
  }
  if (Number.isFinite(minX)) {
    if (Math.abs(minX - 16) > 0.5) fail(label, lang, 'margin', `left inset ${minX} != 16`)
    // The outer canvas width is rounded up to whole pixels, so the right inset
    // may be up to one pixel larger than the exact 16px composition margin.
    if (layout.width - maxX < 15.99 || layout.width - maxX > 17.01)
      fail(label, lang, 'margin', `right inset ${layout.width - maxX} is not 16px`)
  }
}

const choices = liveChoiceNodes(menuTable)
// Match jumpTargetTitle: single-chapter routes use the route label.
const targetKeys = new Map(
  manifest.routes.flatMap((route) =>
    route.sections.map(
      ({ sectionId }) =>
        [
          sectionId,
          route.sections.length === 1 ? 'route.' + route.id + '.label' : 'section.' + sectionId + '.title',
        ] as const,
    ),
  ),
)

type MessageEntry = string | ReadonlyArray<{ match?: Record<string, string> }>

function formatCountMessage(entry: MessageEntry | undefined, count: number): string {
  const template =
    typeof entry === 'string'
      ? entry
      : (entry?.find((variant) => variant.match)?.match?.[count === 1 ? 'countPlural=one' : 'countPlural=other'] ??
        entry?.find((variant) => variant.match)?.match?.['countPlural=other'] ??
        '')
  return template.replace('{count}', String(count))
}

function cardContent(
  section: Section,
  values: Record<string, MessageEntry>,
  hints: boolean,
  lang: (typeof LANGS)[number],
): (node: GraphNode) => CardContent {
  const attribution = buildOptionAttribution(section, manifest.assets?.eventMarks ?? [])
  const text = (key: string): string | undefined => {
    const value = values[key]
    return typeof value === 'string' ? value : undefined
  }
  const targetTitle = (id: string) => text(targetKeys.get(id)!) ?? id
  return (node) =>
    cardSlots(section, node, attribution, {
      save: hints && saveMenus.has(node.id),
      ui: (key) => text(key) ?? '',
      event: (mark) => text('event.' + mark + '.label') ?? mark,
      count: (count) => formatCountMessage(values.ui_event_count, count),
      sectionTitle: targetTitle,
      lang,
    })
}

const { savePoints } = generatePlanner(guide)
const saveMenus = new Set(savePoints.map((point) => point.menu))
const saveSections = new Set(savePoints.map((point) => point.section))
const ids = [...sections.keys()]
const timings: number[] = []
const derivedAsides = deriveSkillAsideKeys(sections.values(), guide.menuTable)
for (const lang of LANGS) {
  const core = chunkValues(lang, 'core')
  const index = buildNodeIndex(lang)
  const context = {
    choices,
    derivedAsides,
    core,
    nodeIndex: new Map(Object.entries(index)),
    routeText: routeTextResolver(core),
  }
  const messages = readJson<Record<string, MessageEntry>>(
    'packages/web/messages/' + (lang === 'zh' ? 'zh-CN' : lang) + '.json',
  )
  for (const sectionId of ids) {
    const neutral = sections.get(sectionId)!
    const values = chunkValues(lang, 'sections/' + sectionId)
    const section = localizeSection(neutral, values, context)
    for (const hints of saveSections.has(sectionId) || process.env.SAVE_HINTS === '1' ? [false, true] : [false]) {
      const mode = hints ? lang + '+save' : lang
      const contentOf = cardContent(section, { ...core, ...messages }, hints, lang)
      const label = sectionId + ' [' + mode + ']'
      const started = performance.now()
      let layout
      try {
        layout = computeLayout(section, { contentOf })
      } catch (error) {
        fail(sectionId, mode, 'crash', String(error))
        continue
      }
      timings.push(performance.now() - started)
      verify(label, mode, contractHiddenNodes(section), layout, contentOf)
    }
  }
}

const times = timings.sort((a, b) => a - b)
const pct = (q: number): number => times[Math.min(times.length - 1, Math.floor(times.length * q))] ?? 0
const summary = {
  crossings,
  sections: ids.length,
  saveSections: saveSections.size,
  languages: LANGS,
  runs: timings.length,
  problems: problems.length,
  byKind: problems.reduce<Record<string, number>>((map, problem) => {
    map[problem.kind] = (map[problem.kind] ?? 0) + 1
    return map
  }, {}),
  menuChecks,
  menuPairs,
  firstProblems: problems.slice(0, 40),
  timing: {
    min: Number((times[0] ?? 0).toFixed(3)),
    median: Number(pct(0.5).toFixed(3)),
    p95: Number(pct(0.95).toFixed(3)),
    max: Number((times.at(-1) ?? 0).toFixed(3)),
  },
}
console.log(JSON.stringify(summary, null, 2))
if (problems.length) process.exitCode = 1
