// Automatic layout regression checks over the canonical guide sections.
//
// Verifies, for every section and every supported language:
//   - every canonical card and flow edge is placed with finite coordinates
//   - no card overlaps another card and no edge crosses an unrelated card
//   - unrelated edge segments never merge into one visual line
//   - no paths sharing a source or target cross
//   - live menu choices follow the Steam choice.index order
//   - component roots are bottom-aligned by branch height
//   - cards keep a symmetric 16px canvas inset on both sides
import { buildOptionAttribution } from '@clannad/core/option-events'
import { boundMenus, isDrawnEdge } from '@clannad/core/menu-table'
import type { GraphNode, Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import { describe, test } from 'vitest'
import { cardSlots } from '../../packages/web/src/card-slots.ts'
import { computeLayout, contractHiddenNodes, measureCardHeight } from '../../packages/web/src/layout.ts'
import type { CardContent, LayoutResult, PlacedNode, SlotBounds } from '../../packages/web/src/layout.ts'
import { liveChoiceNodes, localizeSection, routeTextResolver } from '../../packages/web/src/localize-guide.ts'
import { deriveSkillAsideKeys } from '@clannad/core/condition-formula'
import { loadGuide } from '../planner/guide-loader.ts'
import { auditGeometry } from '../web/geometry.ts'
import { data as planner } from './planner-snapshot.ts'

const ROOT = process.cwd()
const LANGS = ['zh', 'en', 'ja'] as const
type Lang = (typeof LANGS)[number]
type MessageEntry = string | ReadonlyArray<{ match?: Record<string, string> }>

interface GeometryProblem {
  kind: string
  detail: string
}

interface MenuOrder {
  parentId: string
  choices: Array<{ nodeId: string; index: number }>
}

const readJson = <T = unknown>(file: string): T => JSON.parse(fs.readFileSync(path.join(ROOT, file), 'utf8')) as T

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

const saveMenus = new Set(planner.savePoints.map((point) => point.menu))
const saveSections = new Set(planner.savePoints.map((point) => point.section))
const sectionIds = [...sections.keys()]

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
  attribution: ReturnType<typeof buildOptionAttribution>,
  values: Record<string, MessageEntry>,
  hints: boolean,
  lang: Lang,
): (node: GraphNode) => CardContent {
  const text = (key: string): string | undefined => {
    const value = values[key]
    return typeof value === 'string' ? value : undefined
  }
  const targetTitle = (id: string) => text(targetKeys.get(id)!) ?? id
  return (node) =>
    cardSlots(section, node, attribution, {
      save: hints && saveMenus.has(node.id) ? 'save' : undefined,
      ui: (key) => text(key) ?? '',
      event: (mark) => text('event.' + mark + '.label') ?? mark,
      count: (count) => formatCountMessage(values.ui_event_count, count),
      sectionTitle: targetTitle,
      lang,
    })
}

function verifyMenuOrder(layout: LayoutResult, fail: (kind: string, detail: string) => void): void {
  for (const menu of menuOrders) {
    if (!layout.nodes[menu.parentId]) continue
    if (menu.choices.some((choice) => !layout.nodes[choice.nodeId])) {
      fail('menu-order', menu.parentId + ' has a missing choice card')
      continue
    }
    const sorted = [...menu.choices].sort((a, b) => a.index - b.index)
    for (let index = 1; index < sorted.length; index += 1) {
      const previous = layout.nodes[sorted[index - 1].nodeId]
      const current = layout.nodes[sorted[index].nodeId]
      if (current.x <= previous.x) {
        fail(
          'menu-order',
          `${menu.parentId}: ${sorted[index].nodeId} (index ${sorted[index].index}) is not strictly right of ${sorted[index - 1].nodeId} (index ${sorted[index - 1].index})`,
        )
      }
    }
  }
}

function verifyLayout(
  section: Section,
  layout: LayoutResult,
  contentOf: (node: GraphNode) => CardContent,
): GeometryProblem[] {
  const problems: GeometryProblem[] = []
  const fail = (kind: string, detail: string): void => {
    problems.push({ kind, detail })
  }

  const nodeIds = new Set(section.nodes.map((node) => node.id))
  const placed = Object.keys(layout.nodes)
  if (placed.length !== nodeIds.size) fail('nodes', `expected ${nodeIds.size}, placed ${placed.length}`)
  for (const id of nodeIds) if (!layout.nodes[id]) fail('nodes', `missing card ${id}`)

  const measured = []
  for (const [id, card] of Object.entries(layout.nodes)) {
    const finiteKeys = ['x', 'y', 'width', 'height'] as const
    for (const key of finiteKeys) {
      if (!Number.isFinite(card[key])) fail('finite', `${id}.${key} is not finite`)
    }
    if (card.x < -0.5 || card.y < -0.5) fail('bounds', `${id} is outside the canvas`)
    if (card.x + card.width > layout.width + 0.5) fail('bounds', `${id} exceeds canvas width`)
    if (card.y + card.height > layout.height + 0.5) fail('bounds', `${id} exceeds canvas height`)
    const node = section.nodes.find((entry) => entry.id === id)
    if (!node) continue
    const slots: SlotBounds[] = []
    const expected = measureCardHeight(contentOf(node), { width: card.width, slots })
    measured.push({ ...card, slots })
    if (Math.abs(expected - card.height) > 0.01) fail('height', `${id} height ${card.height} != measured ${expected}`)
  }

  const cards = Object.values(layout.nodes)
  const audit = auditGeometry(section.sectionId, measured, layout.edges)
  for (const issue of audit.issues) fail(issue.kind, issue.detail)

  const drawn = section.edges.filter(isDrawnEdge)
  const routedFlow = layout.edges.filter((edge) => edge.kind === 'flow')
  if (routedFlow.length !== drawn.length)
    fail('edges', `expected ${drawn.length} flow edges, routed ${routedFlow.length}`)
  const routedById = new Map(routedFlow.map((edge) => [edge.id, edge]))

  for (const edge of drawn) {
    const route = routedById.get(edge.id)
    if (!route) {
      fail('edges', `missing route ${edge.id}`)
      continue
    }
    if (route.from !== edge.from || route.to !== edge.to) fail('endpoint', edge.id)
  }

  verifyMenuOrder(layout, fail)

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
    if (Math.abs(minX - 16) > 0.5) fail('margin', `left inset ${minX} != 16`)
    // The outer canvas width is rounded up to whole pixels, so the right inset
    // may be up to one pixel larger than the exact 16px composition margin.
    if (layout.width - maxX < 15.99 || layout.width - maxX > 17.01)
      fail('margin', `right inset ${layout.width - maxX} is not 16px`)
  }

  return problems
}

const derivedAsides = deriveSkillAsideKeys(sections.values(), menuTable)
const eventMarks = manifest.assets?.eventMarks ?? []

const langContexts = Object.fromEntries(
  LANGS.map((lang) => {
    const core = chunkValues(lang, 'core')
    const index = buildNodeIndex(lang)
    const context = {
      choices,
      derivedAsides,
      core,
      nodeIndex: new Map(Object.entries(index)),
      routeText: routeTextResolver(core),
      eventMarks: manifest.assets?.eventMarks,
    }
    const messages = readJson<Record<string, MessageEntry>>(
      'packages/web/messages/' + (lang === 'zh' ? 'zh-CN' : lang) + '.json',
    )
    return [lang, { core, context, messages }]
  }),
) as Record<
  Lang,
  {
    core: Record<string, string>
    context: {
      choices: ReturnType<typeof liveChoiceNodes>
      derivedAsides: ReturnType<typeof deriveSkillAsideKeys>
      core: Record<string, string>
      nodeIndex: Map<string, ReturnType<typeof buildNodeIndex>[string]>
      routeText: ReturnType<typeof routeTextResolver>
      eventMarks?: readonly string[]
    }
    messages: Record<string, MessageEntry>
  }
>

const preparedSections = new Map<
  string,
  {
    section: Section
    contracted: Section
    attribution: ReturnType<typeof buildOptionAttribution>
  }
>()

function getPreparedSection(lang: Lang, sectionId: string) {
  const key = `${lang}:${sectionId}`
  let entry = preparedSections.get(key)
  if (!entry) {
    const neutral = sections.get(sectionId)!
    const values = chunkValues(lang, 'sections/' + sectionId)
    const section = localizeSection(neutral, values, langContexts[lang].context)
    entry = {
      section,
      contracted: contractHiddenNodes(section),
      attribution: buildOptionAttribution(section, eventMarks),
    }
    preparedSections.set(key, entry)
  }
  return entry
}

describe('canonical section geometry', () => {
  for (const lang of LANGS) {
    const { core, messages } = langContexts[lang]
    const allValues: Record<string, MessageEntry> = { ...core, ...messages }
    for (const sectionId of sectionIds) {
      const hintModes = saveSections.has(sectionId) || process.env.SAVE_HINTS === '1' ? [false, true] : [false]
      for (const hints of hintModes) {
        const mode = hints ? lang + '+save' : lang
        test(`${sectionId} [${mode}]`, () => {
          const { section, contracted, attribution } = getPreparedSection(lang, sectionId)
          const contentOf = cardContent(section, attribution, allValues, hints, lang)
          const layout = computeLayout(section, { contentOf })
          const problems = verifyLayout(contracted, layout, contentOf)
          assert.equal(
            problems.length,
            0,
            `${sectionId} [${mode}] has ${problems.length} geometry failure(s):\n` +
              problems.map((problem) => `  - [${problem.kind}] ${problem.detail}`).join('\n'),
          )
        })
      }
    }
  }
})
