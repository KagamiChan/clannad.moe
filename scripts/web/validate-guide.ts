// Reusable canonical V2 data validation domains.
// Shared between scripts/web/validate.ts (CLI / mutation runner) and
// scripts/test/guide-canonical-validation.test.ts (Vitest).
import { checkSkipCauses } from './validate-skip-causes.ts'
import { boundMenus, choiceParents } from '@clannad/core/menu-table'
import { findRouteCommit, isDisplayableFormula } from '@clannad/core/condition-formula'
import fs from 'node:fs'
import path from 'node:path'
import { CANONICAL, languages as LANGS, type loadGuide } from '../planner/guide-loader.ts'
import type { PlannerGraph } from '@clannad/core/planner-types'
import type { Manifest, NeutralComment, NeutralNode } from '@clannad/core/types'
import {
  checkUiMessages,
  validateUi,
  matchesMenuTitle,
  checkRouteTitleFormat,
  checkCommentTemplates,
  checkTemplatePlaceholders,
  checkGuideNoteTemplate,
  checkAsideTemplates,
  type UiSourceScan,
} from './validate-ui.ts'
import {
  LEGACY_COMMENT_RULES_ALLOWLIST,
  validCommentTarget,
  checkConditionFormula,
  checkFormulaRef,
  checkMenuBranch,
  checkRouteRequiredFields,
  checkSectionRouteBadges,
  type Check,
} from '../planner/validate-fields.ts'

export type LoadedGuide = ReturnType<typeof loadGuide>

interface MenuChoice {
  nodeId?: string | null
  serial?: string | null
  index: number
  extra?: boolean
  textId?: string
  outcome?: { textId: string } | null
}

type ValidateManifest = Manifest & {
  steam?: { choices: number; menus: number; choiceOccurrences: number; choiceNodeIds: number }
}

const CANONICAL_IDS = Object.values(CANONICAL).flat()
const CANONICAL_SET = new Set(CANONICAL_IDS)

const TERMINAL_ROUTE_EXITS = ['apr21_0600', 'apr21_0650', 'apr24_0410', 'apr24_0480', 'apr24_0550']
const EXPLICIT_DATE_EDGE = ['nagisa_1850', 'nagisa_1860']

const EXPECTED_DATES: Record<string, string[]> = {
  'public/apr-14': ['4月14日', '4月15日'],
  'public/apr-15': ['4月15日', '4月16日'],
  'public/apr-16': ['4月16日', '4月17日'],
  'public/apr-17': ['4月17日', '4月18日'],
  'public/apr-18': ['4月18日', '4月19日'],
  'public/apr-19': ['4月19日', '4月20日'],
  'public/apr-20': ['4月20日', '4月21日'],
  'public/apr-21': ['4月21日', '4月22日'],
  'public/apr-22': ['4月22日', '4月23日'],
  'public/apr-23': ['4月23日', '4月24日'],
  'public/apr-24': ['4月24日', '4月25日'],
  'public/apr-25': ['4月25日', '4月26日'],
  'public/apr-26': ['4月26日'],
  misae: ['美佐枝线 4月21日'],
  tomoyo: ['智代线 4月25日', '4月26日', '5月2日', '5月3日', '5月4日', '5月5日', '5月6日', '5月11日'],
  yukine: ['有纪宁线 4月24日', '有纪宁线 4月25日'],
  fujibayashi: ['藤林姐妹线 4月25日', '4月26日', '4月28日', '5月1日', '5月3日', '5月4日', '5月5日', '5月7日'],
  kappei: ['胜平线 4月25日', '胜平'],
  sunohara: ['春原兄妹线 4月24日', '芽衣'],
  kotomi: [
    '琴美线 4月20日',
    '4月21日',
    '4月23日',
    '4月25日',
    '4月29日',
    '4月30日',
    '5月3日',
    '5月4日',
    '5月5日',
    '5月8日',
    '庭院',
  ],
  fuuko: [
    '风子线 4月26日',
    '4月27日',
    '4月28日',
    '4月29日',
    '4月30日',
    '5月2日',
    '5月3日',
    '5月11日',
    '风子',
    '风子 · 回顾此前的选择',
  ],
  nagisa: [
    '渚线 4月26日',
    '4月27日',
    '4月28日',
    '4月29日',
    '4月30日',
    '5月1日',
    '5月2日',
    '5月5日',
    '5月6日',
    '5月10日',
    '5月11日',
  ],
  gunfight: ['枪战游戏 / 业余棒球线 4月25日', '4月26日', '4月27日', '4月28日', '4月29日'],
  'after-story': ['渚·后日', '5月5日', '5月6日', '5月9日', '5月12日', '5月13日', '5月16日', '同栖篇', '诞生篇', '汐'],
}

function manualEntryIdsOf(guide: LoadedGuide): Set<string> {
  const { manual } = guide
  return new Set(
    [
      'manual',
      ...manual.contents.map((entry) => entry.id),
      ...manual.legendText.map((entry) => entry.id),
      ...manual.legendComments.map((entry) => entry.id),
      manual.credits?.id,
    ].filter((id): id is string => Boolean(id)),
  )
}

// ---------------------------------------------------------------------------
// Domain 1: Manifest & canonical routes
// ---------------------------------------------------------------------------
export function validateManifestAndRoutes(guide: LoadedGuide, check: Check): void {
  const { sections } = guide
  const manifest: ValidateManifest = guide.manifest

  check(manifest.routes?.length === 12, `expected 12 routes, got ${manifest.routes?.length}`)
  check(sections.size === 24, `expected 24 section files, got ${sections.size}`)
  for (const [route, ids] of Object.entries(CANONICAL)) {
    const entry = manifest.routes?.find((item) => item.id === route)
    check(!!entry, 'missing route ' + route)
    if (!entry) continue
    check(
      JSON.stringify(entry.sections?.map((s) => s.sectionId)) === JSON.stringify(ids),
      `route ${route} section list mismatch`,
    )
    check(entry.labelId && typeof entry.labelId === 'string', 'route labelId missing: ' + route)
    for (const section of entry.sections as unknown as Array<{ titleId?: unknown }>)
      check(
        section.titleId === undefined,
        `route ${route} section keeps titleId; section titles live only in core.json`,
      )
    for (const sectionId of ids) check(sections.has(sectionId), 'missing canonical section ' + sectionId)
  }
  checkRouteRequiredFields(manifest.routes, check)
  for (const id of sections.keys()) check(CANONICAL_SET.has(id), 'unexpected section file ' + id)
}

// ---------------------------------------------------------------------------
// Domain 2: Per-section structure
// ---------------------------------------------------------------------------
export function validateSectionStructure(guide: LoadedGuide, check: Check): void {
  const { sections } = guide
  const manualEntryIds = manualEntryIdsOf(guide)

  for (const [sectionId, section] of sections) {
    check(section.route === sectionId.split('/')[0], 'route/section mismatch ' + sectionId)
    checkSectionRouteBadges(section, check)

    const local = new Map<string, NeutralNode>()
    for (const node of section.nodes) {
      const prefix = sectionId.replace('public/apr-', 'apr').replaceAll('-', '_')
      check(new RegExp(`^${prefix}_[0-9]{4}$`).test(node.id), `invalid node id ${node.id}`)
      local.set(node.id, node)
      if (node.kind === 'quit')
        check(!section.edges.some((edge) => edge.from === node.id), `ending has outgoing edges: ${node.id}`)
    }

    // Edges and jumps.
    for (const edge of section.edges) {
      check(edge.id === edge.from + '--' + edge.to, `invalid edge id ${edge.id}`)
    }
    for (const node of section.nodes) {
      for (const jump of node.jumps) {
        if (jump.target.sectionId === 'manual') {
          check(
            jump.target.nodeId === '' || manualEntryIds.has(jump.target.nodeId),
            `jump to unknown manual entry ${jump.target.nodeId} from ${node.id}`,
          )
          continue
        }
        check(
          (jump.target.sectionId === sectionId
            ? ['retry', 'menuReturn'].includes(jump.kind)
            : jump.kind === 'transition') && jump.internal === (jump.target.sectionId === sectionId),
          `jump kind or scope wrong ${node.id}`,
        )
      }
    }
    for (const jump of section.externalJumps) {
      check(local.has(jump.from), `externalJump from missing node ${jump.from} in ${sectionId}`)
      check(sections.has(jump.target.sectionId), `externalJump target section missing in ${sectionId}`)
    }

    // No structural cycles.
    const children = new Map<string, string[]>()
    for (const node of section.nodes) children.set(node.id, [])
    for (const edge of section.edges) {
      if (edge.source === 'retry') {
        check(
          local
            .get(edge.from)
            ?.jumps.some((j) => j.kind === 'retry' && j.target.sectionId === sectionId && j.target.nodeId === edge.to),
          `retry has no visible return link: ${edge.id}`,
        )
        check(
          section.edges.some((e) => e.from === edge.to && e.to === edge.from),
          `retry does not return to the option's menu: ${edge.id}`,
        )
      } else children.get(edge.from)?.push(edge.to)
    }
    const active = new Set<string>()
    const done = new Set<string>()
    const visit = (id: string): void => {
      if (done.has(id)) return
      if (active.has(id)) {
        check(false, `cycle at ${id} in ${sectionId}`)
        return
      }
      active.add(id)
      for (const child of children.get(id) || []) visit(child)
      active.delete(id)
      done.add(id)
    }
    for (const id of children.keys()) visit(id)

    // Inlined block groups: reachability.
    const boards = new Map(section.subgraphs.map((board) => [board.boardId, board]))
    for (const board of section.subgraphs) {
      check(board.members.length > 0, `subgraph members ${board.boardId}`)
      check(board.entries.length > 0, `subgraph entries ${board.boardId}`)
      check(board.inlined, `subgraph not marked inlined: ${board.boardId}`)
      for (const member of board.members) check(local.has(member), `subgraph member missing ${member}`)
      for (const entry of board.entries) {
        check(board.members.includes(entry), `subgraph entry not a member ${board.boardId}/${entry}`)
      }
      const members = new Set(board.members)
      const reachable = new Set<string>()
      const stack = [...board.entries]
      while (stack.length) {
        const id = stack.pop()
        if (id == null) continue
        if (reachable.has(id)) continue
        if (!members.has(id)) {
          check(false, `subgraph reachability escaped ${board.boardId} at ${id}`)
          continue
        }
        reachable.add(id)
        for (const edge of section.edges) if (edge.from === id && members.has(edge.to)) stack.push(edge.to)
      }
      check(
        reachable.size === members.size,
        `subgraph ${board.boardId} has unreachable members: ${[...members].filter((id) => !reachable.has(id)).join(',')}`,
      )
    }
    for (const node of section.nodes) {
      if (node.boardId)
        check(
          boards.get(node.boardId)?.members.includes(node.id),
          `node ${node.id} has unknown boardId ${node.boardId}`,
        )
    }
  }
}

// ---------------------------------------------------------------------------
// Domain 3: Commentary / aside references, canonical counts, and terminal exits
// ---------------------------------------------------------------------------
export interface ReferenceCounts {
  totalNodes: number
  totalEdges: number
  totalCommentRefs: number
  totalGuideNoteRefs: number
  totalNodeRefs: number
  totalRouteRefs: number
}

export function validateReferencesAndCanonicalCounts(guide: LoadedGuide, check: Check): ReferenceCounts {
  const { sections, nodeIndex } = guide
  const manifest: ValidateManifest = guide.manifest
  const routeIds = new Set(manifest.routes.map((route) => route.id))

  let totalNodes = 0
  let totalEdges = 0
  let totalCommentRefs = 0
  let totalGuideNoteRefs = 0
  let totalNodeRefs = 0
  let totalRouteRefs = 0

  // Commentary token references. Targets are checked only after every section has
  // been indexed, so a token may point forward to a section loaded later.
  // Branch labels are occasionally modelled as `option` nodes in the canonical
  // graph; commentary blue text may point at those labels as well as selections.
  for (const [sectionId, section] of sections) {
    totalNodes += section.nodes.length
    totalEdges += section.edges.length
    for (const node of section.nodes) {
      for (const [label, refs] of [
        ['comment', node.comment?.selectRefs ?? []],
        ['guideNote', node.endingMeta?.guideNoteRefs ?? []],
      ] as const) {
        for (const [index, ref] of refs.entries()) {
          if (label === 'comment') totalCommentRefs++
          else totalGuideNoteRefs++
          if (ref.kind === 'node') {
            totalNodeRefs++
            const target = nodeIndex.get(ref.nodeId)!
            check(validCommentTarget(target.node.kind), `${label} ref cannot target ${target.node.kind} ${ref.nodeId}`)
          } else {
            totalRouteRefs++
            check(
              routeIds.has(ref.routeId),
              `${label} ref unknown route ${ref.routeId} from ${sectionId}/${node.id}[${index}]`,
            )
          }
        }
      }
      for (const [index, ref] of (node.asideRefs ?? []).entries()) {
        if (ref.kind === 'node') {
          const target = nodeIndex.get(ref.nodeId)
          check(
            !!target && target.sectionId === ref.sectionId,
            `aside ref missing target ${ref.sectionId}/${ref.nodeId} from ${sectionId}/${node.id}[${index}]`,
          )
          if (target)
            check(validCommentTarget(target.node.kind), `aside ref cannot target ${target.node.kind} ${ref.nodeId}`)
        } else {
          check(
            routeIds.has(ref.routeId),
            `aside ref unknown route ${ref.routeId} from ${sectionId}/${node.id}[${index}]`,
          )
        }
      }
    }
  }

  check(totalNodes === 1933, `expected 1933 nodes, got ${totalNodes}`)
  check(totalEdges === 2469, `expected 2469 edges, got ${totalEdges}`)
  check(manifest.counts?.sections === 24, 'manifest.counts.sections')
  check(manifest.counts?.nodes === totalNodes, 'manifest.counts.nodes')
  check(manifest.counts?.edges === totalEdges, 'manifest.counts.edges')
  check(manifest.counts?.blocks === undefined || manifest.counts.blocks === 0, 'manifest.counts.blocks')

  // Terminal route exits.
  for (const id of TERMINAL_ROUTE_EXITS) {
    const entry = nodeIndex.get(id)
    check(!!entry, 'terminal route exit missing: ' + id)
    if (!entry) continue
    const section = sections.get(entry.sectionId)
    if (!section) continue
    const out = section.edges.filter((edge) => edge.from === id).length
    check(out === 0, `terminal route exit ${id} has ${out} outgoing edges`)
    const terminal: NeutralNode = entry.node
    check(terminal.kind !== 'block', `terminal route exit ${id} is a block`)
  }

  return { totalNodes, totalEdges, totalCommentRefs, totalGuideNoteRefs, totalNodeRefs, totalRouteRefs }
}

// ---------------------------------------------------------------------------
// Domain 4: Date transitions
// ---------------------------------------------------------------------------
export function validateDateTransitions(guide: LoadedGuide, check: Check): void {
  const { sections, nodeIndex, chunkValues } = guide
  const zhValues = Object.fromEntries(CANONICAL_IDS.map((id) => [id, chunkValues('zh', 'sections/' + id)]))
  for (const [sectionId, section] of sections) {
    const dates = section.nodes.filter((node) => node.kind === 'date')
    const milestones = dates.map((node) => node.id)
    const texts = dates.map((node) => zhValues[sectionId]?.[node.textId])
    check(
      JSON.stringify(texts) === JSON.stringify(EXPECTED_DATES[sectionId]),
      `date sequence for ${sectionId}: expected ${JSON.stringify(EXPECTED_DATES[sectionId])}, got ${JSON.stringify(texts)}`,
    )
    const inDegree = new Map<string, number>()
    const outDegree = new Map<string, number>()
    for (const edge of section.edges) {
      outDegree.set(edge.from, (outDegree.get(edge.from) || 0) + 1)
      inDegree.set(edge.to, (inDegree.get(edge.to) || 0) + 1)
    }
    for (const [index, id] of milestones.entries()) {
      check(!!nodeIndex.get(id), `date milestone node missing ${id}`)
      check(
        (inDegree.get(id) || 0) === (index === 0 ? 0 : inDegree.get(id) || 0),
        `entry date has incoming edges ${id}`,
      )
      if (index > 0) check((inDegree.get(id) || 0) > 0, `date milestone has no incoming path ${id}`)
    }
    // Consecutive milestones must be connected by a forward path.
    const children = new Map<string, string[]>()
    for (const node of section.nodes) children.set(node.id, [])
    for (const edge of section.edges) children.get(edge.from)?.push(edge.to)
    for (let i = 0; i < milestones.length - 1; i++) {
      const from = milestones[i]
      const to = milestones[i + 1]
      const seen = new Set([from])
      const queue = [from]
      while (queue.length) {
        const id = queue.shift()!
        for (const child of children.get(id) || []) {
          if (seen.has(child)) continue
          seen.add(child)
          queue.push(child)
        }
      }
      check(seen.has(to), `no structural path from date ${from} to ${to} in ${sectionId}`)
    }
  }
  const nagisa = sections.get('nagisa')
  check(
    !!nagisa?.edges.find((edge) => edge.from === EXPLICIT_DATE_EDGE[0] && edge.to === EXPLICIT_DATE_EDGE[1]),
    'explicit nagisa date edge (5月6日 → 5月10日) missing',
  )
}

// ---------------------------------------------------------------------------
// Domain 5: Canonical manual jump targets
// ---------------------------------------------------------------------------
export function validateManualJumps(guide: LoadedGuide, check: Check): void {
  const { sections, manual } = guide
  const manualEntryIds = manualEntryIdsOf(guide)

  for (const entry of manual.contents) {
    for (const jump of entry.jumps || []) {
      const target = jump.target
      check(!!target, `manual contents ${entry.id} jump has no target`)
      if (!target) continue
      if (target.sectionId === 'manual') {
        check(
          target.nodeId === '' || manualEntryIds.has(target.nodeId),
          `manual contents ${entry.id} -> unknown manual entry ${target.nodeId}`,
        )
        continue
      }
      const section = sections.get(target.sectionId)
      check(!!section, `manual contents ${entry.id} -> unknown section ${target.sectionId}`)
      check(
        !!section?.nodes.find((node) => node.id === target.nodeId),
        `manual contents ${entry.id} -> missing node ${target.nodeId}`,
      )
    }
  }
}

// ---------------------------------------------------------------------------
// Domain 6: Event marks
// ---------------------------------------------------------------------------
export function validateEventMarks(guide: LoadedGuide, check: Check): void {
  const eventMarks: string[] = guide.manifest.assets?.eventMarks ?? []
  check(eventMarks.length === 8, `expected 8 event marks, got ${eventMarks.length}`)
  check(new Set(eventMarks).size === eventMarks.length, 'event marks must be unique')
}

// ---------------------------------------------------------------------------
// Domain 7: Steam choices, skip causes, achievements, and condition formulas
// ---------------------------------------------------------------------------
export interface SteamValidationStats {
  menuCount: number
  choiceOccurrences: number
  serialCount: number
  choiceNodeCount: number
  coverage: ReturnType<typeof checkSkipCauses>['coverage']
  branches: number
}

export function validateSteamAndPlanner(guide: LoadedGuide, planner: PlannerGraph, check: Check): SteamValidationStats {
  const { sections, nodeIndex, menuTable } = guide
  const manifest: ValidateManifest = guide.manifest
  const routeIds = new Set(manifest.routes.map((route) => route.id))

  let menuCount = 0
  let choiceOccurrences = 0
  const serials = new Set<string>()
  const choiceNodeIds = new Set<string>()
  const menus = boundMenus(menuTable)
  const parents = choiceParents(menuTable)
  const skips = guide.skipCauses
  const { coverage, branches } = checkSkipCauses(skips, sections.values(), planner, check)
  const { achievements } = guide
  for (const a of achievements) {
    if (a.kind === 'target')
      check(
        planner.targets.some((t) => t.id === a.targetId),
        'Missing planner target for ' + a.id,
      )
    if (a.kind === 'prologue') check(nodeIndex.has(a.nodeId), 'Missing prologue node for ' + a.id)
  }
  for (const { sectionId, node } of nodeIndex.values()) {
    if (node.conditionFormula !== undefined) {
      checkConditionFormula(node.conditionFormula, nodeIndex, parents, routeIds, (ok, message) =>
        check(ok, `${node.id}: ${message}`),
      )
    }
    if (node.formulaRef !== undefined) {
      checkFormulaRef(sectionId, sections.get(sectionId)!, node, nodeIndex, check)
    }
    if (node.comment?.rules !== undefined) {
      const max = LEGACY_COMMENT_RULES_ALLOWLIST[node.id]
      check(
        max !== undefined && node.comment.rules.length <= max,
        `${node.id}: comment.rules is frozen to the legacy allowlist (max ${max ?? 0}, got ${node.comment.rules.length})`,
      )
    }
  }
  for (const [id, max] of Object.entries(LEGACY_COMMENT_RULES_ALLOWLIST)) {
    const count = nodeIndex.get(id)?.node.comment?.rules?.length ?? 0
    check(
      count > 0 && count <= max,
      `LEGACY_COMMENT_RULES_ALLOWLIST entry ${id} is stale or mismatched (expected 1..${max}, got ${count})`,
    )
  }
  for (const menu of menus) {
    menuCount++
    const menuSectionId = nodeIndex.get(menu.parentId ?? '')?.sectionId
    const section = menuSectionId ? sections.get(menuSectionId) : undefined
    if (section) {
      const children = new Set(section.edges.filter((edge) => edge.from === menu.parentId).map((edge) => edge.to))
      const expected = menu.choices
        .filter((choice) => choice.nodeId != null && children.has(choice.nodeId))
        .sort((a, b) => a.index - b.index)
        .map((choice) => choice.nodeId as string)
      if (expected.length > 1) {
        const actual = section.nodes.filter((node) => expected.includes(node.id)).map((node) => node.id)
        check(JSON.stringify(expected) === JSON.stringify(actual), `game choice order mismatch in ${menu.scriptMenuId}`)
      }
    }
    for (const choice of menu.choices) {
      choiceOccurrences++
      if (choice.serial) serials.add(choice.serial)
      if (choice.nodeId) {
        choiceNodeIds.add(choice.nodeId)
        check(!!nodeIndex.get(choice.nodeId), `Steam choice node missing from topology: ${choice.nodeId}`)
      }
    }
  }
  const visibleMenus = Object.values(menuTable.menus).filter((menu) => menu.visibility !== 'hidden')
  check(visibleMenus.length === 289, `expected 289 visible physical menus, got ${visibleMenus.length}`)
  check(menuCount === 401, `expected 401 guide menus, got ${menuCount}`)
  check(choiceOccurrences === 865, `expected 865 choice occurrences, got ${choiceOccurrences}`)
  check(serials.size === 609, `expected 609 unique Steam choice serials, got ${serials.size}`)
  check(choiceNodeIds.size === 845, `expected 845 Steam choice nodes, got ${choiceNodeIds.size}`)
  check(manifest.build?.buildId === '6751983', 'manifest.build.buildId must be 6751983')
  check(
    (manifest.build?.coverage?.choices as { total?: number } | undefined)?.total === 606,
    'manifest build coverage choices',
  )
  check(manifest.steam?.menus === menuCount, 'manifest.steam.menus')
  check(manifest.steam?.choices === serials.size, 'manifest.steam.choices')
  check(manifest.steam?.choiceOccurrences === choiceOccurrences, 'manifest.steam.choiceOccurrences')
  check(manifest.steam?.choiceNodeIds === choiceNodeIds.size, 'manifest.steam.choiceNodeIds')

  return {
    menuCount,
    choiceOccurrences,
    serialCount: serials.size,
    choiceNodeCount: choiceNodeIds.size,
    coverage,
    branches,
  }
}

// ---------------------------------------------------------------------------
// Domain 8: Locale key parity and UI message catalogs
// ---------------------------------------------------------------------------
function messageTexts(value: unknown): unknown[] {
  if (typeof value === 'string') return [value]
  if (!Array.isArray(value)) return []
  return value.flatMap((variant) => Object.values((variant as { match?: Record<string, unknown> } | null)?.match || {}))
}

function messagePlaceholders(value: unknown): string[] {
  const found = new Set<string>()
  for (const text of messageTexts(value))
    for (const match of String(text).matchAll(/\{([A-Za-z_][A-Za-z0-9_]*)\}/g)) {
      if (match[1]) found.add(match[1])
    }
  return [...found].sort()
}

function messagePluralCategories(value: unknown): Set<string> | null {
  if (!Array.isArray(value)) return null
  for (const variant of value as Array<{ declarations?: string[]; match?: Record<string, unknown> }>) {
    if (!(variant.declarations || []).some((line) => /:\s*plural\b/.test(line))) continue
    const categories = new Set<string>()
    for (const key of Object.keys(variant.match || {})) {
      const match = /^[A-Za-z_][A-Za-z0-9_]*=(.+)$/.exec(key)
      if (match?.[1]) categories.add(match[1])
    }
    return categories
  }
  return null
}

export function validateLocalesAndUi(guide: LoadedGuide, rootDir: string, check: Check, uiScan?: UiSourceScan): void {
  const { sections, nodeIndex, menuTable, chunkValues, buildNodeIndex, manual } = guide
  const manifest: ValidateManifest = guide.manifest
  const { contents: manualContents, legendText: manualLegendText, legendComments: manualLegendComments } = manual
  const menus = boundMenus(menuTable)
  const liveMenus = new Set(menus.filter((menu) => menu.role === 'live-choice').map((menu) => menu.parentId))
  const readJson = <T = unknown>(file: string): T => JSON.parse(fs.readFileSync(path.join(rootDir, file), 'utf8')) as T

  {
    const referenced = new Set<string>()
    const choiceRefNodes: Array<{ node: NeutralNode; target: NeutralNode | undefined }> = []
    const selectComments: Array<{ node: NeutralNode; comment: NeutralComment }> = []
    const endingGuideNotes: Array<{ node: NeutralNode; endingMeta: NonNullable<NeutralNode['endingMeta']> }> = []
    const optionChips: Array<{
      node: NeutralNode
      ref: NonNullable<NeutralNode['choiceRef']>
    }> = []
    for (const section of sections.values()) {
      referenced.add(`section.${section.sectionId}.title`)
      for (const node of section.nodes) {
        if (node.choiceRef) {
          const target = nodeIndex.get(node.choiceRef.nodeId)!.node
          choiceRefNodes.push({ node, target })
        } else referenced.add(node.textId)
        for (const id of node.asideNoteIds) referenced.add(id)
        for (const jump of node.jumps) if (jump.kind === 'retry' && jump.retry) referenced.add(jump.retry.textId)
        for (const badge of node.routeBadges) referenced.add(`badge.${badge.key}.label`)
        if (node.endingMeta) {
          referenced.add(node.endingMeta.safeTagId)
          referenced.add(node.endingMeta.guideNoteId)
          endingGuideNotes.push({ node, endingMeta: node.endingMeta })
        }
        if (node.comment) {
          for (const rule of node.comment.rules ?? []) referenced.add(rule.textId)
          if (node.comment.titleId) referenced.add(node.comment.titleId)
          referenced.add(node.comment.summaryId)
          if (node.comment.cautionId) referenced.add(node.comment.cautionId)
          if (node.comment.optionGroups.length > 0) {
            check(
              node.comment.eventNoteId === undefined,
              `node ${node.id} with optionGroups must not carry redundant comment.eventNoteId`,
            )
            check(
              node.comment.events === undefined,
              `node ${node.id} with optionGroups must not carry redundant comment.events`,
            )
          }
          if (node.comment.eventNoteId) referenced.add(node.comment.eventNoteId)
          if (node.comment.selectId) referenced.add(node.comment.selectId)
          selectComments.push({ node, comment: node.comment })
          for (const group of node.comment.optionGroups) {
            if (group.eventNoteId) referenced.add(group.eventNoteId)
            for (const choice of group.choices) optionChips.push({ node, ref: choice.choiceRef })
          }
        }
      }
      for (const board of section.subgraphs) referenced.add(board.labelId)
    }
    for (const route of manifest.routes) {
      if (route.labelId) referenced.add(route.labelId)
    }
    const localeKeys: Record<string, Set<string>> = {}
    const values: Record<string, Record<string, string>> = {}
    for (const lang of LANGS) {
      const map = { ...chunkValues(lang, 'core') }
      for (const id of CANONICAL_IDS) Object.assign(map, chunkValues(lang, 'sections/' + id))
      localeKeys[lang] = new Set(Object.keys(map))
      values[lang] = map
    }
    // PR 5b hard gates: section titles live only in core.json; badge labels and
    // duplicated comment titles may not survive in section chunks.
    const commentTitleKeys = new Set<string>()
    const commentEventNoteKeys = new Set<string>()
    const commentSelectKeys = new Set<string>()
    const asideNoteKeys = new Set<string>()
    const commentRuleKeys = new Set<string>()
    for (const section of sections.values())
      for (const node of section.nodes) {
        if (node.comment?.titleId) commentTitleKeys.add(node.comment.titleId)
        if (node.comment?.eventNoteId) commentEventNoteKeys.add(node.comment.eventNoteId)
        for (const asideId of node.asideNoteIds) asideNoteKeys.add(asideId)
        for (const rule of node.comment?.rules ?? []) commentRuleKeys.add(rule.textId)
        if (node.routeDeadlines?.length) {
          check(
            !node.comment?.selectId,
            `node ${node.id} derives its deadline hint from routeDeadlines and must not carry manual comment.selectId`,
          )
          for (const dl of node.routeDeadlines) {
            const childOption = section.edges.some((edge) => edge.from === node.id && edge.to === dl.choiceId)
            check(childOption, `node ${node.id} routeDeadline choiceId ${dl.choiceId} is not a child option`)
            if (dl.followUpId) {
              check(
                section.nodes.some((item) => item.id === dl.followUpId && item.kind === 'option'),
                `node ${node.id} routeDeadline followUpId ${dl.followUpId} is not an option in ${section.sectionId}`,
              )
            }
            if (dl.kind === 'hasLaterChance') {
              const later = nodeIndex.get(dl.laterMenu.nodeId)
              check(
                !!later && later.sectionId === dl.laterMenu.sectionId,
                `node ${node.id} routeDeadline laterMenu missing: ${dl.laterMenu.sectionId}/${dl.laterMenu.nodeId}`,
              )
            }
            if (dl.kind === 'blocked' && dl.blockedAt) {
              const target = nodeIndex.get(dl.blockedAt.nodeId)
              check(
                !!target && target.sectionId === dl.blockedAt.sectionId,
                `node ${node.id} routeDeadline blockedAt missing: ${dl.blockedAt.sectionId}/${dl.blockedAt.nodeId}`,
              )
            }
          }
        }
        if (node.endingExclusions?.length) {
          const hasMultiTargetBranch = node.endingExclusions.some((ex) => ex.reachableTargets.length > 1)
          if (!node.comment?.selectId) {
            if (hasMultiTargetBranch && node.asideNoteIds.length > 0) {
              check(
                (node.asideRefs?.length ?? 0) > 0,
                `node ${node.id} overrides multi-target endingExclusions with manual asideNoteIds and must bind structured asideRefs`,
              )
            } else {
              check(
                node.asideNoteIds.length === 0,
                `node ${node.id} derives ending-exclusion notes from endingExclusions and must not carry manual asideNoteIds`,
              )
            }
          }
          for (const ex of node.endingExclusions) {
            if (ex.choiceId) {
              const childOption = section.edges.some((edge) => edge.from === node.id && edge.to === ex.choiceId)
              check(childOption, `node ${node.id} endingExclusion choiceId ${ex.choiceId} is not a child option`)
            }
            for (const excl of ex.excludedTargets) {
              const target = nodeIndex.get(excl.nodeId)
              check(
                !!target && target.sectionId === excl.sectionId,
                `node ${node.id} endingExclusion excludedTarget missing: ${excl.sectionId}/${excl.nodeId}`,
              )
            }
            for (const reach of ex.reachableTargets) {
              const target = nodeIndex.get(reach.nodeId)
              check(
                !!target && target.sectionId === reach.sectionId,
                `node ${node.id} endingExclusion reachableTarget missing: ${reach.sectionId}/${reach.nodeId}`,
              )
            }
          }
        }
        if (node.comment?.selectId) {
          commentSelectKeys.add(node.comment.selectId)
          if (
            node.conditionFormula &&
            isDisplayableFormula(node.conditionFormula) &&
            (node.comment.selectRefs?.length ?? 0) > 0
          ) {
            check(
              false,
              `node ${node.id} derives rules from conditionFormula and must not carry manual comment.selectId`,
            )
          }
          if (findRouteCommit(section, node)) {
            check(
              false,
              `node ${node.id} derives its route-commit hint from routeBadges/jumps and must not carry manual comment.selectId`,
            )
          }
        }
      }
    for (const lang of LANGS) {
      for (const key of Object.keys(chunkValues(lang, 'core'))) {
        const title = /^section\.(.+)\.title$/.exec(key)
        if (!key.startsWith('section.')) continue
        check(!!title, `core ${lang} has a non-title section key ${key}`)
        check(!!title && CANONICAL_SET.has(title[1]), `core ${lang} keeps a dead section title ${key}`)
      }
      for (const id of CANONICAL_IDS) {
        for (const key of Object.keys(chunkValues(lang, 'sections/' + id))) {
          check(
            !/^section\..+\.title$/.test(key),
            `locale ${lang}/${id} duplicates the section title in the chunk: ${key}`,
          )
          check(!/^node\..+\.badge\.\d+\.label$/.test(key), `locale ${lang}/${id} keeps a per-node badge label: ${key}`)
          check(
            !/^node\..+\.comment\.title$/.test(key) || commentTitleKeys.has(key),
            `locale ${lang}/${id} keeps an orphan comment title: ${key}`,
          )
          check(
            !/^node\..+\.comment\.eventNote$/.test(key) || commentEventNoteKeys.has(key),
            `locale ${lang}/${id} keeps a dead or orphan comment.eventNote: ${key}`,
          )
          check(
            !/^node\..+\.comment\.select$/.test(key) || commentSelectKeys.has(key),
            `locale ${lang}/${id} keeps a dead or orphan comment.select: ${key}`,
          )
          check(
            !/^aside\..+$/.test(key) || asideNoteKeys.has(key),
            `locale ${lang}/${id} keeps a dead or orphan aside note: ${key}`,
          )
          check(
            !/^node\..+\.comment\.rule\.\d+$/.test(key) || commentRuleKeys.has(key),
            `locale ${lang}/${id} keeps a dead or orphan comment.rule: ${key}`,
          )
        }
      }
    }
    for (const section of sections.values())
      for (const lang of LANGS)
        check(
          typeof values[lang][`section.${section.sectionId}.title`] === 'string',
          `core ${lang} missing section.${section.sectionId}.title`,
        )
    const nodeIndices = Object.fromEntries(LANGS.map((lang) => [lang, buildNodeIndex(lang)]))
    for (const { node } of nodeIndex.values()) {
      if (node.kind !== 'condition' || !node.conditionRef || node.conditionFormula) continue
      const source = nodeIndex.get(node.conditionRef.nodeId)?.node
      if (!source || !liveMenus.has(source.id)) continue
      for (const lang of LANGS) {
        check(
          matchesMenuTitle(lang, values[lang][node.textId], values[lang][source.textId]),
          `condition ${node.id} must end with the ${lang} title of menu ${source.id}`,
        )
      }
    }
    for (const section of sections.values()) {
      if (section.sectionId.startsWith('public/')) continue
      for (const node of section.nodes) {
        if (node.kind !== 'condition' && node.kind !== 'selection') continue
        for (const lang of LANGS) {
          for (const error of checkRouteTitleFormat(lang, values[lang][node.textId] ?? '', node.kind))
            check(false, `${lang}/${section.sectionId} ${node.id}: ${error}`)
        }
      }
    }
    for (const section of sections.values()) {
      for (const edge of section.edges) {
        const parent = nodeIndex.get(edge.from)?.node
        if (parent?.kind !== 'condition' || !parent.conditionRef) continue
        if (!liveMenus.has(parent.conditionRef.nodeId)) continue
        const child = nodeIndex.get(edge.to)?.node
        if (child) checkMenuBranch(child, check)
      }
    }
    // Optional comment titles: omit the key only when every locale repeats the
    // owning card label; a retained titleId must genuinely differ somewhere.
    for (const section of sections.values()) {
      for (const node of section.nodes) {
        const comment = node.comment
        if (!comment) continue
        const nodeTexts = LANGS.map((lang) => nodeIndices[lang][node.id].text)
        if (comment.titleId) {
          const differs = LANGS.some(
            (lang, index) =>
              typeof values[lang][comment.titleId!] === 'string' && values[lang][comment.titleId!] !== nodeTexts[index],
          )
          check(differs, `comment title ${comment.titleId} duplicates ${node.id} in every locale; omit titleId`)
        } else {
          for (const lang of LANGS)
            check(
              !(node.comment && `node.${node.id}.comment.title` in values[lang]),
              `locale ${lang} keeps comment title for ${node.id} without titleId`,
            )
        }
      }
    }
    for (const { node, target } of choiceRefNodes) {
      for (const lang of LANGS) {
        check(
          !localeKeys[lang].has(node.textId),
          `choiceRef node ${node.id} still has duplicate ${lang} text key ${node.textId}`,
        )
        const canonical = target ? values[lang][target.textId] : undefined
        check(
          typeof canonical === 'string' && canonical.length > 0,
          `choiceRef target ${node.choiceRef?.sectionId}/${node.choiceRef?.nodeId} has no ${lang} text`,
        )
        const indexed = nodeIndices[lang][node.id]
        const targetIndexed = node.choiceRef ? nodeIndices[lang][node.choiceRef.nodeId] : undefined
        check(!!indexed, `node index ${lang} missing choiceRef node ${node.id}`)
        check(!!targetIndexed, `node index ${lang} missing choiceRef target ${node.choiceRef?.nodeId}`)
        if (indexed && targetIndexed)
          check(
            indexed.text === targetIndexed.text,
            `node index ${lang} text for ${node.id} still copies a stale canonical ${node.choiceRef?.nodeId}`,
          )
        if (targetIndexed && typeof canonical === 'string')
          check(
            targetIndexed.text === canonical,
            `node index ${lang} text for ${node.choiceRef?.nodeId} does not match its locale source`,
          )
      }
    }
    for (const { node, ref } of optionChips) {
      const target = nodeIndex.get(ref.nodeId)?.node
      for (const lang of LANGS) {
        const indexed = nodeIndices[lang][ref.nodeId]
        check(
          !!indexed && indexed.text.length > 0,
          `node index ${lang} missing option chip target ${ref.sectionId}/${ref.nodeId} from ${node.id}`,
        )
        if (!indexed || !target) continue
        const canonical = target.choiceRef
          ? nodeIndices[lang][target.choiceRef.nodeId]?.text
          : values[lang][target.textId]
        if (typeof canonical === 'string')
          check(
            indexed.text === canonical,
            `node index ${lang} text for option chip target ${ref.nodeId} does not match its locale source`,
          )
      }
    }
    for (const { node, comment } of selectComments) {
      const refs = comment.selectRefs ?? []
      for (const ref of refs) {
        if (ref.kind === 'route') continue
        const target = nodeIndex.get(ref.nodeId)?.node
        for (const lang of LANGS) {
          check(
            !!nodeIndices[lang][ref.nodeId]?.text,
            `node index ${lang} missing comment selectRef target ${ref.sectionId}/${ref.nodeId} from ${node.id}`,
          )
          if (target && !target.choiceRef && nodeIndices[lang][ref.nodeId]?.text !== undefined)
            check(
              nodeIndices[lang][ref.nodeId].text === values[lang][target.textId],
              `node index ${lang} text for comment selectRef target ${ref.nodeId} does not match its locale source`,
            )
        }
      }
      for (const lang of LANGS) {
        checkCommentTemplates(comment, values[lang], (ok, message) =>
          check(ok, `locale ${lang} comment ${node.id} ${message}`),
        )
      }
    }
    for (const { node, endingMeta } of endingGuideNotes) {
      const refs = endingMeta.guideNoteRefs ?? []
      for (const ref of refs) {
        if (ref.kind === 'route') continue
        const target = nodeIndex.get(ref.nodeId)?.node
        for (const lang of LANGS) {
          check(
            !!nodeIndices[lang][ref.nodeId]?.text,
            `node index ${lang} missing ending guideNoteRef target ${ref.sectionId}/${ref.nodeId} from ${node.id}`,
          )
          if (target && !target.choiceRef && nodeIndices[lang][ref.nodeId]?.text !== undefined)
            check(
              nodeIndices[lang][ref.nodeId].text === values[lang][target.textId],
              `node index ${lang} text for ending guideNoteRef target ${ref.nodeId} does not match its locale source`,
            )
        }
      }
      for (const lang of LANGS) {
        checkGuideNoteTemplate(endingMeta, values[lang], (ok, message) =>
          check(ok, `locale ${lang} ending ${node.id} ${message}`),
        )
        const indexed = nodeIndices[lang][node.id]?.endingMeta
        check(
          !!indexed && !/\{\d+\}/.test(indexed.guideNote),
          `node index ${lang} ending ${node.id} guideNote retains unresolved placeholder`,
        )
      }
    }
    for (const section of sections.values()) {
      for (const node of section.nodes) {
        if (!node.asideNoteIds.length && !node.asideRefs?.length) continue
        for (const ref of node.asideRefs ?? []) {
          if (ref.kind === 'route') continue
          const target = nodeIndex.get(ref.nodeId)?.node
          for (const lang of LANGS) {
            check(
              !!nodeIndices[lang][ref.nodeId]?.text,
              `node index ${lang} missing aside ref target ${ref.sectionId}/${ref.nodeId} from ${node.id}`,
            )
            if (target && !target.choiceRef && nodeIndices[lang][ref.nodeId]?.text !== undefined)
              check(
                nodeIndices[lang][ref.nodeId].text === values[lang][target.textId],
                `node index ${lang} text for aside ref target ${ref.nodeId} does not match its locale source`,
              )
          }
        }
        for (const lang of LANGS) {
          checkAsideTemplates(node, values[lang], (ok, message) =>
            check(ok, `locale ${lang} aside ${node.id} ${message}`),
          )
        }
      }
    }
    // PR 5a hard gate: no legacy positional token / option keys survive.
    for (const lang of LANGS) {
      for (const id of CANONICAL_IDS) {
        for (const key of Object.keys(chunkValues(lang, 'sections/' + id)))
          check(!/\.comment\.(?:token|option)\./.test(key), `legacy comment key survives in ${lang}/${id}: ${key}`)
      }
    }
    for (const key of referenced) {
      for (const lang of LANGS) {
        check(localeKeys[lang].has(key), `locale ${lang} missing key ${key}`)
        if (values[lang][key] !== undefined)
          check(typeof values[lang][key] === 'string', `locale ${lang} non-string ${key}`)
      }
      if (key.endsWith('.text'))
        for (const lang of LANGS) check((values[lang][key] || '').length > 0, `locale ${lang} empty node text ${key}`)
    }

    // Route-highlight badge identities. Neutral sections carry the semantic key;
    // every occurrence of a key must have the same localized label in each
    // language, and a label must not collapse two different keys.
    const labelsByKey = new Map<string, { zh: Set<string>; en: Set<string>; ja: Set<string> }>()
    const keysByLabel = {
      zh: new Map<string, string>(),
      en: new Map<string, string>(),
      ja: new Map<string, string>(),
    }
    let badgeOccurrences = 0
    for (const section of sections.values()) {
      for (const node of section.nodes) {
        for (const badge of node.routeBadges) {
          badgeOccurrences++
          const entry = labelsByKey.get(badge.key) ?? { zh: new Set(), en: new Set(), ja: new Set() }
          labelsByKey.set(badge.key, entry)
          for (const lang of LANGS) {
            const label = values[lang][`badge.${badge.key}.label`]
            check(!!label, `badge label missing ${lang}/badge.${badge.key}.label`)
            if (!label) continue
            entry[lang].add(label)
            const known = keysByLabel[lang].get(label)
            check(
              known === undefined || known === badge.key,
              `badge label ${lang}/${JSON.stringify(label)} maps to ${known} and ${badge.key}`,
            )
            keysByLabel[lang].set(label, badge.key)
          }
        }
      }
    }
    check(badgeOccurrences > 0, 'no route badges found for the highlight filter')
    for (const [key, entry] of labelsByKey) {
      for (const lang of LANGS) {
        check(entry[lang].size === 1, `badge key ${key} has multiple ${lang} labels: ${[...entry[lang]].join(', ')}`)
      }
    }
    for (const lang of LANGS)
      for (const key of Object.keys(chunkValues(lang, 'core'))) {
        const badge = /^badge\.(.+)\.label$/.exec(key)
        if (badge) check(labelsByKey.has(badge[1]), `core ${lang} keeps an unused badge label ${key}`)
      }

    // Manual page.
    const manualKeys = new Set<string>()
    if (manual.header) manualKeys.add(manual.header.dateId)
    for (const entry of manualContents) if (entry.labelId) manualKeys.add(entry.labelId)
    for (const entry of manualLegendText) if (entry.textId) manualKeys.add(entry.textId)
    for (const entry of manualLegendComments) {
      if (entry.textId) manualKeys.add(entry.textId)
      const comment = entry.comment
      if (!comment) continue
      check(typeof comment.titleId === 'string', `manual comment titleId ${entry.id}`)
      if (comment.titleId) manualKeys.add(comment.titleId)
      manualKeys.add(comment.summaryId)
      if (comment.cautionId) manualKeys.add(comment.cautionId)
      if (comment.eventNoteId) manualKeys.add(comment.eventNoteId)
      if (comment.selectId) manualKeys.add(comment.selectId)
      for (const group of comment.optionGroups) {
        if (group.eventNoteId) manualKeys.add(group.eventNoteId)
        for (const choice of group.choices) if (choice.textId) manualKeys.add(choice.textId)
      }
    }
    if (manual.credits?.textId) manualKeys.add(manual.credits.textId)
    for (const lang of LANGS) {
      const manualValues = chunkValues(lang, 'manual')
      for (const key of manualKeys) check(manualValues[key] !== undefined, `manual locale ${lang} missing ${key}`)
      for (const entry of manualLegendComments) {
        const comment = entry.comment
        if (comment)
          checkCommentTemplates(comment, manualValues, (ok, message) =>
            check(ok, `manual ${lang} comment ${entry.id} ${message}`),
          )
      }
    }

    // Menu chunk parity: shared ids must exist in every language. Graph choices
    // resolve from the node index; only a non-graph choice (shared Fuko label and
    // route variants) or an occurrence-specific wording exception keeps a key.
    const menuKeys = new Set(guide.prompts)
    const menuTextKeys: Record<(typeof LANGS)[number], Set<string>> = {
      zh: new Set(),
      en: new Set(),
      ja: new Set(),
    }
    const ALLOWED_MENU_NOTE_IDS = new Set([
      // Editorial notes (non-boolean prose)
      'menu.6430:4376.variantNote',
      'menu.1427:484.note',
      // Excluded keys owned by sibling tasks (Kotomi and Fuko)
      'node.kotomi_0630.scriptNote',
      'node.kotomi_0650.scriptNote',
      'menu.1006:52.note',
      'menu.1008:21.note',
      'menu.1009:54.note',
      'node.fuuko_0090.scriptNote',
      'node.fuuko_0100.scriptNote',
      'node.fuuko_0120.scriptNote',
    ])
    const graphChoices: Array<{ choice: MenuChoice; label: string }> = []
    for (const menu of menus) {
      if (menu.noteId) {
        check(
          ALLOWED_MENU_NOTE_IDS.has(menu.noteId),
          `unverified gameplay menu note ${menu.noteId} must use structured availability, scope, or alternatePrompts`,
        )
        menuKeys.add(menu.noteId)
      }
      if (menu.variantNoteId) {
        check(
          ALLOWED_MENU_NOTE_IDS.has(menu.variantNoteId),
          `unverified gameplay menu variantNote ${menu.variantNoteId} must use structured availability or scope`,
        )
        menuKeys.add(menu.variantNoteId)
      }
      for (const alt of menu.alternatePrompts ?? []) {
        if (alt.promptId) menuKeys.add(alt.promptId)
        if (alt.outcomeId) menuKeys.add(alt.outcomeId)
      }
      for (const variant of menu.variants || []) {
        menuKeys.add(variant.partnerId)
        for (const choice of variant.choices) {
          menuKeys.add(choice.textId)
          for (const lang of LANGS) menuTextKeys[lang].add(choice.textId)
        }
      }
      for (const choice of menu.choices) {
        if (choice.nodeId) {
          graphChoices.push({ choice, label: `${menu.scriptMenuId}[${choice.index}]` })
        } else {
          check(
            typeof choice.textId === 'string' && choice.textId.length > 0,
            `non-graph menu choice ${menu.scriptMenuId}[${choice.index}] has no textId`,
          )
          if (choice.textId) {
            menuKeys.add(choice.textId)
            for (const lang of LANGS) menuTextKeys[lang].add(choice.textId)
          }
        }
        if (choice.outcome) menuKeys.add(choice.outcome.textId)
      }
    }
    for (const [id, metadata] of Object.entries(menuTable.nodes)) {
      if (metadata.scriptNoteId) {
        check(
          ALLOWED_MENU_NOTE_IDS.has(metadata.scriptNoteId),
          `unverified gameplay node scriptNote ${metadata.scriptNoteId} must use structured availability`,
        )
        menuKeys.add(metadata.scriptNoteId)
      }
      if (metadata.availabilityOutcomeId) menuKeys.add(metadata.availabilityOutcomeId)
      if (!metadata.returnMenuId) continue
      const menu = menuTable.menus[metadata.returnMenuId]
      const owner = nodeIndex.get(id)
      const edges = owner && sections.get(owner.sectionId)?.edges.filter((e) => e.from === id && e.source !== 'retry')
      check(
        owner?.node.jumps.length === 1 && owner.node.jumps[0].kind === 'menuReturn' && edges?.length === 1,
        `expected a return and a continuation for ${id}`,
      )
      if (
        menu?.visibility !== 'hidden' ||
        menu.choices.length !== 2 ||
        !owner?.node.scriptPoints?.some((point) => point.scene === menu.scene)
      ) {
        check(false, `invalid return menu for ${id}`)
        continue
      }
      for (const [index, choice] of menu.choices.entries()) {
        check(
          choice.index === index && choice.textId === `menu.${metadata.returnMenuId}.choice.${choice.serial}.text`,
          `invalid return label for ${id} at ${index}`,
        )
        if (choice.textId) for (const lang of LANGS) menuTextKeys[lang].add(choice.textId)
      }
    }
    const menuValues: Record<(typeof LANGS)[number], Record<string, string>> = {
      zh: {},
      en: {},
      ja: {},
    }
    for (const lang of LANGS) {
      menuValues[lang] = chunkValues(lang, 'menus')
    }
    for (const menu of menus) {
      for (const [kind, id, refs] of [
        ['menu note', menu.noteId, menu.noteRefs ?? []],
        ['variant', menu.variantNoteId, menu.variantNoteRefs ?? []],
      ] as const) {
        if (!id) continue
        const used = new Set<number>()
        // Occurrence-specific choice wording may exist in only one locale.
        for (const lang of LANGS) checkTemplatePlaceholders(id, menuValues[lang][id] ?? '', refs.length, used, check)
        check(used.size === refs.length, `unused ${kind} reference at ${id}`)
        for (const ref of refs) {
          if (ref.kind !== 'node') continue
          for (const lang of LANGS) {
            const text =
              (ref.textId && menuValues[lang][ref.textId] !== undefined ? menuValues[lang][ref.textId] : undefined) ??
              nodeIndices[lang][ref.nodeId]?.text
            check(
              typeof text === 'string' && text.trim().length > 0,
              `menu ${kind} ${id} target ${ref.sectionId}/${ref.nodeId} missing localized text in ${lang}`,
            )
          }
        }
      }
    }
    for (const metadata of Object.values(menuTable.nodes)) {
      const id = metadata.scriptNoteId
      if (!id) continue
      const used = new Set<number>()
      for (const lang of LANGS) checkTemplatePlaceholders(id, menuValues[lang][id] ?? '', 0, used, check)
    }
    for (const { choice, label } of graphChoices) {
      if (!choice.textId) continue
      let present = false
      for (const lang of LANGS) {
        const nodeText = nodeIndices[lang][choice.nodeId!]?.text
        check(!!nodeText, `menu choice ${label} node ${choice.nodeId} missing from ${lang} node index`)
        const text = menuValues[lang][choice.textId]
        if (text === undefined) continue
        present = true
        menuTextKeys[lang].add(choice.textId)
        check(
          nodeText === undefined || text !== nodeText,
          `menu choice ${label} keeps a redundant ${lang} label ${choice.textId}`,
        )
        check(text.length > 0, `menu choice ${label} keeps an empty ${lang} label ${choice.textId}`)
      }
      check(present, `menu choice ${label} keeps textId ${choice.textId} in no locale`)
    }
    for (const lang of LANGS) {
      for (const key of menuKeys) check(menuValues[lang][key] !== undefined, `menu locale ${lang} missing ${key}`)
      for (const key of menuTextKeys[lang])
        check(menuValues[lang][key] !== undefined, `menu locale ${lang} missing ${key}`)
      for (const [key, value] of Object.entries(menuValues[lang])) {
        if (/^menu\..*\.text$/.test(key))
          check(menuTextKeys[lang].has(key), `menu locale ${lang} keeps a stale choice text ${key}`)
        if (key.endsWith('.prompt'))
          check(
            menuKeys.has(key) && !!value.trim() && !/[\r\n\uFFFD]/.test(value),
            `invalid menu prompt ${lang} ${key}`,
          )
        if (key.endsWith('.outcome') || key.endsWith('.availabilityOutcome'))
          check(menuKeys.has(key) && value.trim().length > 0, `menu locale ${lang} stale or empty outcome ${key}`)
        if (key.endsWith('.note') || key.endsWith('.variantNote') || key.endsWith('.scriptNote'))
          check(menuKeys.has(key), `menu locale ${lang} keeps an orphan note ${key}`)
        if (key.endsWith('.text')) check(value.length > 0, `menu locale ${lang} empty ${key}`)
      }
    }
  }

  // UI message catalogs (Paraglide / inlang)
  const MESSAGE_LOCALES = { zh: 'zh-CN', en: 'en', ja: 'ja' } as const
  const MESSAGE_FORMAT_SCHEMA = 'https://inlang.com/schema/inlang-message-format'
  const messageCatalogs = new Map<(typeof LANGS)[number], Record<string, unknown>>()
  for (const lang of LANGS) {
    const relative = 'packages/web/messages/' + MESSAGE_LOCALES[lang] + '.json'
    check(fs.existsSync(path.join(rootDir, relative)), `missing UI message catalog ${relative}`)
    if (!fs.existsSync(path.join(rootDir, relative))) continue
    const catalog = readJson<Record<string, unknown>>(relative)
    check(catalog.$schema === MESSAGE_FORMAT_SCHEMA, `message catalog schema ${relative}`)
    messageCatalogs.set(lang, catalog)
  }

  if (messageCatalogs.size === LANGS.length) {
    let referenceSignature: string | undefined
    let referenceLang: string | undefined
    for (const [lang, catalog] of messageCatalogs) {
      const keys = Object.keys(catalog).filter((key) => key !== '$schema')
      const signature = JSON.stringify([...keys].sort())
      if (referenceSignature === undefined) {
        referenceSignature = signature
        referenceLang = lang
      } else {
        check(signature === referenceSignature, `UI message key mismatch between ${referenceLang} and ${lang}`)
      }
      for (const key of keys) {
        const texts = messageTexts(catalog[key])
        check(texts.length > 0, `empty UI message ${lang}/${key}`)
        check(
          texts.every((text) => typeof text === 'string' && text.length > 0),
          `empty UI message text ${lang}/${key}`,
        )
        const plural = messagePluralCategories(catalog[key])
        if (plural) {
          const required = new Intl.PluralRules(MESSAGE_LOCALES[lang]).resolvedOptions().pluralCategories
          for (const category of required)
            check(
              plural.has(category) || plural.has('*'),
              `UI message ${lang}/${key} missing plural category ${category}`,
            )
        }
      }
    }
    const first = messageCatalogs.get(LANGS[0])
    if (!first) throw new Error('missing reference message catalog')
    for (const key of Object.keys(first).filter((key) => key !== '$schema')) {
      const expected = messagePlaceholders(first[key])
      for (const lang of LANGS.slice(1)) {
        const catalog = messageCatalogs.get(lang)
        if (!catalog) continue
        const actual = messagePlaceholders(catalog[key])
        check(
          JSON.stringify(actual) === JSON.stringify(expected),
          `UI message placeholders differ for ${lang}/${key}: ${expected} vs ${actual}`,
        )
      }
    }

    // UI chrome must have exactly one home: the message catalogs. The domain
    // core carries route/section/event identities only.
    for (const lang of LANGS) {
      for (const key of Object.keys(chunkValues(lang, 'core'))) {
        check(
          !key.startsWith('ui.'),
          `UI chrome key ${key} still in data/locales/${lang}/core.json; move it to packages/web/messages`,
        )
      }
    }

    const uiErrors = uiScan
      ? checkUiMessages(uiScan, first)
      : validateUi(
          ['packages/web', 'packages/core'].map((pkg) => path.join(rootDir, pkg)),
          first,
        )
    for (const error of uiErrors) {
      check(false, error)
    }
  }
}

export interface ValidateGuideOptions {
  planner: PlannerGraph
  rootDir?: string
  uiScan?: UiSourceScan
}

export interface ValidateGuideStats extends ReferenceCounts, SteamValidationStats {
  routes: number
  sections: number
}

export interface ValidateGuideResult {
  errors: string[]
  stats: ValidateGuideStats
}

export function validateGuide(guide: LoadedGuide, options: ValidateGuideOptions): ValidateGuideResult {
  const rootDir = options.rootDir ?? process.cwd()
  const errors: string[] = []
  const check: Check = (condition, message) => {
    if (!condition) errors.push(message)
  }

  validateManifestAndRoutes(guide, check)
  validateSectionStructure(guide, check)
  const refCounts = validateReferencesAndCanonicalCounts(guide, check)
  validateDateTransitions(guide, check)
  validateManualJumps(guide, check)
  validateEventMarks(guide, check)
  const steamStats = validateSteamAndPlanner(guide, options.planner, check)
  validateLocalesAndUi(guide, rootDir, check, options.uiScan)

  return {
    errors,
    stats: {
      routes: guide.manifest.routes.length,
      sections: guide.sections.size,
      ...refCounts,
      ...steamStats,
    },
  }
}
