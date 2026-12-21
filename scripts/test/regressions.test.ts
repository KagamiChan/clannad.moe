import { parseSync, Visitor, type Node } from 'oxc-parser'
import { createRequire } from 'node:module'
import { pathToFileURL } from 'node:url'
import { createPlannerCache, generateGuide, watchGuide } from '../web/generate-guide.ts'
import { createPathPlanner } from '@clannad/core/path-planner'
import { activeSavePoints } from '../../packages/web/src/save-points.ts'
import { join, matchesGlob, posix, resolve } from 'node:path'
import { tmpdir } from 'node:os'
import { validateUi, matchesMenuTitle, checkCommentTemplates } from '../web/validate-ui.ts'
import { registerCatalog } from '../../packages/web/src/catalog.ts'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { steamCatalogSchema } from '../planner/validate-fields.ts'
import {
  STEAM_ACHIEVEMENTS,
  achievementKey,
  achievementTargetKey,
  isAchievementUnlocked,
  orbKeys,
  presentAchievement,
  unlockedAchievementCount,
} from '../../packages/web/src/steam-achievements.ts'
import { generateGraph, generatePlanner } from '../planner/generate-planner.ts'
import { checkSkipCauses } from '../web/validate-skip-causes.ts'
import { detailStoryExamples, cardStoryExamples } from '../../packages/web/src/stories/node-examples.ts'
import { classifyDetailNode } from '@clannad/core/node-schema'
import { cardKinds, showChoiceDestination, visualKind } from '../../packages/web/src/node-schema.ts'
import { formulaBranches, formatConditionFormula } from '@clannad/core/condition-formula'
import { auditGeometry, crossing } from '../web/geometry.ts'
import { buildOptionAttribution, hasRemainingCommentBody } from '@clannad/core/option-events'
import { presentationServer, renderSurface } from '../../packages/web/presentation-test.ts'
import { displayKinds, presentChapter, nodeFacts, sourceKind } from '../../packages/web/src/presentation.ts'
import { markdownLink, renderChapterMarkdown } from '../../packages/web/src/chapter-markdown.ts'
import { visibleBadge } from '../../packages/web/src/visibility.ts'
import { languageFromPrefix } from '@clannad/core/language'
import type { ChapterContent } from '../../packages/web/src/chapter-types.ts'
import { cardSlots } from '../../packages/web/src/card-slots.ts'
import { computeLayout, prepareLayout, measureCardHeight, MIN_CARD_W } from '../../packages/web/src/layout.ts'
import {
  routeTextResolver,
  localizeComment,
  deduplicateVisibleMenus,
  liveChoiceNodes,
  localizeMenus,
  localizeSection,
  menuHasVisibleDetails,
  menusForNode,
  type SteamMenu,
} from '../../packages/web/src/localize-guide.ts'
import { countSchoolClears, visitedCount } from '@clannad/core/progress'
import { boundMenus, choiceParents, isDrawnEdge, uncardedExit, type MenuTable } from '@clannad/core/menu-table'
import type {
  CommentSelectSegment,
  ConditionFormula,
  NeutralComment,
  NeutralNode,
  NeutralSection,
  Section,
} from '@clannad/core/types'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import test from 'node:test'
import { resolveChoiceLabel, resolveCommentTitle, resolveNodeLabel } from '@clannad/core/choice-ref'
import { parseSelectTemplate, qualifyCommentLinks, selectSegmentText } from '../../packages/web/src/comment-template.ts'
import { createSearcher, resultContext, visibleResults } from '../../packages/web/src/search-match.ts'
import { searchLocales, type SearchDoc, type SearchIndex } from '../../packages/web/src/search-types.ts'
import { generateSearchIndexes, serializeSearchIndex } from '../web/generate-search.ts'
import {
  validCommentTarget,
  checkConditionFormula,
  schemas,
  checkNodeSchema,
  checkMenuBranch,
  checkRouteRequiredFields,
  checkSectionRouteBadges,
  type Check,
  type RouteFields,
} from '../planner/validate-fields.ts'

test('shared physical menu outcomes do not replace occurrence-specific navigation', () => {
  const shared: MenuTable = {
    menus: {
      '1004:275': {
        scene: '1004',
        menuLine: 275,
        choices: [
          { serial: '00000010', index: 0, outcome: { kind: 'retry', textId: 'retry' } },
          { serial: '00000020', index: 1 },
        ],
      },
    },
    bindings: [
      { scriptMenuId: '1004:275', parentId: 'first', role: 'live-choice', choiceNodes: ['a', 'b'] },
      { scriptMenuId: '1004:275', parentId: 'second', role: 'live-choice', choiceNodes: ['c', 'd'] },
    ],
    nodes: {},
  }
  const [first, second] = boundMenus(shared)
  assert.deepEqual(
    first.choices.map((choice) => choice.nodeId),
    ['a', 'b'],
  )
  assert.deepEqual(
    second.choices.map((choice) => choice.nodeId),
    ['c', 'd'],
  )
  assert.deepEqual(first.choices[0].outcome, { kind: 'retry', textId: 'retry' })
  assert.deepEqual(second.choices[0].outcome, first.choices[0].outcome)
  shared.menus['1004:275'].promptId = 'physical'
  shared.bindings[1].promptId = 'other'
  assert.deepEqual(
    boundMenus(shared).map((menu) => menu.promptId),
    ['physical', 'other'],
  )
  shared.bindings[1].choiceNodes[0] = null
  const [unchanged, changed] = boundMenus(shared)
  assert.equal(unchanged.choices[0].nodeId, 'a')
  assert.equal(changed.choices[0].nodeId, null)
  assert.deepEqual(changed.choices[0].outcome, unchanged.choices[0].outcome)
})

test('school clears count each qualifying flag once and exclude unrelated progress', () => {
  assert.equal(countSchoolClears(['clear:1', 'clear:1', 'clear:31', 'clear:32', 'Master']), 2)
})

test('visited count deduplicates guide cards and ignores stale and non-card progress', () => {
  const progress = [
    'p1_box_0_0',
    '光玉 1',
    'Master',
    'unknown_0010',
    'apr14_10',
    'apr14_0010',
    'apr14_0010',
    'after_story_0010',
    'apr14_0015',
  ]
  const index = new Map([
    ['apr14_0010', true],
    ['after_story_0010', true],
  ])
  assert.equal(visitedCount(progress, index), 2)
  assert.equal(visitedCount(progress, new Map()), 3)
})

function collect(run: (check: Check) => void): string[] {
  const failures: string[] = []
  run((condition, message) => {
    if (!condition) failures.push(message)
  })
  return failures
}

function validRoutes(): RouteFields[] {
  return [
    {
      id: 'public',
      labelId: 'route.public.label',
      sections: [{ sectionId: 'public/apr-14' }],
    },
  ]
}

test('required route fields accept complete synthetic data', () => {
  assert.deepEqual(
    collect((check) => checkRouteRequiredFields(validRoutes(), check)),
    [],
  )
})

for (const [field, key] of [
  ['contents', 'labelId'],
  ['contents', 'jumps'],
  ['legendText', 'textId'],
  ['legendComments', 'comment'],
  ['legendComments', 'textId'],
] as const) {
  test(`checked manual rejects missing ${field}.${key}`, () => {
    const manual = structuredClone(guide.manual)
    Reflect.deleteProperty(manual[field][0], key)
    rejectGuide('manual.json', manual, new RegExp(key))
  })
}

test('checked loader rejects incomplete manual, skip causes and alias records', () => {
  rejectGuide('manual.json', { ...guide.manual, contents: undefined }, /contents/)
  rejectGuide('manual.json', { ...guide.manual, credits: {} }, /textId/)
  rejectGuide('skip-causes.json', { ...guide.skipCauses, causes: [] }, /causes/)
  rejectGuide('search-aliases.json', { routes: {}, cards: [], extra: true }, /extra/)
})

const routeCases: Array<[string, (routes: RouteFields[]) => void]> = [
  [
    'section titleId still present',
    (routes) => {
      ;(routes[0]!.sections as Array<Record<string, unknown>>)[0]!.titleId = 'section.public/apr-14.title'
    },
  ],
]

for (const [name, mutate] of routeCases)
  test(`required route fields reject ${name}`, () => {
    const routes = validRoutes()
    mutate(routes)
    assert.notDeepEqual(
      collect((check) => checkRouteRequiredFields(routes, check)),
      [],
    )
  })

test('comment templates resolve node and route references', () => {
  const index = new Map([
    ['apr24_0800', { text: '抱住她' }],
    ['apr26_0030', { text: '紧紧抱住她' }],
  ])
  const refs = [
    { kind: 'node' as const, sectionId: 'public/apr-24', nodeId: 'apr24_0800', color: 'red' as const },
    { kind: 'route' as const, routeId: 'nagisa', effect: 'enter' as const, color: 'blue' as const },
  ]
  const segments = parseSelectTemplate('Choose {0}; or {1}.', refs, (ref) =>
    ref.kind === 'node' ? resolveNodeLabel(index, ref)! : '渚线进入',
  )
  assert.deepEqual(segments, [
    { kind: 'text', text: 'Choose ' },
    {
      kind: 'ref',
      color: 'red',
      text: '抱住她',
      ref: { kind: 'node', sectionId: 'public/apr-24', nodeId: 'apr24_0800' },
    },
    { kind: 'text', text: '; or ' },
    {
      kind: 'ref',
      color: 'blue',
      text: '渚线进入',
      ref: { kind: 'route', routeId: 'nagisa' },
    },
    { kind: 'text', text: '.' },
  ])
  assert.equal(selectSegmentText(segments), 'Choose 抱住她; or 渚线进入.')
})

const guideInputs = new Set<string>()
const guide = loadGuide((file) => {
  guideInputs.add('data/' + file)
  return readGuideJson(file)
})
const eventMarks = guide.manifest.assets!.eventMarks!
for (const key of ['zh', 'en', 'ja'] as const) registerCatalog(key === 'zh' ? 'zh-CN' : key, guide.catalogs[key])
const { menuTable, buildNodeIndex } = guide

const numberedEndingPattern = /(?:bad ending|game over|バッドエンド)\s+\d+$/i

function sourceFiles(root: string) {
  return fs
    .readdirSync(root, { recursive: true, encoding: 'utf8' })
    .filter((file) => /\.tsx?$/.test(file))
    .map((file) => root + '/' + localeKey(file))
}

function imports(file: string, source = fs.readFileSync(file, 'utf8')) {
  const { program, errors } = parseSync(file, source)
  assert.equal(errors.length, 0, file + ': ' + errors[0]?.message)
  const paths: { path: string; typeOnly: boolean }[] = []
  function add(node: Node | null | undefined, typeOnly = false) {
    if (node?.type === 'Literal' && typeof node.value === 'string') paths.push({ path: node.value, typeOnly })
    if (node?.type === 'TemplateLiteral') {
      const { cooked, raw } = node.quasis[0].value
      paths.push({ path: cooked ?? raw, typeOnly })
    }
  }
  function checkId(id: string) {
    if (file.startsWith('packages/') && !file.includes('/stories/'))
      assert.ok(!guide.nodeIndex.has(id), 'Hardcoded guide node in ' + file + ': ' + id)
  }
  new Visitor({
    ImportDeclaration({ source, importKind, specifiers }) {
      add(
        source,
        importKind === 'type' ||
          (specifiers.length > 0 && specifiers.every((s) => s.type === 'ImportSpecifier' && s.importKind === 'type')),
      )
    },
    ExportNamedDeclaration({ source, exportKind, specifiers }) {
      add(source, exportKind === 'type' || (specifiers.length > 0 && specifiers.every((s) => s.exportKind === 'type')))
    },
    ExportAllDeclaration: (node) => add(node.source, node.exportKind === 'type'),
    TSImportType: (node) => add(node.source, true),
    TSImportEqualsDeclaration({ moduleReference, importKind }) {
      if (moduleReference.type === 'TSExternalModuleReference') add(moduleReference.expression, importKind === 'type')
    },
    ImportExpression: (node) => add(node.source),
    CallExpression(node) {
      const callee = source.slice(node.callee.start, node.callee.end)
      const argument = node.arguments[0]
      if (callee === 'import.meta.glob' && argument?.type === 'ArrayExpression') {
        for (const pattern of argument.elements) add(pattern)
      } else if (callee === 'require' || callee === 'import.meta.glob') add(argument)
    },
    Identifier: (node) => checkId(node.name),
    JSXIdentifier: (node) => checkId(node.name),
    Literal(node) {
      if (typeof node.value === 'string') checkId(node.value)
    },
    TemplateLiteral(node) {
      if (!node.expressions.length) checkId(node.quasis[0].value.cooked ?? node.quasis[0].value.raw)
    },
  }).visit(program)
  return paths
}

test('client history exports only historyMasks', () => {
  const file = 'packages/core/src/history-sets.ts'
  const { staticExports } = parseSync(file, fs.readFileSync(file, 'utf8')).module
  assert.deepEqual(
    staticExports.flatMap((item) => item.entries.map((entry) => entry.exportName.name)),
    ['historyMasks'],
  )
})

test('web, core and scripts only import guide data at input boundaries', () => {
  const boundaries = new Set([
    'packages/core/src/manifest-data.ts',
    'packages/core/src/save.ts',
    'scripts/planner/guide-loader.ts',
    'packages/web/src/steam-achievements.ts',
    'packages/web/src/data.ts',
    'packages/web/src/i18n.ts',
  ])
  const wrappers = new Set(
    [...boundaries, 'packages/web/src/manifest.ts'].filter((file) => file.startsWith('packages/')),
  )
  function check(file: string, source?: string) {
    for (const { path, typeOnly } of imports(file, source)) {
      const specifier = path.split(/[?#]/)[0]
      let target: string
      if (specifier.startsWith('.')) target = posix.join(posix.dirname(file), specifier)
      else if (specifier.startsWith('@clannad/core/'))
        target = posix.normalize(specifier.replace('@clannad/core/', 'packages/core/src/'))
      else if (file.startsWith('packages/web/') && specifier.startsWith('@/'))
        target = posix.join('packages/web/src', specifier.slice(2))
      else continue
      if (file.startsWith('packages/') && !typeOnly)
        assert.ok(!target.startsWith('scripts/'), 'Build script import in ' + file)
      if (target.startsWith('data/')) assert.ok(boundaries.has(file), 'Raw guide import in ' + file)
      if (file.startsWith('scripts/')) {
        assert.ok(!wrappers.has(target.replace(/\.[jt]s$/, '') + '.ts'), 'Browser boundary in ' + file)
      }
    }
  }
  for (const file of [
    ...sourceFiles('packages/web/src'),
    ...sourceFiles('packages/core/src'),
    ...sourceFiles('scripts'),
  ]) {
    if (!file.startsWith('scripts/') || !file.endsWith('.test.ts')) check(file)
  }
  const catalog = 'packages/web/src/catalog.ts'
  const dynamic = "import('../../../scripts/planner/history-diagram.ts')"
  for (const file of ['packages/web/src/sw.ts', 'packages/core/src/history-sets.ts'])
    assert.throws(() => check(file, dynamic), /Build script import/)
  for (const source of [
    'import(`../../../scripts/planner/${name}.ts`)',
    "import('@/../../../scripts/planner/history-diagram.ts')",
    "import { historyDiagram } from '../../../scripts/planner/history-diagram.ts'",
    "import { type Catalog, schema } from '../../../scripts/planner/catalog-schema.ts'",
    "import '../../../scripts/planner/history-diagram.ts'",
    "export * from '../../../scripts/planner/history-diagram.ts'",
    "export { historyDiagram } from '../../../scripts/planner/history-diagram.ts'",
    "require('../../../scripts/planner/history-diagram.ts')",
    "import.meta.glob('../../../scripts/planner/*.ts')",
    "import.meta.glob(['./*.ts', '../../../scripts/planner/*.ts'])",
  ])
    assert.throws(() => check(catalog, source), /Build script import/)
  for (const source of [
    "import type { Catalog } from '../../../scripts/planner/catalog-schema.ts'",
    "import { type Catalog } from '../../../scripts/planner/catalog-schema.ts'",
    "export type { Catalog } from '../../../scripts/planner/catalog-schema.ts'",
    "export { type Catalog } from '../../../scripts/planner/catalog-schema.ts'",
    "type Catalog = import('../../../scripts/planner/catalog-schema.ts').Catalog",
  ])
    check(catalog, source)
  assert.throws(() => check('scripts/web/build.ts', "import('../../data/menus.json')"), /Raw guide import/)
  assert.throws(
    () => check('scripts/web/build.ts', "export * from '../../packages/web/src/manifest'"),
    /Browser boundary/,
  )
  assert.throws(
    () => check('packages/core/src/option-events.ts', "import manifest from '../../../data/manifest.json'"),
    /Raw guide import/,
  )
  for (const source of [
    "type T = import('../../data/menus.json').T",
    "import data = require('../../data/menus.json')",
    "require('../../data/menus.json')",
    "import.meta.glob('../../data/*.json')",
    'import(`../../data/${name}.json`)',
  ])
    assert.throws(() => check('scripts/web/build.ts', source), /Raw guide import/)
  assert.throws(() => check('packages/core/src/example.ts', 'const apr15_0020 = 1'), /Hardcoded guide node/)
  assert.throws(() => check('packages/core/src/example.ts', "const id = 'apr15_0020'"), /Hardcoded guide node/)
})

test('Lean scripts and core stay independent of web and covered by Lean verification', () => {
  function dependencies(file: string) {
    const local: string[] = []
    for (const { path } of imports(file)) {
      if (file.startsWith('packages/core/')) {
        assert.ok(
          path === 'zod' || path.startsWith('.') || path.startsWith('@clannad/core/'),
          'External core dependency: ' + path,
        )
      }
      if (path.startsWith('node:')) continue
      if (!path.startsWith('.') && !path.startsWith('@clannad/core/')) {
        const installed = createRequire(resolve(file)).resolve(path)
        assert.match(localeKey(installed), /\/node_modules\//)
        continue
      }
      const base = path.startsWith('.')
        ? posix.join(posix.dirname(file), path)
        : path.replace('@clannad/core/', 'packages/core/src/')
      const target = ['', '.ts', '.tsx', '.json', '/index.ts', '/index.tsx']
        .map((suffix) => base + suffix)
        .find((name) => fs.statSync(name, { throwIfNoEntry: false })?.isFile())
      assert.ok(target, 'Unresolved import in ' + file + ': ' + path)
      if (file.startsWith('packages/core/')) {
        assert.match(target, /^(packages\/core\/src\/|data\/.*\.json$)/)
      }
      local.push(target)
    }
    return local
  }
  const core = new Map(sourceFiles('packages/core/src').map((file) => [file, dependencies(file)]))
  const workflow = fs.readFileSync('.github/workflows/verify-lean.yml', 'utf8')
  assert.match(workflow, /pull_request:\s+paths: \*verification-inputs/)
  const block = workflow.match(/paths: &verification-inputs\n((?: +-[^\n]+\n)+)/)
  assert.ok(block)

  // Discover entry points independently of the paths being checked.
  const scripts = /scripts\/[A-Za-z0-9._/-]+\.ts\b/g
  const closure = new Set(workflow.replace(block[0], '').match(scripts) ?? [])
  for (const file of fs.globSync('formal/**/*.lean')) {
    for (const script of fs.readFileSync(file, 'utf8').match(scripts) ?? []) closure.add(script)
  }
  assert.ok(closure.has('scripts/planner/export-planner-graph.ts'))
  assert.ok(closure.has('scripts/planner/planner-negative.ts'))
  const dataInputs = new Set([...guideInputs, ...fs.globSync('data/steam/*/*.json').map(localeKey)])
  for (const file of closure) {
    if (dataInputs.has(file)) continue
    assert.match(file, /^(scripts\/planner|packages\/core)\//, 'Unexpected Lean dependency: ' + file)
    if (file.endsWith('.json')) continue
    for (const target of core.get(file) ?? dependencies(file)) closure.add(target)
  }
  for (const name of fs.readdirSync('scripts/planner', { recursive: true, encoding: 'utf8' })) {
    const file = 'scripts/planner/' + localeKey(name)
    if (fs.statSync(file).isFile()) assert.ok(closure.has(file), 'Unused planner file: ' + file)
  }

  const paths = block[1]
    .trimEnd()
    .split('\n')
    .map((line) => line.trim().slice(2))
  const covered = (file: string, patterns: string[]) => patterns.some((pattern) => matchesGlob(file, pattern))
  function checkCoverage(patterns: string[]) {
    for (const file of [...closure, ...dataInputs]) assert.ok(covered(file, patterns), 'Missing Lean input: ' + file)
    for (const path of patterns) {
      if (path.startsWith('scripts/')) assert.equal(path, 'scripts/planner/**')
      assert.doesNotMatch(path, /^(packages\/)?web\//)
    }
  }
  checkCoverage(paths)
  assert.throws(
    () => checkCoverage(paths.filter((path) => path !== 'scripts/planner/**')),
    /Missing Lean input: scripts\/planner\//,
  )
  for (const file of [
    'packages/web/src/layout.ts',
    'packages/web/src/SiteShell.tsx',
    'packages/web/src/worker.ts',
    'packages/web/src/agent-http.ts',
    'packages/web/vite.config.ts',
    'scripts/test/regressions.test.ts',
    'scripts/web/generate-guide.ts',
    'scripts/web/check-geometry.ts',
    '.oxlintrc.json',
    '.oxfmtrc.json',
    'package.json',
    'pnpm-lock.yaml',
    'pnpm-workspace.yaml',
    'data/provenance/example.json',
    'data/steam/README.md',
  ])
    assert.ok(!covered(file, paths), 'Unrelated Lean input: ' + file)
})

test('permuting event marks and their bit vectors preserves attribution and all search documents', () => {
  const reversed = loadGuide((file) => {
    const raw = readGuideJson(file)
    if (file === 'manifest.json') (raw as typeof guide.manifest).assets!.eventMarks!.reverse()
    if (file.startsWith('sections/'))
      for (const { comment } of (raw as NeutralSection).nodes) {
        if (!comment) continue
        comment.events.reverse()
        for (const group of comment.optionGroups) group.events.reverse()
      }
    return raw
  })
  const marks = (source: typeof guide) => {
    const id = 'public/apr-15'
    const section = localizeSection(source.sections.get(id)!, source.chunkValues('en', 'sections/' + id))
    return buildOptionAttribution(section, source.manifest.assets!.eventMarks!).eventMarksByNode
  }
  assert.deepEqual(marks(reversed).get('apr15_0040'), ['Basketball'])
  assert.deepEqual(marks(reversed), marks(guide))
  assert.deepEqual(generateSearchIndexes(reversed), generateSearchIndexes(guide))
})

test('watchers replay startup edits and track later UI message changes', async (t) => {
  const root = fs.mkdtempSync(join(tmpdir(), 'guide-watch-'))
  t.after(() => fs.rmSync(root, { recursive: true }))
  for (const dir of ['data', 'packages/web/messages']) fs.cpSync(dir, join(root, dir), { recursive: true })
  const output = join(root, 'packages/web/src/generated')
  const extra = join(root, 'data/sections/extra.json')
  fs.writeFileSync(extra, '{}')
  assert.throws(() => loadGuide(pathToFileURL(join(root, 'data') + '/')), /unexpected section extra.json/)
  fs.unlinkSync(extra)
  const title = join(root, 'data/locales/en/sections/public/apr-23.json')
  const messages = join(root, 'packages/web/messages/en.json')
  const read = (file: string) => JSON.parse(fs.readFileSync(file, 'utf8'))
  let initial = true
  const close = watchGuide(pathToFileURL(root + '/'), (snapshot, directory, compile, messageRoot) => {
    assert.equal(directory, output)
    if (initial) {
      initial = false
      const chunk = read(title)
      chunk.values['node.apr23_1100.text'] = 'Startup edit'
      fs.writeFileSync(title, JSON.stringify(chunk))
    }
    generateGuide(snapshot, directory, compile, messageRoot)
  })
  t.after(close)
  const label = () => read(join(output, 'node-index-en.json')).apr23_1100.text
  assert.notEqual(label(), 'Startup edit')
  await t.waitFor(() => assert.equal(label(), 'Startup edit'), { timeout: 30000 })
  fs.writeFileSync(messages, JSON.stringify({ ...read(messages), ui_steam: 'Later edit' }))
  await t.waitFor(() => assert.equal(read(join(output, 'guide-search-en.json')).achievementLabel, 'Later edit'), {
    timeout: 30000,
  })
})

test('guide generation updates cross-section labels, preserves unchanged files and prunes stale files', (t) => {
  const root = fs.mkdtempSync(join(tmpdir(), 'guide-generated-'))
  t.after(() => fs.rmSync(root, { recursive: true }))
  const compile = createPlannerCache()
  generateGuide(guide, root, compile)
  const original = compile(guide)
  const unchanged = join(root, 'node-index-ja.json')
  const changed = join(root, 'locales/en/sections/nagisa.json')
  const stale = join(root, 'locales/en/sections/obsolete.json')
  fs.writeFileSync(stale, '{}')
  fs.utimesSync(unchanged, 1, 1)
  fs.utimesSync(changed, 1, 1)
  const before = fs.statSync(unchanged)
  const previous = fs.statSync(changed)
  const edited = loadGuide((file) => {
    const data = readGuideJson(file)
    if (file === 'locales/en/sections/public/apr-23.json') {
      ;(data as { values: Record<string, string> }).values['node.apr23_1100.text'] = 'Edited label'
    }
    return data
  })
  generateGuide(edited, root, compile)
  assert.equal(compile(edited), original)
  const clean = fs.mkdtempSync(join(tmpdir(), 'guide-clean-'))
  t.after(() => fs.rmSync(clean, { recursive: true }))
  generateGuide(edited, clean)
  const files = (dir: string) =>
    fs
      .readdirSync(dir, { recursive: true, encoding: 'utf8' })
      .filter((name) => fs.statSync(join(dir, name)).isFile())
      .sort()
  assert.deepEqual(files(root), files(clean))
  for (const name of files(clean))
    assert.deepEqual(fs.readFileSync(join(root, name)), fs.readFileSync(join(clean, name)), name)
  assert.equal(fs.statSync(unchanged).mtimeMs, before.mtimeMs)
  assert.equal(fs.statSync(unchanged).ino, before.ino)
  assert.notEqual(fs.statSync(changed).mtimeMs, previous.mtimeMs)
  assert.equal(JSON.parse(fs.readFileSync(changed, 'utf8')).externalLabels.apr23_1100.text, 'Edited label')
  assert.equal(fs.existsSync(stale), false)
})

test('every structural planner input invalidates the cached planner and skip paths', () => {
  const compile = createPlannerCache()
  const source = loadGuide()
  let previous = compile(source)
  for (const [name, change] of [
    [
      'sections',
      () => {
        source.sections.get('public/apr-15')!.subtitle += '!'
      },
    ],
    ['menus', () => source.menuTable.bindings.reverse()],
    ['save-bindings', () => source.saves.targets.reverse()],
    ['steam-achievements', () => source.achievements.reverse()],
    ['planner-preferences', () => source.preferences.explore.reverse()],
    [
      'skipCauses',
      () => {
        source.skipCauses.causes = Object.fromEntries(Object.entries(source.skipCauses.causes).reverse())
      },
    ],
    ['manifest', () => source.manifest.assets!.eventMarks!.reverse()],
  ] as const) {
    change()
    const next = compile(source)
    assert.notEqual(next.planner, previous.planner, name)
    assert.notEqual(next.paths, previous.paths, name)
    previous = next
  }
})

function localeKey(file: string) {
  return file.replaceAll('\\', '/')
}

test('Windows locale paths resolve nested section keys', () => {
  const file = localeKey('sections\\public\\apr-14.json')
  assert.equal(file, 'sections/public/apr-14.json')
  assert.equal(readLocale('en', file).values, guide.chunkValues('en', 'sections/public/apr-14'))
})

function readLocale(lang: string, file: string) {
  return { values: guide.chunkValues(lang, file.slice(0, -5)) }
}

const liveChoices = new Set(
  boundMenus(menuTable)
    .filter((menu) => menu.role === 'live-choice')
    .map((menu) => menu.parentId),
)

let plannerData: ReturnType<typeof generatePlanner> | undefined
function getPlannerData() {
  return (plannerData ??= generatePlanner(guide))
}

const sections = [...guide.sections.values()]
const searchIndexes = generateSearchIndexes(guide)
const searchers = {
  zh: createSearcher(searchIndexes.zh),
  en: createSearcher(searchIndexes.en),
  ja: createSearcher(searchIndexes.ja),
}

function searchableCopy(doc: SearchDoc): string {
  return [doc.text, ...(doc.fields ?? []).map((field) => field.text)].join('\n')
}

function rejectGuide(file: string, replacement: unknown, reason: RegExp) {
  assert.throws(() => loadGuide((path) => (path === file ? replacement : readGuideJson(path))), reason)
}

test('planner preferences require distinct live choices, targets and all School Life clears', () => {
  const { preferred, explore, schoolOrder } = guide.preferences
  function reject(change: Partial<typeof guide.preferences>, reason: RegExp) {
    rejectGuide('planner-preferences.json', { ...guide.preferences, ...change }, reason)
  }
  rejectGuide('planner-preferences.json', { ...guide.preferences, extra: true }, /extra/)
  for (const id of ['missing', 'apr14_0020', 'after_story_1860'])
    reject({ preferred: [id] }, /Invalid preferred choice/)
  reject({ preferred: [...preferred, preferred[0]] }, /Duplicate preferred/)
  reject({ preferred: ['apr14_0030', 'apr14_0040'] }, /Conflicting preferences/)
  reject({ preferred: ['apr26_0240', 'gunfight_0320'] }, /Conflicting preferences/)
  reject({ preferred: ['apr25_0220', 'kappei_0130'] }, /Conflicting preferences/)
  reject({ preferred: ['apr26_0240', 'gunfight_0310'] }, /Conflicting preferences/)
  for (const id of ['missing', 'apr14_0040', 'apr20_0780']) reject({ explore: [id] }, /Invalid explore target/)
  reject({ explore: [...explore, explore[0]] }, /Duplicate explore/)
  for (const flag of [999, 7, 20, 32, 43]) reject({ schoolOrder: [...schoolOrder, flag] }, /Invalid school flag/)
  reject({ schoolOrder: [...schoolOrder, schoolOrder[0]] }, /Duplicate schoolOrder/)
  reject({ schoolOrder: schoolOrder.slice(1) }, /Missing school flags/)
})

test('event requirements and the masked RealLive ending require save bindings', () => {
  const { events, targets } = guide.saves
  const section = structuredClone(guide.sections.get('fuuko')!)
  Object.assign(section.edges[0], { progressRequirement: { kind: 'event', key: 'unbound' } })
  rejectGuide('sections/fuuko.json', section, /progressRequirement/)
  rejectGuide('save-bindings.json', { ...guide.saves, events: events.slice(1) }, /Unbound event requirement/)
  rejectGuide(
    'save-bindings.json',
    { ...guide.saves, targets: targets.filter((t) => t.id !== guide.saveEnding) },
    /Expected one masked RealLive ending/,
  )
})

test('a binding prompt cannot replace the required visible physical menu prompt', () => {
  const table = structuredClone(menuTable)
  const binding = table.bindings.find((b) => b.promptId)!
  delete table.menus[binding.scriptMenuId].promptId
  rejectGuide('menus.json', table, /missing promptId on visible menu/)
})

test('physical and scoped prompts require their own script coordinates', () => {
  for (const override of [false, true]) {
    const table = structuredClone(menuTable)
    const binding = table.bindings.find((b) => b.promptId)!
    const target = override ? binding : table.menus[binding.scriptMenuId]
    delete target.promptSource
    rejectGuide('menus.json', table, /expected paired promptId and promptSource/)
  }
})

test('node indexes follow the manifest and retain displayed owners across localized references', () => {
  const ids = guide.manifest.routes.flatMap((route) =>
    route.sections.flatMap(({ sectionId }) => guide.sections.get(sectionId)!.nodes.map((n) => n.id)),
  )
  for (const lang of searchLocales) {
    const index = buildNodeIndex(lang)
    assert.deepEqual(Object.keys(index), ids)
    for (const section of sections) {
      for (const node of section.nodes) {
        const source = node.choiceRef ?? { sectionId: section.sectionId, nodeId: node.id }
        const text = guide.chunkValues(lang, 'sections/' + source.sectionId)['node.' + source.nodeId + '.text']
        const values = guide.chunkValues(lang, 'sections/' + section.sectionId)
        const prefix = 'node.' + node.id + '.'
        const safeTag = values[prefix + 'safeTag']
        const guideNote = values[prefix + 'guideNote']
        const spoilerNote = values[prefix + 'spoilerNote']
        const spoilerBadges = node.routeBadges.filter((b) => b.spoiler).map((b) => b.key)
        assert.deepEqual(index[node.id], {
          sectionId: section.sectionId,
          text,
          ...(node.spoiler && { spoiler: true }),
          ...(safeTag && { endingMeta: guideNote ? { safeTag, guideNote } : { safeTag, spoilerNote } }),
          ...(spoilerBadges.length ? { spoilerBadges } : {}),
        })
      }
    }
  }
})

test('checked loader rejects a dangling choiceRef', () => {
  const section = structuredClone(sections.find((s) => s.nodes.some((n) => n.choiceRef))!)
  section.nodes.find((n) => n.choiceRef)!.choiceRef!.nodeId = 'missing'
  rejectGuide('sections/' + section.sectionId + '.json', section, /dangling choiceRef/)
})

test('checked loader rejects missing and blank localized textId values', () => {
  const file = 'locales/en/sections/' + sections[0].sectionId + '.json'
  const chunk = readGuideJson(file) as { values: Record<string, string> }
  const key = sections[0].nodes[0].textId
  delete chunk.values[key]
  rejectGuide(file, chunk, /missing or blank en textId/)
  chunk.values[key] = '   '
  rejectGuide(file, chunk, /missing or blank en textId/)
})

test('checked loader rejects a cross-locale node ID mismatch', () => {
  const file = 'locales/ja/sections/' + sections[0].sectionId + '.json'
  const chunk = readGuideJson(file) as { values: Record<string, string> }
  chunk.values['node.unknown.text'] = 'extra'
  rejectGuide(file, chunk, /locale key mismatch/)
})

test('checked loader rejects a duplicate node ID across sections', () => {
  const section = structuredClone(sections[1])
  section.nodes[0].id = sections[0].nodes[0].id
  rejectGuide('sections/' + section.sectionId + '.json', section, /duplicate node ID/)
})

test('checked loader rejects an invalid menu role', () => {
  const table = structuredClone(menuTable)
  Object.assign(table.bindings[0], { role: 'unknown' })
  rejectGuide('menus.json', table, /"role"/)
})

test('checked loader rejects a gapped choice.index', () => {
  const table = structuredClone(menuTable)
  Object.values(table.menus)[0].choices[1].index++
  rejectGuide('menus.json', table, /non-contiguous choice.index/)
})

test('checked loader rejects a choice binding arity mismatch', () => {
  const table = structuredClone(menuTable)
  table.bindings[0].choiceNodes.pop()
  rejectGuide('menus.json', table, /choice binding arity mismatch/)
})

test('route entries qualify dates and chapter transitions distinguish destinations', () => {
  const bareDate = /^(?:\d{1,2}月\d{1,2}日|[A-Za-z]+ \d{1,2})$/
  for (const lang of searchLocales) {
    const index = buildNodeIndex(lang)
    for (const { sectionId, nodes } of sections) {
      const destinations = new Map<string, string>()
      for (const node of nodes) {
        if (node.dateRole !== 'entry') continue
        const title = index[node.id].text
        if (!sectionId.startsWith('public/')) assert.doesNotMatch(title, bareDate, lang + ' ' + node.id)
        destinations.set(title, sectionId)
      }
      for (const { kind, target } of nodes.flatMap((node) => node.jumps)) {
        if (kind !== 'transition') continue
        const label = index[target.nodeId].text
        const previous = destinations.get(label)
        if (previous) assert.equal(previous, target.sectionId, lang + ' ' + sectionId + ' · ' + label)
        destinations.set(label, target.sectionId)
      }
    }
  }
})

function commentContext(lang: (typeof searchLocales)[number]) {
  const parents = choiceParents(menuTable)
  const index = buildNodeIndex(lang)
  const nodeIndex = new Map(Object.entries(index).map(([id, entry]) => [id, { ...entry, parentId: parents.get(id) }]))
  const core = readLocale(lang, 'core.json').values
  return { lang, nodeIndex, core, routeText: routeTextResolver(core) }
}

test('reading links qualify ambiguous labels unless adjacent text names the section', () => {
  const refs = ['a', 'b', 'c'].map((sectionId) => ({
    kind: 'node' as const,
    sectionId,
    nodeId: sectionId + '_0010',
    color: 'red' as const,
  }))
  const segments = parseSelectTemplate('April 20: {0}, {1}, {2} on April 22.', refs, () => 'Stay')
  const titles = new Map([
    ['a', 'April 20'],
    ['b', 'April 21'],
    ['c', 'April 22'],
  ])
  const reading = qualifyCommentLinks(segments, (id) => titles.get(id)!)
  assert.equal(selectSegmentText(reading), 'April 20: Stay, April 21 · Stay, Stay on April 22.')
  assert.equal(selectSegmentText(segments), 'April 20: Stay, Stay, Stay on April 22.')
  const sameSection = parseSelectTemplate('{0} or {0}', refs, () => 'Stay')
  assert.deepEqual(
    qualifyCommentLinks(sameSection, (id) => titles.get(id)!),
    sameSection,
  )
})

test('short dates qualify only the matching day of an ambiguous pair', () => {
  const refs = [23, 24].map((day) => ({
    kind: 'node' as const,
    sectionId: 'public/apr-' + day,
    nodeId: 'day' + day,
    color: 'blue' as const,
  }))
  for (const date of ['24日', '24日の', '4/24', 'Apr 24', 'April 24', '24th']) {
    const segments = parseSelectTemplate('{0} or ' + date + ' {1}', refs, () => 'X')
    const parts = qualifyCommentLinks(segments, (id) => '4月' + id.slice(-2) + '日')
    assert.deepEqual(
      parts.filter((p) => p.kind === 'ref').map((p) => p.text),
      ['4月23日 · X', 'X'],
    )
  }
})

test('planner exit labels match every uncarded live menu exit in each locale', () => {
  const exits = boundMenus(menuTable)
    .filter((menu) => menu.role === 'live-choice')
    .flatMap((menu) => menu.choices.filter((choice) => !choice.nodeId && choice.outcome?.kind === 'exit'))
  assert.ok(exits.length)
  for (const key of searchLocales) {
    const lang = languageFromPrefix(key)!
    const ui = JSON.parse(fs.readFileSync('packages/web/messages/' + lang + '.json', 'utf8'))
    const { values } = readLocale(key, 'menus.json')
    for (const exit of exits) {
      assert.ok(exit.textId && values[exit.textId])
      assert.equal(ui.ui_plan_menu_exit, values[exit.textId], lang)
    }
  }
})

test('hidden physical menus cannot contribute live choices', () => {
  const binding = menuTable.bindings.find((menu) => menu.role === 'live-choice')!
  const { scriptMenuId } = binding
  const table = {
    ...menuTable,
    bindings: [binding],
    menus: {
      [scriptMenuId]: { ...menuTable.menus[scriptMenuId] },
    },
  }
  assert.ok(liveChoiceNodes(table).size > 0)
  table.menus[scriptMenuId].visibility = 'hidden'
  assert.equal(liveChoiceNodes(table).size, 0)
})

test('uncarded exits use the unique unbound successor and reject ambiguity', () => {
  const menu = boundMenus(menuTable).find((menu) => menu.parentId === 'fuuko_0190')!
  const edges = guide.sections.get('fuuko')!.edges
  assert.equal(guide.exits[menu.parentId], 'fuuko_0220')
  assert.throws(() => uncardedExit(menu, [...edges, { ...edges[0], from: menu.parentId, to: 'other' }]), /unbound exit/)
  const renamed = { ...menu, parentId: 'different' }
  assert.equal(uncardedExit(renamed, [{ ...edges[0], from: renamed.parentId, to: 'next' }]), 'next')
})

test('drawer, cached reading and full Markdown agree on node facts in every locale', async (t) => {
  const server = await presentationServer()
  t.after(() => server.close())
  const { chapterMarkdown } = await server.ssrLoadModule('/src/chapter-http.server.ts')
  const { loadChapter, getCachedChapter, buildChapter } = await server.ssrLoadModule('/src/chapter-content.ts')
  const { loadNodeIndex, loadMenuTable } = await server.ssrLoadModule('/src/data.ts')
  const { skipExplanation } = await server.ssrLoadModule('/src/skip-explanation.ts')
  const { FlowchartNodeCard } = await server.ssrLoadModule('/src/flowchart-node-card.tsx')
  const { NodeDetailPanel } = await server.ssrLoadModule('/src/node-detail-panel.tsx')
  const { ChapterReading } = await server.ssrLoadModule('/src/chapter-reading.tsx')
  const { loadUi } = await server.ssrLoadModule('/src/i18n.ts')
  const { saveImportNote } = await server.ssrLoadModule('/src/progress-panel.tsx')
  const choices = liveChoiceNodes(menuTable)
  for (const { node } of guide.nodeIndex.values()) {
    const live = liveChoices.has(node.id) || choices.has(node.id)
    assert.equal(
      sourceKind(node, live),
      node.kind === 'quit' ? 'ui_source_ending' : live ? 'ui_condition_source' : 'ui_source_event',
      node.id,
    )
  }
  const liveMenus = menuTable.bindings.filter((binding) => binding.role === 'live-choice')
  const count = (text: string, token: string) => text.split(token).length - 1
  const repeated = /(\d{2})日の?\s*\[?4月\1日 · |April (\d+)\s*\[?April \2 · /i
  for (const key of searchLocales) {
    const lang = languageFromPrefix(key)!
    const ui = JSON.parse(fs.readFileSync('packages/web/messages/' + lang + '.json', 'utf8'))
    await loadUi(lang)
    const ending = guide.buildNodeIndex(key)[guide.saveEnding]
    const nodeIndex = await loadNodeIndex(lang)
    for (const spoilerShield of [true, false]) {
      const displayTitle = () => (spoilerShield ? ui.ui_spoiler_hidden : ending.text)
      assert.ok(saveImportNote({ lang, spoilerShield, displayTitle: assert.fail }).includes(ui.ui_spoiler_hidden))
      assert.ok(saveImportNote({ lang, spoilerShield, displayTitle, nodeIndex }).includes(displayTitle()))
    }
    const steamMenus = await loadMenuTable(lang)
    let optionHints = 0
    for (const { sectionId } of sections) {
      const { section, content }: { section: Section; content: ChapterContent } = await loadChapter(sectionId, lang)
      const attribution = buildOptionAttribution(section, eventMarks)
      const reading = (spoilerShield: boolean, chapter = content) =>
        renderSurface(ChapterReading, {
          chapter,
          lang,
          sectionId,
          spoilerShield,
          open: true,
        })
      const protectedHtml = reading(true)
      const full = reading(false)
      assert.equal(getCachedChapter(sectionId, lang), content)
      const response: Response = await chapterMarkdown(key, sectionId)
      assert.equal(response.status, 200)
      const output = await response.text()
      assert.doesNotMatch(output, /^\s*-\s+•/m)
      const markdown = renderChapterMarkdown(content, [])
      assert.doesNotMatch(full.replace(/<[^>]+>/g, ''), repeated)
      assert.doesNotMatch(markdown, repeated)
      // Rebuild the chapter with colliding titles, including every external target.
      if (key === 'en') {
        const copy = structuredClone(section)
        for (const node of copy.nodes) node.text = 'Collision'
        const index = new Map(
          Object.entries(buildNodeIndex(key)).map(([id, target]) => [id, { ...target, text: 'Collision' }]),
        )
        const { reading: order, attribution: events } = presentChapter(copy, eventMarks)
        const changed: ChapterContent = buildChapter(copy, order, events, lang, steamMenus, index)
        const identities = (chapter: ChapterContent) =>
          chapter.nodes.map((entry) => ({
            id: entry.id,
            notes: entry.notes.map((n) => n.id),
            groups: entry.groups.map((g) => [
              g.kind,
              g.kind === 'source' && g.label,
              g.items.map((item) => [item.id, item.parts.flatMap((p) => p.target ?? [])]),
            ]),
          }))
        assert.deepEqual(identities(changed), identities(content), sectionId)
        const links = (text: string) => [...text.matchAll(/\]\((https:[^)]+)\)/g)].map((match) => match[1])
        assert.deepEqual(links(renderChapterMarkdown(changed, [])), links(markdown))
        const hrefs = (html: string) => html.match(/href="[^"]+"/g)
        assert.deepEqual(hrefs(reading(false, changed)), hrefs(full))
        for (const node of copy.nodes) {
          const source = changed.nodes
            .find((entry) => entry.id === node.id)
            ?.groups.find((group) => group.kind === 'source')
          if (!source) continue
          const drawer = renderSurface(NodeDetailPanel, {
            data: copy,
            node,
            attribution: events,
            nodeIndex: index,
            lang,
            steamMenus,
            chapterHeading: copy.title,
            spoilerShield: false,
          })
          assert.ok(
            drawer.includes('data-target="' + source.items[0].parts[0].target!.nodeId + '"') &&
              drawer.includes(source.label),
            node.id,
          )
        }
      }
      const byId = new Map(content.nodes.map((entry) => [entry.id, entry]))
      const targets = (id: string, label: string) =>
        byId
          .get(id)!
          .groups.find((g) => g.label === label)!
          .items.flatMap((item) => item.parts.flatMap((part) => part.target?.nodeId ?? []))
      if (sectionId === 'sunohara') {
        for (const [a, b] of [
          ['sunohara_0280', 'sunohara_0290'],
          ['sunohara_0380', 'sunohara_0390'],
        ]) {
          assert.notEqual(byId.get(a)!.title, byId.get(b)!.title)
          const answers = (id: string, label: string) =>
            targets(id, label).map((to) => guide.nodeIndex.get(to)!.node.choiceRef!.nodeId)
          assert.deepEqual(answers(a, ui.ui_historical_menu_title), answers(b, ui.ui_chapter_branches))
        }
      }
      if (sectionId === 'public/apr-24') assert.notEqual(byId.get('apr24_0230')!.title, byId.get('apr24_0620')!.title)
      if (sectionId === 'nagisa') {
        const recruits = ['0520', '0600', '0670', '0780', '0860', '0930'].map((n) => 'nagisa_' + n)
        for (const id of ['nagisa_0980', 'nagisa_1100', 'nagisa_1420'])
          assert.deepEqual(targets(id, ui.ui_require).sort(), recruits)
        const second = byId.get('nagisa_1660')!.groups.find((g) => g.kind === 'case')!.items[1]
        const links = second.parts.map((part) => part.target?.nodeId)
        assert.ok(links.includes('nagisa_1100') && !links.includes('nagisa_0980'))
        assert.deepEqual(targets('nagisa_0540', ui.ui_require), ['nagisa_0330', 'nagisa_0360', 'nagisa_0550'])
      }
      const cards = new Map(section.nodes.map((node) => [node.id, node]))
      for (const entry of content.nodes) {
        const { id, groups } = entry
        const node = cards.get(id)!
        const raw = guide.nodeIndex.get(id)!.node
        const parent = cards.get(section.edges.find((edge) => edge.to === id)?.from ?? '')
        const formula = parent?.conditionFormula
        const context = node.skipBadge && formula?.kind === 'any' && formula.contextChoice
        const fallback = context && liveMenus.find((menu) => menu.choiceNodes.includes(context))?.parentId
        const skip = fallback ? { sectionId: guide.owners.get(fallback)!, nodeId: fallback } : undefined
        const expected =
          raw.choiceRef ?? raw.conditionRef ?? (parent?.kind === 'condition' ? parent.conditionRef : undefined) ?? skip
        const facts = nodeFacts(section, node, lang, { attribution, steamMenus, nodeIndex, skipExplanation })
        const rows = groups.flatMap((group) => group.items)
        const source = groups.filter((group) => group.kind === 'source')
        assert.equal(source.length, Number(!!expected), id)
        const card = markdown.split('<a id="' + id + '"></a>')[1].split('\n## ')[0]
        if (['apr18_0290', 'apr21_0590', 'apr22_0530', 'apr22_0850', 'apr23_0900', 'apr23_0930'].includes(id)) {
          const live = menusForNode(node, steamMenus.menus)
          assert.equal(live.length, ['apr18_0290', 'apr22_0850'].includes(id) ? 3 : 2, id)
          assert.ok(
            live.every((menu) => menu.variantNote),
            id,
          )
          assert.equal(new Set(live.map((menu) => menu.variantNote)).size, live.length, id)
        }
        if (key === 'en' && id === 'apr23_0930') {
          const live = menusForNode(node, steamMenus.menus)
          assert.deepEqual(live.map((m) => m.scriptMenuId).sort(), ['0423:795', '6423:1113'])
          assert.equal(new Set(live.map((m) => m.prompt)).size, 2)
        }
        if (id === 'fuuko_1690' || id === 'fuuko_1710') {
          assert.equal(count(card, ui.ui_historical_menu_title), 1)
          assert.equal(groups.filter((g) => g.label === ui.ui_historical_menu_title).length, 1)
        }
        const html = full.split('<li id="' + id + '"')[1].split('<li id="')[0]
        const drawer = renderSurface(NodeDetailPanel, {
          data: section,
          node,
          attribution,
          nodeIndex,
          lang,
          steamMenus,
          chapterHeading: section.title,
          spoilerShield: false,
        })
        assert.doesNotMatch(drawer.replace(/<[^>]+>/g, ''), repeated)
        const exported = output.split('<a id="' + id + '"></a>')[1].split('\n## ')[0]
        const title = node.comment?.title
        if (title && title !== node.text) {
          const heading = ui.ui_note_label + ' · ' + title
          assert.ok(html.includes(heading + '</h3>'), id)
          assert.ok(exported.includes('### ' + heading + '\n'), id)
          if (drawer.includes('data-note=')) assert.ok(drawer.includes(heading + '</h3>'), id)
        }
        const menus = menusForNode(node, steamMenus.menus)
        for (const menu of menus) {
          if (!menu.note || !menu.prompt) continue
          assert.ok(exported.includes('\n\n*' + menu.note.replaceAll('\n', '  \n') + '*\n\n'), id)
          assert.ok(html.includes('<em>' + menu.note.replaceAll("'", '&#x27;') + '</em>'), id)
        }
        if (node.kind === 'condition') {
          const outgoing = section.edges.filter((edge) => edge.from === id && isDrawnEdge(edge))
          if (outgoing.length) {
            const heading = '**' + ui.ui_chapter_branches + '**'
            assert.equal(count(exported, heading), 1, id)
            const list = exported.split(heading)[1].trimStart().split('\n\n')[0]
            for (const { to } of outgoing) assert.equal(count(list, '#' + to + ')'), 1, id + ' → ' + to)
            for (const menu of menus) {
              const choices = [...menu.choices].sort((a, b) => a.index - b.index).map((choice) => choice.nodeId)
              if (outgoing.every(({ to }) => choices.includes(to))) continue
              const label = menu.role === 'live-choice' ? ui.ui_game_menu_title : ui.ui_historical_menu_title
              for (const { to } of outgoing) {
                const position = choices.indexOf(to)
                if (position < 0) continue
                const prefix = label + ' · ' + (position + 1) + ' · '
                const line = list.split('\n').find((row) => row.endsWith('#' + to + ')'))
                assert.ok(line?.startsWith('- ' + prefix + '[' + byId.get(to)!.title + ']('), id + ' → ' + to)
              }
            }
          }
        }
        if (facts.explanation) {
          const description = facts.explanation.description
          assert.ok(description.endsWith(key === 'en' ? ':' : '：'), id)
          assert.ok(exported.includes(description + '\n\n- '), id)
          for (const surface of [drawer, html]) assert.ok(surface.includes(description), id)
        }
        if (id === 'apr15_0320') {
          const caution = exported.split('**' + ui.ui_caution + '**')[1].split('\n\n')[1]
          assert.deepEqual(
            caution
              .trim()
              .split('\n')
              .map((line) => count(line, '](')),
            [0, 1, 0],
          )
        }
        if (expected) {
          const target = guide.nodeIndex.get(expected.nodeId)!.node
          const label =
            target.kind === 'quit'
              ? ui.ui_source_ending
              : liveChoices.has(target.id) || choices.has(target.id)
                ? ui.ui_condition_source
                : ui.ui_source_event
          assert.deepEqual(facts.source?.target, expected)
          assert.equal(source[0].label, label, id)
          assert.deepEqual(
            source[0].items.map((row) => [row.id, row.parts[0].target]),
            [[facts.source!.id, expected]],
          )
          assert.ok(drawer.includes('data-target="' + target.id + '"') && drawer.includes(label), id)
          assert.ok(html.includes('#' + target.id + '"') && html.includes(label), id)
          assert.ok(
            card.includes('/guide-markdown/' + expected.sectionId + '#' + target.id + ')') && card.includes(label),
            id,
          )
        }
        if (raw.skippedOnly) {
          assert.equal(source[0].items[0].parts[0].target?.nodeId, parent!.conditionRef?.nodeId)
          const slots = cardSlots(section, node, attribution)
          const chart = renderSurface(FlowchartNodeCard, { slots, lang, kind: visualKind(facts.model, node) })
          for (const surface of [chart, drawer]) assert.ok(surface.includes(ui.ui_untrigger), id)
          assert.ok(entry.title.includes(ui.ui_untrigger), id)
          for (const surface of [drawer, html, card]) assert.ok(surface.includes(ui.ui_skip_heading), id)
        }
        for (const jump of raw.jumps) {
          if (jump.kind !== 'retry') continue
          const to = jump.target.nodeId
          assert.equal(count(html, '#' + to + '"'), 1, id)
          assert.equal(count(card, '#' + to + ')'), 1, id)
          assert.equal(count(drawer, 'data-retry-target="' + to + '"'), 1, id)
          for (const edge of section.edges.filter((e) => e.from === id && isDrawnEdge(e))) {
            assert.ok(drawer.includes('data-target="' + edge.to + '"'), id + ' → ' + edge.to)
          }
        }
        if (node.returnsToReducedMenu) {
          const destinations = [parent!.id, ...section.edges.filter((e) => e.from === id).map((e) => e.to)]
          const returns = groups.find((g) => g.items.some((item) => item.id === facts.reduced!.id))!
          assert.deepEqual(
            returns.items.map((row) => row.parts.at(-1)?.target?.nodeId),
            destinations,
          )
          for (const to of destinations) {
            assert.ok(
              drawer.includes('data-target="' + to + '"') &&
                html.includes('#' + to + '"') &&
                card.includes('#' + to + ')'),
            )
          }
        }
        const hint = Number(!!raw.comment?.selectId)
        if (raw.kind === 'option') optionHints += hint
        assert.equal(count(html, ui.ui_choice_hint), hint, id)
        assert.equal(count(card, '**' + ui.ui_choice_hint + '**'), hint, id)
        const borrowed =
          raw.kind === 'option' &&
          parent &&
          liveChoices.has(parent.id) &&
          guide.nodeIndex.get(parent.id)!.node.comment?.selectId
        assert.equal(count(drawer, ui.ui_choice_hint), hint + Number(!!borrowed), id)
        const ownedNotes = [...(node.asideNotes ?? []), ...(node.comment?.summary ? [node.comment.summary] : [])]
        assert.deepEqual(
          entry.notes.filter((n) => n.visibility === 'public' && !n.id.endsWith(':guideNote')).map((n) => n.text),
          ownedNotes,
          id,
        )
        assert.equal(groups.filter((g) => g.kind === 'caution').length, Number(!!node.comment?.caution), id)
        assert.deepEqual(
          groups.filter((g) => g.kind === 'select').flatMap((g) => g.items.map((i) => i.id)),
          facts.hint ? [facts.hint.id] : [],
        )
        for (const rule of facts.rules ?? []) {
          assert.equal(rows.filter((row) => row.id === rule.id).length, 1)
          if (raw.conditionFormula) assert.notEqual(rule.kind, 'exclude')
        }
        if (raw.conditionFormula) {
          assert.ok(!groups.some((g) => g.kind === 'exclude') && !card.includes('**' + ui.ui_exclude + '**'))
          for (const rule of facts.rules!) {
            assert.equal(count(drawer, 'data-rule="' + rule.id + '"'), 1, id)
            for (const segment of rule.segments) {
              if (segment.kind !== 'ref' || segment.ref.kind !== 'node') continue
              const to = segment.ref.nodeId
              assert.ok(
                html.includes('#' + to + '"') && card.includes('#' + to + ')') && drawer.includes('node=' + to),
                id,
              )
            }
          }
        }
        const meta = guide.buildNodeIndex(key)[id].endingMeta!
        assert.equal(facts.notes.length, Number(!!meta), id)
        for (const note of facts.notes) {
          const protectedNote = !!meta.spoilerNote
          assert.equal(note.text, meta.spoilerNote ?? meta.guideNote)
          assert.equal(note.visibility, protectedNote ? 'spoilerProtected' : 'public')
          assert.equal(entry.notes.filter((n) => n.id === note.id).length, 1)
          const escaped = note.text.replaceAll('&', '&amp;').replaceAll("'", '&#x27;').replaceAll('"', '&quot;')
          assert.equal(count(drawer, escaped), 1, id)
          assert.equal(count(html, escaped), 1, id)
          assert.equal(
            count(protectedHtml.split('<li id="' + id + '"')[1].split('<li id="')[0], escaped),
            Number(!protectedNote),
            id,
          )
          assert.equal(count(card.replace(/\\([_*])/g, '$1'), note.text), 1, id)
        }
      }
    }
    assert.equal(optionHints, 6)
  }
})

test('localized exits fall back only for missing destinations and variants follow choice indices', () => {
  const choices = [0, 1].map((index) => ({
    index,
    serial: String(index),
    textId: 'option',
    outcome: { kind: 'exit' as const, textId: 'exit' },
  }))
  const {
    menus: [menu],
  } = localizeMenus(
    {
      menus: {
        m: {
          scene: 'scene',
          menuLine: 1,
          choices,
          variants: [{ id: 'v', partnerId: 'partner', active: true, choices: [...choices].reverse() }],
        },
      },
      bindings: [{ scriptMenuId: 'm', parentId: 'menu', role: 'live-choice', choiceNodes: [null, 'bound'] }],
      nodes: {},
    },
    { option: 'Leave', exit: 'Next day', partner: 'Partner' },
    undefined,
    { menu: 'next' },
  )
  assert.deepEqual(
    menu.choices.map((c) => c.nodeId),
    ['next', 'bound'],
  )
  assert.deepEqual(
    menu.variants![0].choices.map((c) => c.nodeId),
    ['bound', undefined],
  )
})

test('conditions borrow a live menu as history only when no own menu is visible', () => {
  const node = {
    id: 'check',
    kind: 'condition',
    text: '',
    routeBadges: [],
    jumps: [],
    conditionRef: { sectionId: 'earlier', nodeId: 'source' },
  }
  const live: SteamMenu = {
    scriptMenuId: 'm',
    parentId: 'source',
    role: 'live-choice',
    choices: [{ index: 0, text: 'Go' }],
  }
  const own = { ...live, parentId: node.id, role: 'historical-choice' }
  assert.deepEqual(menusForNode(node, [live, { ...own, choices: [] }]), [{ ...live, role: 'historical-choice' }])
  assert.deepEqual(menusForNode(node, [live, own]), [own])
  assert.equal(live.role, 'live-choice')
})

test('bound menus preserve localized prompts and conditions show the matching choice history', () => {
  const bindings = boundMenus(menuTable)
  const contents = ({ prompt, choices }: SteamMenu) => ({
    prompt,
    choices: choices.map(({ text, nodeId }) => ({ text, nodeId })),
  })
  for (const lang of searchLocales) {
    const context = commentContext(lang)
    const { values } = readLocale(lang, 'menus.json')
    const { menus } = localizeMenus(menuTable, values, context.nodeIndex, guide.exits)
    function checkPrompt(prompt: string | undefined, promptId: string | undefined, source: string) {
      assert.equal(prompt, promptId ? values[promptId] : undefined, source)
      if (promptId) {
        assert.ok(prompt && prompt.trim(), source)
        assert.doesNotMatch(prompt, /[\r\n�]/, source)
      }
    }
    assert.equal(menus.length, bindings.length, lang)
    for (const menu of menus) {
      const source = lang + '/' + menu.parentId + ' ' + menu.scriptMenuId
      const script = menuTable.menus[menu.scriptMenuId]
      checkPrompt(menu.prompt, bindings[menus.indexOf(menu)].promptId, source)
      for (const variant of script.variants ?? []) {
        const localized = menu.variants?.find((item) => item.id === variant.id)
        assert.ok(localized, source + ' ' + variant.id)
        checkPrompt(localized.prompt, variant.promptId, source + ' ' + variant.id)
      }
      assert.ok(menu.choices.length, source)
      for (const choice of menu.choices) assert.ok(choice.text.trim(), source + ' choice ' + choice.index)
    }
    const visible = menus.filter(menuHasVisibleDetails)
    for (const section of sections) {
      const copy = readLocale(lang, 'sections/' + section.sectionId + '.json')
      for (const node of localizeSection(section, copy.values, context).nodes) {
        if (node.kind !== 'condition') continue
        const own = visible.filter((menu) => menu.parentId === node.id)
        const source = visible.filter(
          (menu) => menu.parentId === node.conditionRef?.nodeId && menu.role === 'live-choice',
        )
        const expected = deduplicateVisibleMenus(
          own.length ? own : source.map((menu) => ({ ...menu, role: 'historical-choice' })),
        ).map(contents)
        const history = menusForNode(node, menus)
        const label = lang + '/' + node.id
        if (own.length || source.length) assert.ok(history.length, label)
        for (const menu of history) assert.notEqual(menu.role, 'live-choice', label)
        assert.deepEqual(history.map(contents), expected, label)
      }
    }
  }
})

test('menu deduplication ignores source metadata and preserves every visible difference', () => {
  const choice = { index: 0, text: 'Go', nodeId: 'a' }
  const other = { index: 1, text: 'Stay', nodeId: 'b' }
  const variant = { id: 'v', active: false, partner: 'A', choices: [choice, other] }
  const menu: SteamMenu = {
    scriptMenuId: 'first',
    parentId: 'parent',
    role: 'live-choice',
    choices: [choice, other],
    variants: [variant],
  }
  const duplicate = {
    ...menu,
    scriptMenuId: 'second',
    note: '',
    choices: [other, choice],
    variants: [{ ...variant, id: 'other', choices: [other, choice] }],
  }
  const kept = deduplicateVisibleMenus([menu, duplicate])
  assert.equal(kept.length, 1)
  assert.equal(kept[0], menu)
  const distinct: SteamMenu[] = [
    menu,
    { ...menu, role: 'historical' },
    { ...menu, prompt: 'Where?' },
    { ...menu, note: 'Note' },
    { ...menu, variantNote: 'Variant' },
    { ...menu, choices: [{ ...choice, index: 2 }, other] },
    { ...menu, choices: [{ ...choice, text: 'Leave' }, other] },
    { ...menu, choices: [{ ...choice, nodeId: 'c' }, other] },
    { ...menu, choices: [{ ...choice, extra: true }, other] },
    { ...menu, choices: [{ ...choice, outcome: { kind: 'retry', text: 'Again' } }, other] },
    { ...menu, choices: [{ ...choice, outcome: { kind: 'conditional-retry', text: 'Again' } }, other] },
    { ...menu, choices: [{ ...choice, outcome: { kind: 'retry', text: 'Repeat' } }, other] },
    { ...menu, variants: [{ ...variant, active: true }] },
    { ...menu, variants: [{ ...variant, prompt: 'Why?' }] },
    { ...menu, variants: [{ ...variant, partner: 'B' }] },
    { ...menu, variants: [{ ...variant, choices: [{ ...choice, nodeId: 'c' }, other] }] },
  ]
  assert.deepEqual(deduplicateVisibleMenus(distinct), distinct)
})

test('search indexes comment templates and their reference targets in every chapter', () => {
  for (const lang of searchLocales) {
    const nodeIndex = buildNodeIndex(lang)
    const core = readLocale(lang, 'core.json').values
    const docs = searchIndexes[lang].docs
    const byNode = new Map(docs.map((doc) => [doc.sectionId + '/' + doc.nodeId, doc]))
    const routeText = routeTextResolver(core)
    for (const section of sections) {
      for (const node of section.nodes) {
        const comment = node.comment
        if (!comment || (!comment.selectId && !comment.selectRefs?.length)) continue
        const doc = byNode.get(section.sectionId + '/' + node.id)
        assert.ok(doc, `${lang} search doc missing ${section.sectionId}/${node.id}`)
        assert.doesNotMatch(
          searchableCopy(doc),
          /\{\d+\}|<\/?(?:blue|red)>/,
          `${lang} search doc ${section.sectionId}/${node.id} keeps template markup`,
        )
        for (const ref of comment.selectRefs ?? []) {
          const expected = ref.kind === 'node' ? nodeIndex[ref.nodeId]?.text : routeText(ref.routeId)
          assert.ok(expected, `${lang} ${section.sectionId}/${node.id} cannot resolve ${ref.kind} ref`)
          const source = ref.kind === 'node' ? ref.sectionId + '/' + ref.nodeId : 'route.' + ref.routeId
          assert.ok(
            doc.text === expected ||
              doc.fields?.some((f) => f.kind === 'reference' && f.source === source && f.text === expected),
            `${lang} search doc ${section.sectionId}/${node.id} misses resolved text ${expected}`,
          )
        }
      }
    }
  }
})

test('chapter search follows reading order and indexes events, formulas and localized notes', () => {
  const choices = liveChoiceNodes(menuTable)
  for (const lang of searchLocales) {
    const context = commentContext(lang)
    const docs = new Map(searchIndexes[lang].docs.map((doc) => [doc.nodeId, doc]))
    for (const section of sections) {
      const { values } = readLocale(lang, 'sections/' + section.sectionId + '.json')
      const localized = localizeSection(section, values, {
        ...context,
        choices,
        liveMenuIds: [...liveChoices],
      })
      const { reading, attribution } = presentChapter(localized, eventMarks)
      const chapter = searchIndexes[lang].docs.filter((doc) => doc.sectionId === section.sectionId)
      assert.deepEqual(
        chapter.map((doc) => doc.nodeId),
        reading.map((node) => node.id),
        section.sectionId,
      )
      for (const node of localized.nodes) {
        const doc = docs.get(node.id)!
        if (doc) assert.deepEqual(doc.eventMarks ?? [], attribution.eventMarksByNode.get(node.id) ?? [], node.id)
        if (node.conditionFormula) {
          const copy = searchableCopy(doc)
          assert.doesNotMatch(copy, /\{\d+\}|<\/?(?:blue|red)>/)
          for (const rule of node.formulaRules!) {
            for (const part of rule.segments) {
              if (part.kind === 'ref' && part.ref.kind === 'node')
                assert.ok(copy.includes(context.nodeIndex.get(part.ref.nodeId)!.text), node.id + ' ' + part.ref.nodeId)
            }
          }
        }
        function indexed(kind: 'comment' | 'caution' | 'note', text: string) {
          if (!text.trim() || text === doc.text) return
          assert.ok(
            doc.fields?.some((field) => field.kind === kind && field.text === text),
            lang + '/' + node.id + ' ' + kind,
          )
        }
        const comment = node.comment
        if (comment) {
          indexed('comment', comment.summary)
          indexed('comment', selectSegmentText(comment.selectSegments))
          indexed('caution', comment.cautionSegments ? selectSegmentText(comment.cautionSegments) : comment.caution)
        }
        for (const note of node.asideNotes ?? []) indexed('note', note)
        for (const row of node.formulaRules ?? []) {
          if (row.kind === 'outcome') indexed('comment', selectSegmentText(row.segments))
        }
      }
    }
  }
})

test('search preserves chapter ownership and localized and Chinese option labels with provenance', () => {
  const zh = buildNodeIndex('zh')
  for (const lang of searchLocales) {
    const index = searchIndexes[lang]
    assert.equal(index.schemaVersion, 5)
    assert.equal(index.lang, lang)
    const docs = new Map(index.docs.map((doc) => [doc.nodeId, doc]))
    assert.equal(docs.size, index.docs.length)
    for (const section of sections) {
      const options = new Set<string>()
      for (const node of section.nodes) {
        if (node.visibility !== 'hidden') assert.equal(docs.get(node.id)?.sectionId, section.sectionId, node.id)
        if (node.kind === 'option') options.add(node.id)
      }
      for (const { from, to } of section.edges) {
        const parent = docs.get(from)
        const child = docs.get(to)
        if (!parent || !child || !options.has(to)) continue
        const source = section.sectionId + '/' + to
        for (const text of new Set([child.text, zh[to].text])) {
          if (text === parent.text) continue
          assert.ok(
            parent.fields?.some((f) => f.kind === 'successor' && f.source === source && f.text === text),
            `${lang} ${from} missing successor ${source} (${text})`,
          )
        }
      }
    }
  }
})

test('menu labels resolve canonical nodes except for a retained occurrence override', () => {
  const index = new Map([
    ['apr22_0860', { text: '帮忙' }],
    ['apr24_0030', { text: '看窗外' }],
  ])
  assert.equal(resolveChoiceLabel({}, index, { nodeId: 'apr22_0860', textId: 'menu.override' }), '帮忙')
  assert.equal(
    resolveChoiceLabel({ 'menu.override': '帮他' }, index, { nodeId: 'apr22_0860', textId: 'menu.override' }),
    '帮他',
  )
  assert.equal(resolveChoiceLabel({ 'menu.shared': '去' }, index, { textId: 'menu.shared' }), '去')
  assert.equal(resolveChoiceLabel({}, index, { nodeId: 'missing' }), undefined)
})

test('comment titles fall back to the node label only when omitted', () => {
  assert.equal(resolveCommentTitle({}, {}, '帮忙'), '帮忙')
  assert.equal(
    resolveCommentTitle({ 'node.x.comment.title': '帮他' }, { titleId: 'node.x.comment.title' }, '帮忙'),
    '帮他',
  )
})

test('numbered ending full names resolve through the search index', () => {
  for (const lang of searchLocales) {
    const nodeIndex = buildNodeIndex(lang)
    const numbered = Object.entries(nodeIndex).filter(([, entry]) => numberedEndingPattern.test(entry.text))
    assert.ok(numbered.length > 0, `${lang} has numbered ending records`)
    for (const [nodeId, entry] of numbered) {
      const results = searchers[lang](entry.text)
      assert.ok(
        results.some((doc) => doc.sectionId === entry.sectionId && doc.nodeId === nodeId),
        `${lang} ${entry.text} should find ${entry.sectionId}/${nodeId}`,
      )
    }
  }
})

test('neutral search finds both Fuko truth choices and favors the affirmative choice', () => {
  const hits = searchers.en('truth')
  const affirmative = hits.findIndex((doc) => doc.sectionId === 'fuuko' && doc.nodeId === 'fuuko_0240')
  const negative = hits.findIndex((doc) => doc.sectionId === 'fuuko' && doc.nodeId === 'fuuko_0250')
  assert.ok(affirmative >= 0, 'truth should find Tell her the truth')
  assert.ok(negative > affirmative, "truth should find Don't tell her the truth below the affirmative choice")

  const explicitNegation = searchers.en("Don't tell her the truth")
  assert.equal(explicitNegation[0]?.nodeId, 'fuuko_0250')
  assert.ok(!explicitNegation.some((doc) => doc.nodeId === 'fuuko_0240'))
})

test('Spotlight ranks the playable choice before downstream checks', () => {
  const hits = searchers.zh('抱住她')
  assert.equal(hits[0].kind, 'option')
  assert.equal(hits[0].nodeId, 'apr24_0800')
  assert.equal(hits[1].nodeId, 'apr24_0780')
  assert.ok(hits.some((hit) => hit.kind === 'condition_branch'))
})

test('Spotlight pins route queries above cards and demotes condition branches', () => {
  for (const [lang, query] of [
    ['zh', '智代线'],
    ['en', 'Tomoyo route'],
    ['ja', '智代ルート'],
  ] as const) {
    const matches = searchers[lang](query)
    const { hits } = visibleResults(matches, '', false, false)
    assert.equal(hits[0].kind, 'route')
    assert.equal(hits[0].sectionId, 'tomoyo')
    assert.equal(hits[0].routeLabel, searchIndexes[lang].sections.tomoyo.route)
    assert.doesNotMatch(hits[1].kind, /^condition/)
    assert.equal(visibleResults(matches, 'condition_branch', false, false).hits[0].kind, 'condition_branch')
  }
})

test('Spotlight sorts and filters before capping and groups without losing relevance within routes', () => {
  const matches = searchers.en('Fuko')
  assert.ok(matches.length > 60)
  const ranked = matches.slice(0, 60)
  assert.deepEqual(visibleResults(matches, '', false, false).hits, ranked)
  const story = visibleResults(matches, '', true, false)
  assert.deepEqual(story.hits, [...matches].sort((a, b) => a.order - b.order).slice(0, 60))
  const events = matches.filter((hit) => hit.kind === 'event')
  assert.ok(events.some((hit) => !ranked.includes(hit)))
  assert.deepEqual(visibleResults(matches, 'event', false, false), { total: events.length, hits: events.slice(0, 60) })
  const routes = [...new Set(ranked.map((hit) => hit.routeId))]
  assert.ok(routes.length > 1)
  assert.deepEqual(
    visibleResults(matches, '', false, true).hits,
    routes.flatMap((route) => ranked.filter((hit) => hit.routeId === route)),
  )
})

const hiddenTitle = { zh: '剧透已隐藏', en: 'Spoiler hidden', ja: 'ネタバレ非表示' }

test('Spotlight distinguishes repeated cards within every section in all locales', () => {
  for (const lang of searchLocales) {
    const hidden = hiddenTitle[lang]
    const { docs, sections, publicDocs } = searchIndexes[lang]
    const seen = new Set<string>()
    for (const [order, doc] of docs.entries()) {
      const { routeId, route, title } = sections[doc.sectionId]
      const hit = { ...doc, order, score: 0, rank: 0, routeId, routeLabel: route, sectionTitle: title }
      for (const shield of [false, true]) {
        const key = JSON.stringify([shield, doc.sectionId, doc.kind, doc.text, resultContext(hit, hidden, shield)])
        assert.ok(!seen.has(key), lang + '/' + doc.nodeId + ' repeats ' + key)
        seen.add(key)
      }
    }
    const projected = new Set<string>()
    for (const entry of publicDocs) {
      const doc = typeof entry === 'number' ? docs[entry] : entry
      const { route, title } = sections[doc.sectionId]
      const key = JSON.stringify([
        doc.sectionId,
        doc.kind,
        doc.text,
        resultContext({ ...doc, routeLabel: route, sectionTitle: title }, hidden, true),
      ])
      assert.ok(!projected.has(key), lang + '/' + doc.nodeId + ' repeats ' + key)
      projected.add(key)
    }
    for (const ids of [
      ['apr26_0140', 'apr26_0220'],
      ['apr26_0120', 'apr26_0200'],
    ]) {
      const query = docs.find((doc) => doc.nodeId === ids[0])!.text
      const hits = searchers[lang](query).filter((hit) => ids.includes(hit.nodeId))
      assert.equal(hits.length, 2)
      for (const hit of hits) {
        assert.ok(hit.parent && hit.parentNodeId)
        assert.ok(resultContext(hit, hidden, true).includes(hit.parent))
      }
      assert.equal(new Set(hits.map((hit) => resultContext(hit, hidden, true))).size, 2)
    }
  }
})

test('shielded search matches only visible titles, badges, context and comment references', () => {
  for (const lang of searchLocales) {
    const index = searchIndexes[lang]
    const entries = guide.buildNodeIndex(lang)
    const masked = createSearcher(index, true)
    const raw = searchers[lang]
    const label = (id: string) => index.docs.find((doc) => doc.nodeId === id)!.text
    const hidden = hiddenTitle[lang]
    const protectedIds = Object.keys(entries).filter((id) => entries[id].spoiler)
    assert.equal(protectedIds.length, 14)
    for (const id of ['after_story_1650', 'after_story_1740', 'after_story_1770']) assert.ok(protectedIds.includes(id))
    const hits = masked(hidden)
    for (const id of protectedIds) {
      const title = label(id)
      const hit = hits.find((hit) => hit.nodeId === id)
      assert.equal(hit?.text, hidden, id)
      assert.ok(hit?.spoiler)
      assert.ok(!masked(title).some((hit) => hit.nodeId === id), title)
      assert.equal(raw(title)[0]?.nodeId, id, title)
    }
    for (const term of ['汐', 'Ushio', '直幸', 'Naoyuki', '诞生篇', 'Birth arc', '誕生編'])
      assert.deepEqual(masked(term), [], term)
    for (const term of [label('after_story_1750'), label('after_story_1610'), lang === 'en' ? 'Naoyuki' : '直幸'])
      assert.ok(raw(term).length)
    const tag = entries.after_story_1860.endingMeta!.safeTag
    assert.equal(masked(tag).find((hit) => hit.nodeId === 'after_story_1860')?.text, hidden)
    const ending = hidden
    for (const id of ['after_story_0640', 'apr20_0120']) {
      const hit = masked(ending).find((hit) => hit.nodeId === id)!
      assert.ok(hit.snippet?.includes(ending))
      assert.ok(!searchableCopy(hit).includes(label('after_story_1860')))
    }
    for (const id of ['nagisa_1330', 'nagisa_1360']) {
      const caution = (doc: SearchDoc) => doc.fields!.find((field) => field.kind === 'caution')!.text
      for (const orb of ['after_story_1830', 'after_story_1840']) {
        const safe = hidden
        const hit = masked(safe).find((hit) => hit.nodeId === id)!
        assert.ok(caution(hit).includes(safe))
        assert.doesNotMatch(searchableCopy(hit), /wedding|婚礼|結婚式/)
        assert.ok(!searchableCopy(hit).includes(label(orb)))
        assert.ok(!masked(label(orb)).some((hit) => hit.nodeId === id))
        assert.ok(caution(raw(label(orb)).find((hit) => hit.nodeId === id)!).includes(label(orb)))
      }
    }
  }
})

test('Spotlight masks protected parent titles in repeated branch contexts', () => {
  for (const lang of searchLocales) {
    const hidden = hiddenTitle[lang]
    const query = searchIndexes[lang].docs.find((doc) => doc.nodeId === 'after_story_1812')!.text
    const hit = searchers[lang](query).find((hit) => hit.nodeId === 'after_story_1812')!
    assert.ok(hit.parent && hit.parentNodeId && hit.parentSpoiler)
    assert.ok(resultContext(hit, hidden, false).includes(hit.parent))
    assert.ok(!resultContext(hit, hidden, true).includes(hit.parent))
    assert.ok(resultContext(hit, hidden, true).includes(hidden))
  }
})

test('generated search preserves public card labels and is byte-for-byte deterministic', () => {
  const generatedAgain = generateSearchIndexes()
  for (const lang of searchLocales) {
    const prior = Object.fromEntries(
      Object.entries(buildNodeIndex(lang)).map(([id, { sectionId, text }]) => [id, { sectionId, text }]),
    )
    const actual = Object.fromEntries(
      searchIndexes[lang].docs.map(({ sectionId, nodeId, text }) => [nodeId, { sectionId, text }]),
    )
    assert.deepEqual(actual, prior, lang)
    assert.equal(serializeSearchIndex(generatedAgain[lang]), serializeSearchIndex(searchIndexes[lang]), lang)
  }
})

test('search alias validation rejects stale or malformed targets', () => {
  const validate = (value: unknown) =>
    loadGuide((file) => (file === 'search-aliases.json' ? value : readGuideJson(file)))
  assert.throws(() => validate({ routes: { misspelled: ['ふうこ'] }, cards: [] }), /alias route/)
  assert.throws(
    () =>
      validate({
        routes: {},
        cards: [{ sectionId: 'kappei', nodeId: 'fuuko_0800', aliases: ['鼻を揉む'] }],
      }),
    /alias target/,
  )
})

type SearchBenchmarkCase = {
  category: string
  lang: (typeof searchLocales)[number]
  query: string
  expected: [sectionId: string, nodeId: string][]
  top?: 1 | 3
  reject?: string[]
}

test('search keeps calendar context compact without shortening route entry titles', () => {
  for (const lang of searchLocales) {
    const docs = new Map(searchIndexes[lang].docs.map((doc) => [doc.nodeId, doc]))
    for (const { nodes } of sections) {
      for (const node of nodes) {
        if (node.kind !== 'date') continue
        const doc = docs.get(node.id)!
        const date = /\d/.test(doc.text) ? doc.text.split(lang === 'en' ? ' · ' : ' ').at(-1) : undefined
        assert.equal(doc.date, date, lang + ' ' + node.id)
      }
    }
    assert.equal(docs.get('misae_0020')!.date, lang === 'en' ? 'April 21' : '4月21日')
  }
  for (const query of ['4月21日', '美佐枝线']) {
    assert.ok(
      searchers.zh(query).some((hit) => hit.nodeId === 'misae_0010'),
      query,
    )
  }
})

test('labeled multilingual search benchmark', (t) => {
  const cases = JSON.parse(
    fs.readFileSync(new URL('./fixtures/search-benchmark.json', import.meta.url), 'utf8'),
  ) as SearchBenchmarkCase[]
  const releasedSearchers = Object.fromEntries(
    searchLocales.map((lang) => [
      lang,
      createSearcher(JSON.parse(serializeSearchIndex(searchIndexes[lang])) as SearchIndex),
    ]),
  )
  const totals = new Map<string, { count: number; top1: number; top3: number }>()
  for (const { category, lang, query, expected, top, reject } of cases) {
    const hits = releasedSearchers[lang](query)
    const rank = expected.length
      ? hits.findIndex((hit) => expected.some(([section, node]) => hit.sectionId === section && hit.nodeId === node))
      : hits.length
        ? -1
        : 0
    const row = totals.get(category) ?? { count: 0, top1: 0, top3: 0 }
    row.count++
    if (rank === 0) row.top1++
    if (rank >= 0 && rank < 3) row.top3++
    totals.set(category, row)
    const summary = `${category} ${lang} "${query}" returned ${hits
      .slice(0, 3)
      .map((hit) => hit.nodeId)
      .join(', ')}`
    assert.ok(rank >= 0 && rank < (top ?? 1), summary)
    assert.ok(!hits.some((hit) => reject?.includes(hit.nodeId)), summary + ' with a rejected near-neighbor')
  }
  for (const [category, { count, top1, top3 }] of totals) {
    t.diagnostic(`${category}: top-1 ${top1}/${count}, top-3 ${top3}/${count}`)
  }
})

function assertExplicitDecisions(section: NeutralSection) {
  const decisions = new Set(section.nodes.filter((node) => node.kind === 'condition').map((node) => node.id))
  const seen = new Set<string>()
  for (const edge of section.edges) {
    if (!isDrawnEdge(edge) || decisions.has(edge.from) || liveChoices.has(edge.from)) continue
    assert.ok(!seen.has(edge.from), `${edge.from} needs a condition or live choice before splitting`)
    seen.add(edge.from)
  }
}

test('only conditions and live choices can split the drawn flow', () => {
  for (const section of sections) assertExplicitDecisions(section)
})

test('a restored second wire from a date card is rejected', () => {
  const section: NeutralSection = structuredClone(guide.sections.get('public/apr-23')!)
  section.edges.push({ id: 'apr23_0010--apr23_0080', from: 'apr23_0010', to: 'apr23_0080', source: 'restored' })
  assert.throws(() => assertExplicitDecisions(section), /apr23_0010 needs a condition/)
})

test('geometry rejects escaped or overlapping slots, detached endpoints and unrelated wires', () => {
  const badge = { kind: 'badge' as const, x: 1, y: 1, width: 8, height: 5 }
  const card = { id: 'a', x: 0, y: 0, width: 20, height: 10, slots: [badge] }
  const target = { ...card, id: 'b', y: 40 }
  const wire = {
    id: 'ab',
    from: 'a',
    to: 'b',
    points: [
      { x: 10, y: 10 },
      { x: 10, y: 40 },
    ],
  }
  const other = { ...card, id: 'c', y: 15 }
  const kinds = (cards: Parameters<typeof auditGeometry>[1], edges = [wire]) =>
    auditGeometry('test', cards, edges).issues.map((issue) => issue.kind)
  assert.deepEqual(kinds([card, target]), [])
  assert.deepEqual(kinds([{ ...card, slots: [badge, { ...badge, kind: 'pill', x: 7, width: 14 }] }, target]), [
    'slot-bounds',
    'slot-overlap',
  ])
  assert.deepEqual(kinds([card, other, target]), ['edge-through-card'])
  assert.deepEqual(kinds([card, { ...target, y: 41 }]), ['endpoint'])
  const second = { ...wire, id: 'cd', from: 'c', to: 'd' }
  const errors = kinds([card, target, other, { ...target, id: 'd' }], [wire, second])
  assert.ok(errors.includes('false-merge'))
  assert.ok(errors.includes('card-overlap'))
  const across = {
    ...second,
    points: [
      { x: 0, y: 20 },
      { x: 20, y: 20 },
    ],
  }
  assert.ok(kinds([card, target, other, { ...target, id: 'd' }], [wire, across]).includes('crossing-count'))
})

test('crossed ports are rejected even for wires sharing a source or target', () => {
  const h = { edge: 'a', from: 'start', to: 'end', orient: 'h' as const, fixed: 5, lo: 0, hi: 10 }
  const v = { ...h, edge: 'b', from: 'other', to: 'next', orient: 'v' as const }
  assert.equal(crossing(h, v), 'crossing')
  assert.equal(crossing(h, { ...v, from: h.from }), 'port-crossing')
  assert.equal(crossing(h, { ...v, to: h.to }), 'port-crossing')
  assert.equal(crossing(h, { ...v, fixed: h.lo }), 'crossing')
  assert.equal(crossing(h, { ...v, fixed: h.lo, lo: h.fixed }), undefined)
})

test('condition results retain branch styling unless they award a Light Orb', () => {
  const file = 'sections/public/apr-14.json'
  const neutral = guide.sections.get(file.slice('sections/'.length, -5))!
  const { values } = readLocale('zh', file)
  const section = localizeSection(neutral, values, { choices: liveChoiceNodes(menuTable) })
  const kinds = displayKinds(section)
  for (const id of ['apr14_0060', 'apr14_0070']) assert.equal(kinds.get(id), 'condition_branch')
  section.nodes.find((node) => node.id === 'apr14_0060')!.optionStyle = 'orb'
  assert.equal(displayKinds(section).get('apr14_0060'), 'orb')
})

test('card measurement reserves wrapping space for title icons', () => {
  const section: NeutralSection = guide.sections.get('tomoyo')!
  const choices = liveChoiceNodes(menuTable)
  const { values } = readLocale('zh', 'sections/tomoyo.json')
  const localized = localizeSection(section, values, { choices, liveMenuIds: [...liveChoices] })
  const { nodes } = localized
  const kinds = displayKinds(localized)
  for (const id of ['tomoyo_0760', 'tomoyo_0720']) {
    const node = nodes.find((node) => node.id === id)!
    assert.equal(kinds.get(id), 'event')
    const content = cardSlots(localized, node, buildOptionAttribution(localized, eventMarks))
    assert.equal(content.hasIcon, true)
  }
  const card = { title: '字'.repeat(13), badges: [], actions: [] }
  assert.equal(measureCardHeight(card), 39)
  assert.ok(measureCardHeight({ ...card, hasIcon: true }) > measureCardHeight(card))
})

test('orb spending is an automatic event and never an award or a player choice', () => {
  const section: NeutralSection = guide.sections.get('nagisa')!
  const { values } = readLocale('zh', 'sections/nagisa.json')
  const { nodes } = localizeSection(section, values, { choices: liveChoiceNodes(menuTable) })
  for (const id of ['nagisa_1330', 'nagisa_1360']) {
    assert.equal(nodes.find((node) => node.id === id)?.optionStyle, 'event')
  }
})

test('chapter reading keeps menus together, respects joins and includes every note once', () => {
  for (const neutral of sections) {
    const file = neutral.sectionId + '.json'
    const { values } = readLocale('zh', 'sections/' + file)
    const { section, reading, attribution } = presentChapter(localizeSection(neutral, values), eventMarks)
    const { nodes } = computeLayout(section, { attribution })
    const notes = section.nodes.filter(
      (n) => nodes[n.id] && hasRemainingCommentBody(n, attribution.pathGroupsByParent.get(n.id) ?? []),
    )
    const ordered = reading.filter((n) => hasRemainingCommentBody(n, attribution.pathGroupsByParent.get(n.id) ?? []))
    assert.deepEqual(ordered.map((n) => n.id).sort(), notes.map((n) => n.id).sort(), file)
    const ids = reading.map((node) => node.id)
    assert.deepEqual([...ids].sort(), Object.keys(nodes).sort(), file)
    for (const { from, to } of section.edges.filter(isDrawnEdge)) {
      if (nodes[from] && nodes[to]) assert.ok(ids.indexOf(from) < ids.indexOf(to), from + ' before ' + to)
    }
    for (const id of ids.filter((id) => liveChoices.has(id))) {
      const options = section.edges
        .filter((e) => e.from === id && isDrawnEdge(e))
        .map((e) => e.to)
        .filter((to) => nodes[to] && section.nodes.find((n) => n.id === to)?.kind === 'option')
        .sort((a, b) => nodes[a].x - nodes[b].x)
      const start = ids.indexOf(id) + 1
      assert.deepEqual(ids.slice(start, start + options.length), options, id)
    }
  }
})

test('single-choice events move to children without leaving paths or empty notes', () => {
  for (const [day, parent, child] of [
    ['19', 'apr19_0120', 'apr19_0150'],
    ['24', 'apr24_0780', 'apr24_0790'],
  ]) {
    const file = 'sections/public/apr-' + day + '.json'
    const neutral = guide.sections.get(file.slice('sections/'.length, -5))!
    const { values } = readLocale('zh', file)
    const { reading, attribution } = presentChapter(localizeSection(neutral, values), eventMarks)
    assert.equal(attribution.pathGroupsByParent.has(parent), false)
    assert.ok(attribution.eventMarksByNode.get(child)?.length)
    assert.equal(
      attribution.attributedGroupsByNode.get(child)?.[0].eventNote,
      values['node.' + parent + '.comment.optionNote.0'],
    )
    assert.equal(
      hasRemainingCommentBody(
        reading.find((n) => n.id === parent)!,
        [],
      ),
      day === '24',
    )
  }
})

function chapterLayout(name: string) {
  const file = 'sections/' + name + '.json'
  const neutral: NeutralSection = guide.sections.get(file.slice('sections/'.length, -5))!
  const { values } = readLocale('zh', file)
  const { section, attribution } = presentChapter(localizeSection(neutral, values), eventMarks)
  return computeLayout(section, { attribution })
}

test('reusing chart order preserves all card and edge coordinates across save marker and width changes', () => {
  const { values } = readLocale('zh', 'sections/fuuko.json')
  const { section, attribution } = presentChapter(localizeSection(guide.sections.get('fuuko')!, values), eventMarks)
  const place = prepareLayout(section)
  const initial = place({ attribution })
  const menu = 'fuuko_1450'
  const cardHeights = new Map(Object.values(initial.nodes).map((node) => [node.id, node.height]))
  const original = cardHeights.get(menu)!
  cardHeights.set(menu, original + 27)
  for (const cardWidth of [undefined, MIN_CARD_W, undefined]) {
    const options = { attribution, cardWidth, cardHeights }
    const updated = place(options)
    assert.deepEqual(updated, computeLayout(section, options))
    const outgoing = updated.edges.find((edge) => edge.from === menu)!
    assert.equal(outgoing.points[0].y, updated.nodes[menu].y + original + 27)
  }
  cardHeights.set(menu, original)
  assert.deepEqual(place({ attribution, cardHeights }), initial)
})

test('compact card ports stay inside both endpoints even at wide joins', () => {
  for (const section of sections) {
    const { values } = readLocale('zh', 'sections/' + section.sectionId + '.json')
    const localized = localizeSection(section, values)
    const { nodes, edges } = computeLayout(localized, {
      cardWidth: MIN_CARD_W,
      attribution: buildOptionAttribution(localized, eventMarks),
    })
    for (const { id, from, to, points } of edges) {
      const start = points[0].x - nodes[from].x
      const end = points.at(-1)!.x - nodes[to].x
      assert.ok(start >= 2 && start <= MIN_CARD_W - 2, id)
      assert.ok(end >= 2 && end <= MIN_CARD_W - 2, id)
    }
  }
})

test('After Story merges stay between their parents when they fork again', () => {
  const { nodes, edges } = chapterLayout('after-story')
  for (const id of ['after_story_1330', 'after_story_1770', 'after_story_1831']) {
    const parents = edges.filter((e) => e.to === id).map((e) => nodes[e.from].x)
    assert.ok(nodes[id].x >= Math.min(...parents) && nodes[id].x <= Math.max(...parents), id)
  }
})

test('Fuko singleton rows without bypasses share a vertical spine', () => {
  const { nodes, edges, layers } = chapterLayout('fuuko')
  const cuts = layers.filter(
    ({ layer, ids }) =>
      ids.length === 1 && !edges.some((e) => nodes[e.from].layer < layer && nodes[e.to].layer > layer),
  )
  assert.ok(cuts.length > 1)
  assert.equal(new Set(cuts.map(({ ids }) => nodes[ids[0]].x)).size, 1)
})

test('layout contracts a hidden chain and preserves visible branches', () => {
  const ids = ['start', 'hidden1', 'hidden2', 'left', 'right']
  const section: Section = {
    sectionId: 'test',
    route: 'test',
    title: '',
    subtitle: '',
    subgraphs: [],
    nodes: ids.map((id) => ({
      id,
      kind: 'option',
      text: id,
      jumps: [],
      routeBadges: [],
      visibility: id.startsWith('hidden') ? 'hidden' : undefined,
    })),
    edges: [
      ['start', 'hidden1'],
      ['hidden1', 'hidden2'],
      ['hidden2', 'left'],
      ['hidden1', 'right'],
      ['start', 'right'],
    ].map(([from, to]) => ({
      id: from + '--' + to,
      from,
      to,
      source: 'direct',
    })),
  }
  const layout = computeLayout(section, { attribution: buildOptionAttribution(section, []) })
  assert.deepEqual(Object.keys(layout.nodes).sort(), ['left', 'right', 'start'])
  assert.deepEqual(layout.edges.map((edge) => edge.id).sort(), ['start--left', 'start--right'])
})

test('Markdown pairs local answers with their fork in each language', async (t) => {
  const server = await presentationServer()
  t.after(() => server.close())
  const { chapterMarkdown } = await server.ssrLoadModule('/src/chapter-http.server.ts')
  for (const [prefix, warning] of [
    ['zh', '剧透警告'],
    ['en', 'Spoiler warning'],
    ['ja', 'ネタバレ注意'],
  ] as const) {
    for (const [id, question, answer] of [
      ['fuuko_0230', 'fuuko_0180', 'fuuko_0220'],
      ['fuuko_0850', 'fuuko_0820', 'fuuko_0830'],
      ['misae_0060', 'misae_0020', 'misae_0030'],
      ['yukine_0160', 'yukine_0130', 'yukine_0140'],
    ]) {
      const sectionId = id.split('_')[0]
      const markdown = '/' + prefix + '/guide-markdown/' + sectionId
      const response: Response = await chapterMarkdown(prefix, sectionId)
      const output = await response.text()
      assert.ok(output.startsWith('# ') && output.split('\n')[2].startsWith('> ' + warning))
      const card = output.split('`' + id + '` · ')[1].split('\n## ')[0]
      for (const key of [question, answer]) assert.ok(card.includes(markdown + '#' + key + ')'))
      if (id === 'fuuko_0230') {
        assert.deepEqual(card.match(/#fuuko_\d+\) → /g)?.sort(), ['#fuuko_0180) → ', '#fuuko_0190) → '])
      }
      assert.doesNotMatch(output, /\]\([^)]*\/guide\//)
    }
  }
})

test('chapter Markdown keeps variants nested and retries attached to their choice', () => {
  const chapter: ChapterContent = {
    lang: 'en',
    title: 'Example [April 20]',
    route: 'Common Route',
    sectionId: 'example',
    nodes: [
      {
        id: 'example_0010',
        title: 'Decide',
        kind: 'Choice',
        isOption: false,
        notes: [{ id: 'example', visibility: 'public', text: 'Returns only when the condition is met.' }],
        groups: [
          {
            label: 'Game choices',
            ordered: true,
            items: [
              {
                parts: [
                  { text: 'Take a chance' },
                  { text: ' — Conditional retry', target: { sectionId: 'example', nodeId: 'example_0010' } },
                ],
              },
              { parts: [{ text: 'Leave' }] },
            ],
          },
          {
            label: 'Other teammate variants',
            items: [
              {
                parts: [{ text: 'Teammate A' }],
                groups: [{ label: '', ordered: true, items: [{ parts: [{ text: 'Pass to A & B' }] }] }],
              },
            ],
          },
        ],
      },
    ],
  }
  const markdown = renderChapterMarkdown(chapter, [])
  assert.equal(markdown, renderChapterMarkdown(structuredClone(chapter), []))
  assert.ok(markdown.startsWith('# Example \\[April 20\\]\n'))
  assert.ok(
    markdown.includes(
      '1. Take a chance[ — Conditional retry](https://clannad.moe/en/guide-markdown/example#example_0010)\n2. Leave\n',
    ),
  )
  assert.ok(markdown.includes('- Teammate A\n  1. Pass to A &amp; B\n'))
})

test('all 49 endings use uniform casing and script across zh, en, and ja', () => {
  const quitIds = sections.flatMap((section) =>
    section.nodes.filter((node) => node.kind === 'quit').map((node) => node.id),
  )
  assert.equal(quitIds.length, 49)
  const indexes = {
    zh: buildNodeIndex('zh'),
    en: buildNodeIndex('en'),
    ja: buildNodeIndex('ja'),
  }
  for (const id of quitIds) {
    if (id === 'apr23_0560') continue
    const zhText = indexes.zh[id].text
    const enText = indexes.en[id].text
    const jaText = indexes.ja[id].text
    assert.doesNotMatch(zhText, /\b(?:GOOD|BAD|TRUE)?\s*ENDING\b/, `zh ${id}: ${zhText}`)
    assert.match(zhText, /(?:Good|Bad|True) Ending|汐 Ending/, `zh ${id}: ${zhText}`)
    assert.doesNotMatch(
      enText,
      /\b(?:GOOD|BAD|TRUE)?\s*ENDING\b|\b(?:Nagisa|Fuko|Akio|Kappei|Tomoyo|Yukine|Kotomi|Misae|Kyou|Ryou|Koumura) (?:Good|Bad|True) Ending|Common Route Bad Ending|Sandlot Baseball|amateur baseball/,
      `en ${id}: ${enText}`,
    )
    assert.match(enText, /(?:Good|Bad|True) Ending|Ushio Ending/, `en ${id}: ${enText}`)
    assert.doesNotMatch(jaText, /ending|共通ルート/i, `ja ${id}: ${jaText}`)
    assert.match(jaText, /(?:グッド|バッド|トゥルー)エンド|汐エンド/, `ja ${id}: ${jaText}`)
  }
})

const forbiddenCopy = {
  zh: /正在走|(?:普通|公共|渚|风子|胜平|智代|美佐枝|有纪宁|琴美|春原|幸村|杏|椋)分支|线路|光玉获得|光之玉|光的玉|“光”|「光」|春园|学院篇|草野球|后日谈|(?:BAD|GOOD|TRUE) ENDING/,
  en: /\b(?:Kyo|(?:Nagisa|Fuko|Kappei|Tomoyo|Yukine|Kotomi|Misae|Kyou|Ryou|Sunohara|Koumura|[Cc]ommon)(?:’s|'s)? branch|(?:Good|Bad|True) End|orbs? of light|Light orbs?|light orbs?|Kotomi's Affection)\b/,
  ja: /琴美|「光」|光玉|(?:渚|共通|通常)の分岐|\bEnding\b|アフターストーリー|ガンゲーム|後日談|略去/,
}

function checkGlossary(lang: keyof typeof forbiddenCopy, text: string, source: string, condition = false) {
  assert.doesNotMatch(text, forbiddenCopy[lang], source)
  if (lang === 'en') assert.doesNotMatch(text, /\b(?:sandlot baseball|Fuuko|Yukimura)\b|'s route\b/i, source)
  const editorial = text.replaceAll('TBS official site (After Story)', '').replaceAll('CLANNAD ~After Story~', '')
  assert.doesNotMatch(editorial, /\bAfter Story\b/, source)
  // Compact status badges use single uppercase words. Prose spells out the ending class.
  if (!source.endsWith(' ui_companion_badge_true') && !source.endsWith(' ui_companion_badge_good'))
    assert.doesNotMatch(text, /\b(?:TRUE|GOOD)\b/, source)
  if (!condition) return
  if (lang === 'zh') assert.doesNotMatch(text, /是否|线(?:完全)?进入$/, source)
  if (lang === 'en') assert.doesNotMatch(text, /'/, source)
  assert.doesNotMatch(text, /[?？]\s*$/, source)
}

test('guide copy follows the trilingual glossary, including condition titles and the spoiler placeholder', () => {
  const content = new URL('../../packages/web/src/content/', import.meta.url)
  for (const lang of searchLocales) {
    const locale = languageFromPrefix(lang)!
    const checkValues = (file: string, values: Record<string, string>, conditions = new Set<string>()) => {
      for (const [key, text] of Object.entries(values)) {
        checkGlossary(
          lang,
          typeof text === 'string' ? text : JSON.stringify(text),
          file + ' ' + key,
          conditions.has(key),
        )
      }
    }
    const messages = new URL(`../../packages/web/messages/${locale}.json`, import.meta.url)
    checkValues(messages.pathname, JSON.parse(fs.readFileSync(messages, 'utf8')))
    for (const file of fs.readdirSync(content)) {
      if (file.endsWith(`.${locale}.mdx`)) checkGlossary(lang, fs.readFileSync(new URL(file, content), 'utf8'), file)
    }
    const root = new URL(`../../data/locales/${lang}/`, import.meta.url)
    for (const path of fs.readdirSync(root, { recursive: true, encoding: 'utf8' })) {
      const file = localeKey(path)
      if (!file.endsWith('.json') || file === 'menus.json') continue
      if (file === 'catalog.json') {
        // Preserve the published Steam strings verbatim, like the official menu labels.
        const { editorial, introCard, discovery, markdown, hiddenAchievement, eventAliases } = guide.catalogs[lang]
        for (const [key, entry] of Object.entries({
          editorial,
          introCard,
          discovery,
          markdown,
          hiddenAchievement,
          eventAliases,
        })) {
          checkGlossary(lang, JSON.stringify(entry), file + '/' + key)
        }
        continue
      }
      const { values } = readLocale(lang, file)
      const conditions = new Set<string>()
      if (file.startsWith('sections/')) {
        const section: NeutralSection = guide.sections.get(file.slice('sections/'.length, -5))!
        for (const node of section.nodes) {
          const condition = node.kind === 'condition'
          if (condition) conditions.add(node.textId)
        }
      }
      checkValues(lang + '/' + file, values, conditions)
    }
  }
})

test('localized ending and Light Orb titles are searchable', () => {
  assert.ok(searchers.en('Nagisa’s True Ending').some((d) => d.nodeId === 'after_story_1740'))
  assert.ok(searchers.en('Light Orb').some((d) => d.nodeId === 'tomoyo_0940'))
  assert.ok(searchers.ja('バッドエンド').some((d) => d.nodeId === 'tomoyo_0470'))
  assert.ok(searchers.ja('共通バッドエンド').some((d) => d.nodeId === 'misae_0150'))
  assert.ok(searchers.zh('光').some((d) => d.nodeId === 'tomoyo_0940'))
  assert.ok(searchers.ja('「光」').some((d) => d.nodeId === 'tomoyo_0940'))
})

test('released indexes rank route spellings and the Master achievement in every locale', () => {
  for (const lang of searchLocales) {
    const find = createSearcher(JSON.parse(serializeSearchIndex(searchIndexes[lang])))
    for (const [query, section] of [
      ['AFTERSTORY', 'after-story'],
      ['Fūko', 'fuuko'],
      ['Ryo', 'fujibayashi'],
    ]) {
      assert.equal(find(query)[0]?.sectionId, section, lang + ': ' + query)
    }
    assert.equal(find('Master')[0]?.nodeId, 'fuuko_0850')
    const orb = find({ zh: '光玉', ja: '光の玉', en: 'light orb' }[lang])
    assert.equal(orb.slice(0, 60).find((hit) => hit.nodeId === 'after_story_1812')?.sourceNodeId, 'after_story_1830')
    assert.equal(find('光玉').find((hit) => hit.nodeId === 'after_story_1812')?.sourceNodeId, 'after_story_1830')
    const badge = find(lang === 'en' ? 'Ushio' : '汐').find((hit) => hit.nodeId === 'after_story_0800')
    assert.equal(badge?.sourceBadgeKey, 'ushio')
    const entry = guide.buildNodeIndex('en')[badge!.nodeId]
    const label = { label: 'Ushio', spoiler: entry.spoilerBadges?.includes(badge!.sourceBadgeKey!) }
    assert.equal(visibleBadge(label, true, hiddenTitle.en), hiddenTitle.en)
    assert.equal(visibleBadge(label, false, hiddenTitle.en), 'Ushio')
    assert.equal(
      visibleBadge({ label: 'Nagisa', spoiler: entry.spoilerBadges?.includes('nagisa') }, true, hiddenTitle.en),
      'Nagisa',
    )
    assert.ok(find('AFTERSTORY').some((hit) => hit.parent && hit.parentNodeId))
    assert.ok(find('4/20').some((hit) => hit.date && hit.dateNodeId))
  }
})

test('route badges distinguish direct options and assign each key only once per node', () => {
  const enter = { side: 'left', effect: 'enter', key: 'misae' } as const
  const exit = { side: 'right', effect: 'exit', key: 'misae' } as const
  type Badge = typeof enter | typeof exit
  function failures(left: Badge[], right: Badge[]) {
    return collect((check) =>
      checkSectionRouteBadges(
        {
          nodes: [
            { id: 'menu', kind: 'selection', routeBadges: [] },
            { id: 'a', kind: 'option', routeBadges: left },
            { id: 'b', kind: 'option', routeBadges: right },
          ],
          edges: [
            { from: 'menu', to: 'a' },
            { from: 'menu', to: 'b' },
          ],
        },
        check,
      ),
    )
  }
  assert.deepEqual(failures([enter], [exit]), [])
  assert.deepEqual(failures([enter], []), [])
  for (const badge of [enter, exit]) {
    assert.deepEqual(failures([badge], [badge]), [
      ...(badge === exit ? ['menu:missing-enter:misae'] : []),
      `all options of menu carry ${badge.effect}:misae`,
    ])
    assert.deepEqual(failures([enter, badge], []), [
      'duplicate route badge misae on a',
      ...(badge === exit ? ['menu:missing-enter:misae'] : []),
    ])
  }
})

test('a regenerated three-option menu rejects exits without a matching sibling entry', () => {
  const changed = loadGuide((file) => {
    const data = readGuideJson(file)
    if (file === 'sections/public/apr-18.json') {
      const option = (data as NeutralSection).nodes.find((n) => n.id === 'apr18_0310')!
      option.routeBadges = option.routeBadges.filter((b) => b.key !== 'fuko' || b.effect !== 'enter')
    }
    return data
  })
  const section = changed.sections.get('public/apr-18')!
  assert.equal(section.edges.filter((edge) => edge.from === 'apr18_0290').length, 3)
  assert.deepEqual(
    collect((check) => checkSectionRouteBadges(section, check)),
    ['apr18_0290:missing-enter:fuko'],
  )
})

test('menu conditions reject stale titles in every locale', () => {
  for (const [lang, prefix, source, stale] of [
    ['zh', '23日，', '下午上课犯困', '无聊的午后时光'],
    ['en', 'April 23: ', 'Drowsy in afternoon class', 'A dull afternoon'],
    ['ja', '23日、', '午後の授業で眠くなる', '退屈な午後'],
  ]) {
    assert.ok(matchesMenuTitle(lang, source, source))
    assert.ok(matchesMenuTitle(lang, prefix + source.toLowerCase(), source))
    assert.equal(matchesMenuTitle(lang, prefix + stale, source), false)
    assert.equal(matchesMenuTitle(lang, prefix + source + '…', source), false)
  }
})

test('a menu condition answer still requires choiceRef when skipping is also allowed', () => {
  const section: NeutralSection = structuredClone(guide.sections.get('public/apr-16')!)
  const child = section.nodes.find((node) => node.id === 'apr16_0130')!
  assert.equal(child.includesSkipped, true)
  assert.deepEqual(
    collect((check) => checkMenuBranch(child, check)),
    [],
  )
  delete child.choiceRef
  assert.deepEqual(
    collect((check) => checkMenuBranch(child, check)),
    ['missing choiceRef on menu condition branch apr16_0130'],
  )
})

test('condition formulas reject invalid operands, routes and dead options', () => {
  const nodes = new Map(
    ['picked', 'other', 'scene'].map((id) => [
      id,
      {
        sectionId: 's',
        node: { kind: id === 'scene' ? 'selection' : 'option' },
      },
    ]),
  )
  const validate = (formula: ConditionFormula) =>
    collect((check) => checkConditionFormula(formula, nodes, new Map([['picked', 'scene']]), new Set(['r']), check))
  const picked = { kind: 'picked', ref: { sectionId: 's', nodeId: 'picked' } } as const
  assert.deepEqual(validate({ kind: 'all', routes: ['r'], items: [picked] }), [])
  const invalid: ConditionFormula[] = [
    { kind: 'any', items: [] },
    { kind: 'all', items: [] },
    { kind: 'any', routes: [], items: [picked] },
    { kind: 'any', routes: ['missing'], items: [picked] },
    { kind: 'observed', ref: { sectionId: 's', nodeId: 'missing' } },
    { kind: 'picked', ref: { sectionId: 'wrong', nodeId: 'picked' } },
    { kind: 'picked', ref: { sectionId: 's', nodeId: 'scene' } },
    { kind: 'picked', ref: { sectionId: 's', nodeId: 'other' } },
  ]
  for (const expr of invalid) assert.ok(validate({ kind: 'not', expr }).length)
})

const noteFixture: NeutralComment = {
  summaryId: 'summary',
  cautionId: 'caution',
  selectId: 'select',
  eventNoteId: 'note',
  rules: [{ kind: 'case', textId: 'rule' }],
  events: [],
  optionGroups: [{ choices: [], events: [], eventNoteId: 'option' }],
  selectRefs: [
    { kind: 'node', sectionId: 's', nodeId: 'choice', color: 'red' },
    { kind: 'route', routeId: 'r', effect: 'enter', color: 'blue' },
  ],
}
const noteTexts = { select: '', caution: '', rule: 'A', note: 'See {0}', option: 'See {1}' }
function templateErrors(changes: Record<string, string>) {
  return collect((check) => checkCommentTemplates(noteFixture, { ...noteTexts, ...changes }, check))
}

test('ending references are blue and cannot turn dates into comment targets', () => {
  assert.equal(validCommentTarget('blue', 'quit'), true)
  assert.equal(validCommentTarget('red', 'quit'), false)
  assert.equal(validCommentTarget('blue', 'date'), false)
  assert.equal(validCommentTarget('red', 'condition'), false)
})

test('route references use an explicit name, a formatted title or the route label', () => {
  const resolve = routeTextResolver({
    ui_route_name: '{route} route',
    'route.a.label': 'Common',
    'route.b.title': 'B',
    'route.c.label': 'C',
    'route.c.name': 'Sisters',
  })
  assert.deepEqual(['a', 'b', 'c'].map(resolve), ['Common', 'B route', 'Sisters'])
})

test('comment templates reject raw tags and unlinked guide references', () => {
  for (const field of Object.keys(noteTexts)) {
    for (const tag of ['red', 'blue', 'b']) {
      assert.ok(
        templateErrors({ [field]: '<' + tag + '>{0}{1}</' + tag + '>' }).some((error) => error.includes('markup')),
      )
    }
  }
  for (const field of ['select', 'caution', 'rule']) {
    for (const phrase of ['请参见「X」路线攻略', 'Continue in the X route guide', '「X」ルートを参照']) {
      assert.ok(templateErrors({ [field]: phrase }).length)
      assert.ok(templateErrors({ [field]: phrase.replace('X', '{0}') }).length)
      assert.deepEqual(templateErrors({ [field]: phrase.replace('X', '{1}') }), [])
    }
  }
})

test('event notes and option notes own validated and localized references', () => {
  assert.deepEqual(templateErrors({}), [])
  for (const field of ['note', 'option']) {
    assert.ok(templateErrors({ [field]: '{2}' }).some((error) => error.includes('out of range')))
    assert.ok(templateErrors({ [field]: '' }).some((error) => error.includes('drops')))
  }
  const comment = localizeComment(noteFixture, noteTexts, {
    nodeIndex: new Map([['choice', { text: 'Choice' }]]),
    routeText: () => 'Route',
  })!
  assert.equal(selectSegmentText(comment.eventNoteSegments!), 'See Choice')
  assert.equal(selectSegmentText(comment.optionGroups[0].eventNoteSegments!), 'See Route')
})

test('formula and skip links carry the spoiler flags of both menu and choice', async (t) => {
  const server = await presentationServer()
  t.after(() => server.close())
  const { skipExplanation } = await server.ssrLoadModule('/src/skip-explanation.ts')
  const { loadUi } = await server.ssrLoadModule('/src/i18n.ts')
  await loadUi('en')
  const sectionId = 'public/apr-15'
  const index = new Map([
    ['apr15_0140', { sectionId, text: 'Source' }],
    ['apr15_0110', { sectionId, text: 'Menu', spoiler: true as const }],
    ['apr15_0130', { sectionId, text: 'Choice', spoiler: true as const, parentId: 'apr15_0110' }],
  ])
  const formula = formatConditionFormula(
    { kind: 'picked', ref: { sectionId, nodeId: 'apr15_0130' } },
    'en',
    index,
    guide.chunkValues('en', 'core'),
    { trueBranch: 'Y', falseBranch: 'N' },
  )
  const skip = skipExplanation({ id: 'apr15_0250' }, index, 'en')
  for (const segments of [formula[0].segments, skip.rules[0].segments] as CommentSelectSegment[][]) {
    assert.deepEqual(
      segments.filter((s) => s.kind === 'ref').map((s) => [s.text, s.spoiler]),
      [
        ['Menu', true],
        ['Choice', true],
      ],
    )
  }
})

test('formula rows preserve alternatives, route links, observations and De Morgan negation in every locale', () => {
  const leaf = (nodeId: string): ConditionFormula => ({ kind: 'picked', ref: { sectionId: 'public/apr-21', nodeId } })
  const index = new Map([
    ['menu', { text: 'M' }],
    ['a', { text: 'A', parentId: 'menu' }],
    ['b', { text: 'B', parentId: 'menu' }],
    ['scene', { text: 'S' }],
  ])
  for (const lang of searchLocales) {
    const format = (formula: ConditionFormula) =>
      formatConditionFormula(
        formula,
        lang,
        index,
        { ...guide.chunkValues(lang, 'core'), 'route.r.label': 'R' },
        { trueBranch: 'Y', falseBranch: 'N' },
      )
    const rows = format({
      kind: 'any',
      items: [
        { kind: 'all', routes: ['r'], items: [leaf('a'), leaf('b')] },
        { kind: 'observed', ref: { sectionId: 'public/apr-23', nodeId: 'scene' } },
      ],
    })
    assert.deepEqual(
      rows.map((row) => row.kind),
      ['case', 'case', 'outcome'],
    )
    assert.deepEqual(
      rows[0].segments.filter((s) => s.kind === 'ref').map((s) => s.text),
      ['R', 'M', 'A', 'M', 'B'],
    )
    assert.match(selectSegmentText(rows[1].segments), /4\/23.*S/)
    assert.match(selectSegmentText(rows[2].segments), { zh: /任一/, en: /any/, ja: /いずれか/ }[lang])
    const all = format({
      kind: 'all',
      items: [
        { kind: 'not', expr: { kind: 'all', items: [leaf('a'), { kind: 'not', expr: leaf('b') }] } },
        { kind: 'not', expr: leaf('b') },
      ],
    })
    assert.deepEqual(
      all.map((row) => row.kind),
      ['require', 'require', 'outcome'],
    )
    const [first, second, outcome] = all.map((row) => selectSegmentText(row.segments))
    const skipped = { zh: '未触发', en: 'skipped menu', ja: '未発生' }[lang]
    assert.ok(first.includes(skipped) && second.includes(skipped))
    assert.ok(first.endsWith({ zh: ' 或 ', en: ' or ', ja: ' または ' }[lang] + '4/21 · M → B'))
    assert.match(outcome, { zh: /全部/, en: /all/, ja: /すべて/ }[lang])
  }
})

test('every formula follows its two script branches in each locale', () => {
  for (const lang of searchLocales) {
    const { nodeIndex, core } = commentContext(lang)
    let count = 0
    for (const section of sections) {
      const { values } = readLocale(lang, 'sections/' + section.sectionId + '.json')
      const data = localizeSection(section, values, { lang, nodeIndex, core })
      for (const node of data.nodes.filter((n) => n.conditionFormula)) {
        count++
        const rows = node.formulaRules!
        const links = rows.flatMap((row) =>
          row.segments.flatMap((segment) =>
            segment.kind === 'ref' && segment.ref.kind === 'node' ? [segment.ref.nodeId] : [],
          ),
        )
        const formula = node.conditionFormula
        if (
          formula?.kind === 'observed' &&
          section.edges.some((edge) => edge.from === node.id && edge.to === formula.ref.nodeId)
        ) {
          const check = selectSegmentText(rows[0].segments)
          assert.ok(check.includes(core['formula.revisit']) && !check.includes(core['formula.observed']), node.id)
        }
        if (node.id === 'apr18_0770') assert.deepEqual(links, ['apr18_0520', 'apr18_0530'])
        if (node.id === 'apr23_0500') {
          assert.ok(links.includes('apr19_0310') && !links.includes('apr18_0590'))
          assert.ok(
            links.includes('apr15_0310') && !selectSegmentText(rows[1].segments).includes(core['formula.skipped']),
          )
        }
        assert.equal(rows.at(-1)?.kind, 'outcome')
        const result = selectSegmentText(rows.at(-1)!.segments)
        const { yes, no } = formulaBranches(section, node.id)
        const [left, right] = [nodeIndex.get(yes.id)!.text, nodeIndex.get(no.id)!.text]
        assert.ok(
          result.includes(
            {
              zh: '进入「' + left + '」',
              en: 'follow “' + left + '”',
              ja: '「' + left + '」、',
            }[lang],
          ) &&
            result.endsWith(
              {
                zh: '进入「' + right + '」。',
                en: 'otherwise follow “' + right + '”.',
                ja: '「' + right + '」へ進みます。',
              }[lang],
            ),
          result,
        )
        assert.throws(() =>
          formulaBranches({ ...section, edges: section.edges.filter((e) => e.to !== yes.id) }, node.id),
        )
        assert.throws(() =>
          formulaBranches(
            { ...section, nodes: section.nodes.map((n) => (n === no ? { ...n, scriptPoints: yes.scriptPoints } : n)) },
            node.id,
          ),
        )
      }
    }
    assert.equal(count, 32)
  }
})

test('the complete drawer catalog follows the six semantic contracts', () => {
  assert.equal(sections.length, 24)
  const owners = new Map(
    sections.flatMap((section) => section.nodes.map((node) => [node.id, section.sectionId] as const)),
  )
  assert.equal(owners.size, 1927)
  const counts = { 'choice-menu': 0, 'choice-option': 0, condition: 0, 'condition-branch': 0, ending: 0, event: 0 }
  const menus = boundMenus(menuTable)
  const kinds = new Map<string, string>()
  const saveMenus = new Map(getPlannerData().savePoints.map((point) => [point.menu, point.scope]))
  const drawerFeatures = new Map<string, Set<string>>()
  const cardFeatures = new Map<string, Set<string>>()
  const search = new Map(searchIndexes.zh.docs.map((doc) => [doc.nodeId, doc]))
  for (const section of sections) {
    const { values } = readLocale('zh', 'sections/' + section.sectionId + '.json')
    const localized = localizeSection(section, values, {
      choices: liveChoiceNodes(menuTable),
      liveMenuIds: [...liveChoices],
    })
    const attribution = buildOptionAttribution(localized, eventMarks)
    const chart = displayKinds(localized)
    for (const node of localized.nodes) {
      const model = classifyDetailNode(node, localized, liveChoices)
      assert.equal(chart.get(node.id), visualKind(model, node))
      assert.equal(search.get(node.id)?.kind, chart.get(node.id), node.id)
      for (const note of node.asideNotes ?? []) {
        assert.ok(
          search.get(node.id)?.fields?.some((field) => field.text === note),
          node.id,
        )
        assert.ok(!JSON.stringify(cardSlots(localized, node, attribution)).includes(note))
      }
      const id = node.id
      const kind = model.semanticKind
      const marks = attribution.eventMarksByNode.get(id) ?? []
      const paths = attribution.pathGroupsByParent.get(id) ?? []
      const comment = node.comment
      for (const group of comment?.optionGroups ?? []) {
        if (group.choices.length > 1) assert.ok(paths.includes(group), id + ' missing multi-step path')
      }
      const bindings = menus.filter((menu) => menu.parentId === id)
      const metadata = menuTable.nodes[id]
      const features = new Set<string>()
      function feature(name: string, present: unknown) {
        if (present) features.add(kind + '/' + name)
      }
      const scope = saveMenus.get(id)
      if (scope) feature(scope, true)
      feature('aside', node.asideNotes?.length)
      feature('script', metadata?.scriptNoteId)
      feature('routes', node.routeBadges.length)
      feature('events', marks.length)
      feature('title', comment?.title && comment.title !== node.text)
      feature('summary', comment?.summary)
      feature('caution', comment?.caution)
      feature('select', comment?.selectSegments.length)
      feature('rules', comment?.rules?.length)
      feature('event-note', comment?.eventNote && !comment.optionGroups.length)
      feature('option-groups', comment?.optionGroups.length)
      feature(
        'path',
        paths.some((group) => group.choices.length > 1),
      )
      feature('return-menu', metadata?.returnMenuId)
      for (const jump of node.jumps) feature(jump.kind, true)
      switch (model.semanticKind) {
        case 'choice-menu':
          feature('plain', !comment && !node.asideNotes?.length && bindings.length === 1)
          feature('alternatives', bindings.length > 1)
          feature(
            'variants',
            bindings.some((menu) => menu.variants?.length),
          )
          for (const choice of bindings.flatMap((menu) => menu.choices)) {
            if (choice.outcome) feature(choice.outcome.kind, true)
            feature('extra', choice.extra)
          }
          break
        case 'choice-option':
          feature(
            'parent-note',
            hasRemainingCommentBody(model.parent, attribution.pathGroupsByParent.get(model.parent.id) ?? []),
          )
          feature('attributed', attribution.attributedGroupsByNode.has(id))
          feature('parent-caution', model.parent.comment?.caution)
          feature('referenced-menus', metadata?.menuRefs?.length)
          feature('reduced', node.returnsToReducedMenu)
          break
        case 'condition':
          feature('reference', node.conditionRef)
          feature('historical-menu', bindings.length)
          feature('formula', node.conditionFormula)
          feature('formula-with-reference', node.conditionFormula && node.conditionRef)
          feature('formula-without-comment', node.conditionFormula && !comment)
          feature('named-branches', node.conditionFormula && values[formulaBranches(section, id).yes.textId] !== '是')
          if (node.progressRequirement?.kind === 'orbs') {
            const requirement = node.progressRequirement
            feature('orbs-minimum', 'minimum' in requirement)
            feature('orbs-exact', 'exact' in requirement)
            feature('orbs-maximum', 'maximum' in requirement)
          } else if (
            node.conditionBasis &&
            !node.conditionFormula &&
            !comment?.rules &&
            !comment?.selectSegments.length
          )
            feature(node.conditionBasis, true)
          break
        case 'condition-branch':
          feature('choice', node.choiceRef)
          feature('deduplicated', node.choiceRef && model.parent.conditionRef)
          feature('fallback', !node.choiceRef && model.parent.conditionRef)
          feature('no-source', !model.source)
          feature('includes-skipped', node.includesSkipped)
          feature('formula-skip', model.parent.conditionFormula && node.skipBadge)
          feature('skipped-only', section.nodes.find((n) => n.id === id)?.skippedOnly)
          break
        case 'ending':
          feature('masked', node.spoiler)
          feature(/Bad Ending/.test(node.text) ? 'bad' : 'positive', true)
          break
        case 'event':
          feature(node.dateRole ?? node.optionStyle ?? 'narrative', true)
          feature('context', model.context)
          feature('event-requirement', node.progressRequirement?.kind === 'event')
          break
      }
      drawerFeatures.set(id, features)
      const slots = new Set<string>([visualKind(model, node)])
      for (const badge of node.routeBadges) slots.add('badge-' + badge.effect)
      if (node.skipBadge) slots.add(node.skipBadge)
      if (scope) slots.add('save-point')
      if (marks.length) slots.add('event-badge')
      if (marks.length > 2) slots.add('event-count')
      if (hasRemainingCommentBody(node, paths)) slots.add('note')
      if (node.conditionRef) slots.add('source')
      if (node.dateRole === 'exit') slots.add('date-exit')
      else for (const jump of node.jumps) slots.add('jump-' + jump.kind)
      if (node.returnsToReducedMenu) slots.add('reduced-return')
      cardFeatures.set(id, slots)
      counts[model.semanticKind]++
      kinds.set(node.id, model.semanticKind)
      if (model.semanticKind === 'condition-branch') {
        assert.deepEqual(model.source, node.choiceRef ?? model.parent.conditionRef)
        if (model.source) assert.equal(owners.get(model.source.nodeId), model.source.sectionId)
      }
      if (model.semanticKind === 'choice-menu') {
        const live = bindings.filter((menu) => menu.role === 'live-choice')
        assert.ok(live.length)
        for (const { choices } of live)
          for (const { nodeId } of choices) {
            if (!nodeId) continue
            const dest = owners.get(nodeId)
            assert.ok(dest)
            assert.equal(showChoiceDestination('current', section.sectionId, dest), dest !== section.sectionId)
          }
      }
    }
  }
  assert.deepEqual(counts, {
    'choice-menu': 297,
    'choice-option': 652,
    condition: 244,
    'condition-branch': 469,
    ending: 49,
    event: 216,
  })
  const story = (name: string) => fs.readFileSync('packages/web/src/stories/' + name + '.stories.tsx', 'utf8')
  const catalog = story('node-detail-panel')
  const cards = story('flowchart-node-card')
  for (const source of [catalog, cards, story('side-sheet')]) {
    assert.doesNotMatch(
      source,
      /Card state|Sample node|Tell Kyou you were worried|Mark as walked|Approach the school|label:\s*['"]['"]/,
    )
    assert.ok(source.includes('loadExamples(') && source.includes('storyLocale(globals)'))
  }
  for (const kind of Object.keys(cardKinds) as (keyof typeof cardKinds)[]) {
    const name = kind
      .split('-')
      .map((part) => part[0].toUpperCase() + part.slice(1))
      .join('')
    assert.ok(catalog.includes(`export const ${name} = gallery('${kind}')`))
    for (const id of detailStoryExamples[kind]) assert.equal(kinds.get(id), kind, id)
  }
  for (const name of Object.keys(cardStoryExamples))
    assert.ok(cards.includes(`export const ${name} = cards('${name}')`))
  function checkCoverage(examples: string[], features: Map<string, Set<string>>) {
    const all = new Set([...features.values()].flatMap((set) => [...set]))
    const shown = new Set(examples.flatMap((id) => [...features.get(id)!]))
    assert.deepEqual(shown, all)
    return shown.size
  }
  const detailIds = Object.values(detailStoryExamples).flat()
  assert.equal(new Set(detailIds).size, detailIds.length)
  const drawers = checkCoverage(detailIds, drawerFeatures)
  const surfaces = checkCoverage(Object.values(cardStoryExamples).flat(), cardFeatures)
  assert.ok(drawers >= 48)
  assert.ok(surfaces >= 20)
  console.log(`Storybook covers ${drawers} drawer capabilities and ${surfaces} card kinds and slots`)
  for (const file of ['node-detail-panel.tsx', 'node-schema.ts', 'game-menu.tsx', 'flowchart-node-card.tsx']) {
    const source = fs.readFileSync(new URL('../../packages/web/src/' + file, import.meta.url), 'utf8')
    assert.doesNotMatch(source, /\b[a-z][a-z0-9_]*_\d{4}\b/i)
  }
  assert.ok(showChoiceDestination('current', 'a', 'b'))
  assert.ok(showChoiceDestination('referenced', 'a', 'a'))
  assert.ok(showChoiceDestination('historical', 'a', 'a'))
})

test('strict Zod contracts reject unknown, missing, malformed and misplaced fields', () => {
  const section = guide.sections.get('public/apr-21')!
  const condition = section.nodes.find((n) => n.id === 'apr21_0530')!
  const branch = section.nodes.find((n) => n.id === 'apr21_0540')!
  assert.ok(!schemas.section.safeParse({ ...section, unknown: true }).success)
  const annotated = section.nodes.find((node) => node.comment)!
  assert.ok(!schemas.node.safeParse({ ...annotated, comment: { ...annotated.comment, number: '1' } }).success)
  for (const patch of [
    { text: 'raw' },
    { clicks: undefined },
    { conditionRef: { ...condition.conditionRef, unknown: true } },
    { conditionFormula: { kind: 'not', expr: { kind: 'picked', ref: {} } } },
    { conditionFormula: { kind: 'any', contextChoice: 'absent', items: [{ kind: 'picked', ref: branch.choiceRef }] } },
    { routeBadges: [{ side: 'middle', key: 'key', effect: 'enter' }] },
    { jumps: [{ kind: 'retry', internal: true, target: {} }] },
  ])
    assert.ok(!schemas.node.safeParse({ ...condition, ...patch }).success)
  for (const patch of [
    { choiceRef: branch.choiceRef },
    { includesSkipped: false },
    { dateRole: 'entry' },
    { conditionRef: undefined },
    { conditionBasis: 'counter' },
    { live: true },
  ])
    assert.ok(!schemas.semantic.safeParse({ ...condition, semanticKind: 'condition', live: false, ...patch }).success)
  for (const patch of [
    { conditionRef: condition.conditionRef },
    { conditionFormula: { kind: 'picked', ref: branch.choiceRef } },
    { returnsToReducedMenu: true },
    { terminal: true },
    { live: true },
    { choiceRef: undefined, includesSkipped: true },
    { skippedOnly: true },
  ])
    assert.ok(
      !schemas.semantic.safeParse({ ...branch, semanticKind: 'condition-branch', live: false, ...patch }).success,
    )
  const failures: string[] = []
  checkNodeSchema(section, new Set([...liveChoices, branch.id]), (ok, msg) => {
    if (!ok) failures.push(msg)
  })
  assert.equal(failures.length, 1)
  assert.match(failures[0], /apr21_0540/)
})

test('flowchart cards never accept or measure prose notes', () => {
  for (const path of [
    'packages/web/src/flowchart-node-card.tsx',
    'packages/web/src/chart.tsx',
    'packages/web/src/layout.ts',
    'scripts/web/check-geometry.ts',
    'packages/web/src/card-slots.ts',
    'packages/web/src/stories/flowchart-node-card.stories.tsx',
  ]) {
    assert.doesNotMatch(
      fs.readFileSync(path, 'utf8'),
      /asideNotes|asideNoteIds|\basides\b|comment\??\.(summary|caution|eventNote)/,
    )
  }
})

test('compact badges reserve their icon exactly once and wrap into two rows', () => {
  const height = measureCardHeight(
    {
      title: 'Choice',
      hasIcon: true,
      actions: [],
      badges: [
        { kind: 'exit', label: 'A' },
        { kind: 'exit', label: 'B' },
        { kind: 'event', label: 'Event' },
        { kind: 'event', label: 'Other' },
      ],
    },
    { measureText: (label) => (label.length === 1 ? 11 : 66) },
  )
  assert.equal(height, 86)
})

test('Markdown retains punctuation and neutralizes image syntax inside labels', () => {
  assert.equal(markdownLink('Hello! ![alt](url)', '/'), String.raw`[Hello! \!\[alt\](url)](/)`)
})

test('deterministic outcomes partition reachable parent histories after regeneration', () => {
  function errors(mutate: (section: NeutralSection, child: NeutralNode) => void, day: string, id: string) {
    const input = loadGuide()
    const section = input.sections.get('public/apr-' + day)!
    mutate(
      section,
      section.nodes.find((n) => n.id === id)!,
    )
    const { graph, source } = generateGraph(input)
    const failures: string[] = []
    checkSkipCauses(input.skipCauses, source, graph, (ok, message) => {
      if (!ok) failures.push(message)
    })
    return failures.join('\n')
  }
  const narrow = errors(
    (_, child) => {
      delete child.choiceRef
      delete child.includesSkipped
      child.skippedOnly = true
    },
    '18',
    'apr18_0780',
  )
  assert.match(narrow, /uncovered parent history .*apr18_0770.*apr18_0780.*witness.*"apr18_0520":"apr18_0540"/)
  const deleted = errors(
    (section, child) => {
      section.edges = section.edges.filter((e) => e.to !== child.id)
    },
    '15',
    'apr15_0240',
  )
  assert.match(
    deleted,
    /uncovered parent history .*apr15_0230.*detachedOutcomes.*apr15_0240.*witness.*"apr15_0140":"apr15_0160"/,
  )
  const overlap = errors(
    (_, child) => {
      child.choiceRef = { sectionId: 'public/apr-15', nodeId: 'apr15_0150' }
    },
    '15',
    'apr15_0240',
  )
  assert.match(overlap, /conflicting outcomes .*apr15_0230.*apr15_0240.*apr15_0250.*witness.*"apr15_0140":"apr15_0150"/)
  const plain = errors(
    (_, child) => {
      delete child.choiceRef
      delete child.includesSkipped
    },
    '18',
    'apr18_0780',
  )
  assert.match(plain, /absent-only badge accepts an answer .*apr18_0770.*apr18_0780.*witness.*apr18_0540/)
})

test('every skipped condition branch has verified incoming paths', () => {
  const { graph: planner } = generateGraph(guide)
  assert.deepEqual(new Set(planner.sections), new Set(sections.map((section) => section.sectionId)))
  assert.equal(planner.sections.length, 24)
  const data = structuredClone(guide.skipCauses)
  const verify = (rendered?: ReturnType<typeof checkSkipCauses>['paths']) =>
    checkSkipCauses(data, sections, generateGraph(guide).graph, (ok, message) => assert.ok(ok, message), rendered)
  const { paths, ...counts } = verify()
  assert.equal(counts.branches, Object.keys(paths).length)
  assert.equal(counts.sources, Object.keys(data.causes).length)
  const conditions = sections.flatMap((s) => s.nodes).filter((n) => n.kind === 'condition')
  assert.equal(counts.coverage.formulas, conditions.filter((n) => n.conditionFormula).length)
  assert.equal(
    counts.coverage.directMenus,
    conditions.filter((n) => n.conditionRef && planner.questions[n.conditionRef.nodeId]).length,
  )
  assert.deepEqual(paths.kappei_0110.items.map((row) => row.nodeId).sort(), [
    'apr23_0950',
    'apr23_0990',
    'apr24_0610',
    'apr24_0650',
  ])
  const nested = paths.apr24_0650
  const [first, ...rest] = nested.items
  const project = (items: typeof rest) => verify({ ...paths, apr24_0650: { ...nested, items } })
  assert.throws(
    () => project([{ ...first, parentId: rest[0].parentId }, ...rest]),
    /apr24_0650: incompatible skip path/,
  )
  assert.throws(() => project([first, first, ...rest]), /apr24_0650: duplicate skip path/)
  assert.throws(() => project(rest), /apr24_0650: missing skip path /)
  const node = (id: string) => sections.flatMap((s) => s.nodes).find((n) => n.id === id)!
  assert.equal(paths.gunfight_0460.source, 'apr24_0380')
  assert.equal(node('gunfight_0440').choiceRef?.nodeId, 'apr24_0400')
  const trigger = node('gunfight_0370')
  const absentOnly = node('gunfight_0380')
  assert.ok(trigger.choiceRef && !trigger.includesSkipped && !trigger.routeBadges.length)
  trigger.routeBadges.push(...absentOnly.routeBadges)
  assert.throws(verify, /skip belongs to the absent-only sibling/)
  trigger.routeBadges.pop()
  // Keep the null-only edge while claiming the badge also covers an answer.
  assert.ok(absentOnly.skippedOnly && !absentOnly.choiceRef && !absentOnly.includesSkipped)
  absentOnly.includesSkipped = true
  assert.throws(verify, /gunfight_0380: mixed badge lacks an answer for gunfight_0080/)
  delete absentOnly.includesSkipped
  for (const lang of searchLocales) {
    const index = buildNodeIndex(lang)
    for (const { expr } of Object.values(data.causes))
      for (const { ref, parentId } of expr.items) {
        for (const id of [parentId, ref.nodeId]) {
          assert.equal(index[id].sectionId, ref.sectionId)
          assert.ok(index[id].text.trim(), lang + ' skip link ' + id)
        }
      }
  }
  const impossible = node('tomoyo_0750')
  impossible.routeBadges.push({ side: 'right', effect: 'untrigger', key: 'not-triggered' })
  assert.throws(verify, /tomoyo_0750: unreachable skipped menu/)
  // The regenerated choice gate accepts null, but no skipped history reaches this condition.
  impossible.includesSkipped = true
  assert.throws(verify, /tomoyo_0750: unreachable skipped menu/)
  delete impossible.includesSkipped
  impossible.routeBadges.pop()
  const incompatible = data.causes.apr22_0730.bypasses!.find((b) => b.nodeId === 'apr22_0710')!
  const branch = paths.apr23_0990
  assert.throws(
    () => verify({ ...paths, apr23_0990: { ...branch, items: [...branch.items, incompatible] } }),
    /apr23_0990: incompatible skip path apr22_0710/,
  )
  assert.throws(() => verify({ ...paths, apr23_0990: { ...branch, items: [] } }), /missing skip paths/)
  for (const [source, cause] of Object.entries(data.causes)) {
    if (!cause.bypasses) continue
    for (const [i, row] of cause.bypasses.entries()) {
      cause.bypasses.splice(i, 1)
      assert.throws(verify, new RegExp(source + ': missing bypass ' + row.parentId + '→' + row.nodeId))
      cause.bypasses.splice(i, 0, row)
    }
  }
  const third = data.causes.apr23_1000.bypasses!
  third.push({ parentId: 'apr23_0530', nodeId: 'apr23_0540' })
  assert.throws(verify, /invalid bypass/)
  third.pop()
  const help = data.causes.apr22_0500.bypasses![0]
  help.nodeId = 'apr22_0480'
  assert.throws(verify, /invalid bypass/)
  help.nodeId = 'apr22_0490'
  const cause = data.causes.after_story_0820
  delete data.causes.after_story_0820
  assert.throws(verify, /after_story_1170: missing skip cause/)
  data.causes.after_story_0820 = cause
  cause.expr.items[0] = data.causes.after_story_0110.expr.items[0]
  assert.throws(verify, /after_story_0820: uncovered skip path/)
  cause.expr.items = []
  assert.equal(schemas.skipCauses.safeParse(data).success, false)
})

test('brand dango mark and favicon stay lineless, flat, and geometrically synced', () => {
  const favicon = fs.readFileSync('packages/web/public/favicon.svg', 'utf8')
  const brand = fs.readFileSync('packages/web/src/brand.tsx', 'utf8')
  const dangoBlock = brand.slice(brand.indexOf('export function DangoSvg'))
  for (const [name, src] of [
    ['favicon.svg', favicon],
    ['DangoSvg', dangoBlock],
  ]) {
    assert.doesNotMatch(src, /\bstroke\b|stroke-/i, `${name} must stay lineless`)
    assert.doesNotMatch(src, /Gradient|clipPath/i, `${name} must stay flat without gradients or clip paths`)
  }
  const paths = (src: string) => [...src.matchAll(/\bd="([^"]+)"/g)].map((match) => match[1])
  const ellipses = (src: string) =>
    [...src.matchAll(/<ellipse\s+cx="([^"]+)"\s+cy="([^"]+)"\s+rx="([^"]+)"\s+ry="([^"]+)"/g)].map((m) => m.slice(1, 5))
  assert.deepEqual(paths(favicon), paths(dangoBlock))
  assert.equal(paths(favicon).length, 4)
  assert.deepEqual(ellipses(favicon), ellipses(dangoBlock))
  assert.equal(ellipses(favicon).length, 2)
  const sakura = brand.match(/sakura:\s*\{([^}]+)\}/)?.[1] ?? ''
  const sakuraHexes = [...sakura.matchAll(/#[0-9a-f]{6}/gi)].map((m) => m[0].toLowerCase())
  const faviconDangoHexes = [...favicon.slice(favicon.indexOf('<g ')).matchAll(/fill="(#[0-9a-f]{6})"/gi)].map((m) =>
    m[1].toLowerCase(),
  )
  assert.equal(sakuraHexes.length, 4)
  assert.deepEqual([...new Set(faviconDangoHexes)], sakuraHexes)
})

test('Steam catalog rejects broken order, duplicate names, invalid fields and missing translations', () => {
  assert.ok(steamCatalogSchema.safeParse(STEAM_ACHIEVEMENTS).success)
  for (const patch of [
    { flag: 102 },
    { id: 'ACH_FUKO' },
    { targetId: 'wrong' },
    { ja: { title: '', description: 'x' } },
  ]) {
    assert.equal(
      steamCatalogSchema.safeParse([{ ...STEAM_ACHIEVEMENTS[0], ...patch }, ...STEAM_ACHIEVEMENTS.slice(1)]).success,
      false,
    )
  }
})

test('Steam progress and hidden slots agree with the graph without loading it on the home page', () => {
  const data = getPlannerData()
  assert.deepEqual(orbKeys, new Set(data.targets.filter((t) => t.kind === 'orb').map((t) => 'clear:' + t.flag)))
  const all: string[] = []
  for (const a of STEAM_ACHIEVEMENTS) {
    if (a.kind === 'all-achievements') continue
    if (a.kind === 'target') {
      const t = data.targets.find((item) => item.id === a.targetId)!
      const key = achievementTargetKey(a)
      if (key.startsWith('clear:')) {
        const source = data.clears[Number(key.slice(6))]
        assert.equal(source.split('_')[0], t.id.split('_')[0])
        assert.ok(isAchievementUnlocked(a, [key]))
      } else assert.equal(key, t.kind === 'achievement' ? achievementKey(a.id) : (t.eventKey ?? t.id))
      all.push(key)
    } else all.push(achievementKey(a.id))
  }
  assert.equal(unlockedAchievementCount(all), 22)
  const marks = STEAM_ACHIEVEMENTS.filter((a) => a.kind !== 'all-achievements').map((a) => achievementKey(a.id))
  for (const key of marks) assert.equal(unlockedAchievementCount(marks.filter((k) => k !== key)), 20)
  for (const lang of ['zh-CN', 'en', 'ja'] as const) {
    for (const [i, a] of STEAM_ACHIEVEMENTS.entries()) {
      const locked = presentAchievement(a, lang, true, [])
      assert.equal(locked.masked, i >= 2)
      if (locked.masked) {
        assert.ok(locked.title.endsWith('#' + (i - 1)))
        assert.notEqual(
          locked.description,
          guide.catalogs[lang === 'zh-CN' ? 'zh' : lang].achievements[a.id].description,
        )
        if (i > 2) assert.deepEqual(presentAchievement(a, lang, true, ['clear:1']), locked)
      }
      for (const view of [
        presentAchievement(a, lang, false, []),
        presentAchievement(a, lang, true, [achievementKey(a.id)]),
      ]) {
        assert.equal(view.title, guide.catalogs[lang === 'zh-CN' ? 'zh' : lang].achievements[a.id].title)
        assert.equal(view.description, guide.catalogs[lang === 'zh-CN' ? 'zh' : lang].achievements[a.id].description)
      }
    }
  }
})

test('visiting cards alone does not unlock gamebook or Jet Saito achievements', () => {
  const book = STEAM_ACHIEVEMENTS.find((a) => a.id === 'ACH_GAMEBOOK')!
  assert.equal(isAchievementUnlocked(book, ['apr20_0360', 'apr20_0690', 'apr20_0780']), false)
  assert.equal(isAchievementUnlocked(book, ['ach:ACH_GAMEBOOK']), true)
  const jet = STEAM_ACHIEVEMENTS.find((a) => a.id === 'ACH_JET_SAITOU')!
  assert.equal(isAchievementUnlocked(jet, ['apr22_0870']), false)
  assert.equal(isAchievementUnlocked(jet, ['ach:ACH_JET_SAITOU']), true)
})

test('Steam unlocks distinguish spent Light Orbs, held totals and shared Fuko clears', () => {
  const unlocked = (id: string, ...keys: string[]) =>
    isAchievementUnlocked(
      STEAM_ACHIEVEMENTS.find((a) => a.id === id)!,
      keys,
    )
  for (const key of ['clear:2', 'fuuko_1700', 'fuuko_1860', 'fuuko_1870']) assert.ok(unlocked('ACH_FUKO', key))
  assert.ok(unlocked('ACH_FIRST_LIGHT', 'clear:3', 'clear:32'))
  assert.ok(!unlocked('ACH_FIRST_LIGHT', 'clear:1'))
  assert.ok(!unlocked('ACH_ALL_LIGHTS', ...orbKeys))
  const slots = Array.from({ length: 13 }, (_, i) => 'orb:' + (i + 1))
  assert.ok(!unlocked('ACH_ALL_LIGHTS', ...slots.slice(1)))
  assert.ok(unlocked('ACH_ALL_LIGHTS', ...slots))
})

test('recursive UI validation rejects nested locale literals, including in i18n.ts', (t) => {
  const root = fs.mkdtempSync(join(tmpdir(), 'guide-ui-'))
  t.after(() => fs.rmSync(root, { recursive: true }))
  fs.mkdirSync(join(root, 'src', 'nested', 'deep'), { recursive: true })
  const literal = "{ 'zh-CN': 'a', en: 'b', ja: 'c' }"
  fs.writeFileSync(join(root, 'src/i18n.ts'), 'const LANGUAGE_LABELS = ' + literal + '\nconst other = ' + literal)
  fs.writeFileSync(join(root, 'src/nested/deep/new.tsx'), 'export const LANGUAGE_LABELS = ' + literal)
  fs.writeFileSync(join(root, 'src/nested/deep/new.test.ts'), 'const ignored = ' + literal)
  fs.writeFileSync(join(root, 'vite-new-plugin.ts'), 'export const copy = ' + literal)
  assert.deepEqual(validateUi(root, {}).sort(), [
    'inline locale copy at src/i18n.ts:2',
    'inline locale copy at src/nested/deep/new.tsx:1',
    'inline locale copy at vite-new-plugin.ts:1',
  ])
})

test('catalog owners and translations must match the checked guide', () => {
  const catalog = structuredClone(guide.catalogs.en)
  delete catalog.achievements.ACH_PROLOGUE
  rejectGuide('locales/en/catalog.json', catalog, /catalog owners for achievements/)
  rejectGuide('locales/en/catalog.json', { ...guide.catalogs.en, endings: {} }, /Unrecognized key/)
  rejectGuide('locales/en/catalog.json', { ...guide.catalogs.en, masks: {} }, /Unrecognized key/)
})

test('node-owned spoiler fields require complete bindings and valid localized labels', () => {
  const file = 'sections/after-story.json'
  const section = guide.sections.get('after-story')!
  const ending = section.nodes.find((n) => n.id === guide.saveEnding)!
  const reject = (change: object, reason: RegExp) =>
    rejectGuide(file, { ...section, nodes: section.nodes.map((n) => (n === ending ? { ...n, ...change } : n)) }, reason)
  reject({ spoiler: false }, /spoiler/)
  reject({ spoiler: undefined }, /Expected one masked RealLive ending/)
  reject({ endingMeta: { safeTagId: 'missing', guideNoteId: 'missing' } }, /safeTagId/)
  reject({ endingMeta: { safeTagId: 'missing' } }, /Invalid input/)
  reject({ endingMeta: { ...ending.endingMeta, guideNoteId: 'extra' } }, /Invalid input/)
  reject({ endingMeta: undefined }, /Expected one masked RealLive ending/)
  const copy = structuredClone(section)
  Object.assign(
    copy.nodes.flatMap((n) => n.routeBadges).find((b) => b.spoiler)!,
    { spoiler: false },
  )
  rejectGuide(file, copy, /spoiler/)
  for (const lang of searchLocales) {
    const path = 'locales/' + lang + '/' + file
    for (const field of ['safeTag', 'guideNote', 'spoilerNote']) {
      const chunk = readGuideJson(path) as { values: Record<string, string> }
      chunk.values['node.missing.' + field] = 'Orphan'
      rejectGuide(path, chunk, /unowned node label/)
    }
    for (const key of Object.values(ending.endingMeta!)) {
      for (const value of [undefined, '  ', '<red>']) {
        const chunk = readGuideJson(path) as { values: Record<string, string> }
        if (value === undefined) delete chunk.values[key]
        else chunk.values[key] = value
        rejectGuide(path, chunk, /invalid .*Id|locale key mismatch/)
      }
    }
  }
})

test('all Steam titles, minigame aliases and ending fields reach their declared destinations', (t) => {
  for (const lang of searchLocales) {
    const catalog = guide.catalogs[lang]
    const raw = searchers[lang]
    const safe = createSearcher(searchIndexes[lang], true)
    const minigame = { zh: '小游戏', en: 'minigame', ja: 'ミニゲーム' }[lang]
    assert.equal(guide.achievements.length, 22)
    assert.equal(searchIndexes[lang].aggregates.length, 3)
    for (const item of guide.achievements) {
      const { title, description } = catalog.achievements[item.id]
      const destination = item.kind === 'target' ? item.targetId : item.kind === 'prologue' ? item.nodeId : undefined
      const owns = (hit: SearchDoc) =>
        destination
          ? hit.nodeId === destination
          : hit.kind === 'achievement' && hit.achievementId === item.id && !hit.nodeId && !hit.sectionId
      for (const query of [title, description]) {
        assert.ok(raw(query).some(owns), lang + ' ' + query)
        // Some public scenes share a title with a hidden achievement.
        // Only the independently public fields may remain in those results.
        const hits = safe(query)
        if (item.hidden)
          assert.ok(
            !hits.some((hit) => hit.achievementId === item.id || hit.fields?.some((field) => field.source === item.id)),
            query,
          )
        else assert.ok(hits.some(owns), query)
      }
    }
    for (const search of [raw, safe]) assert.equal(search(minigame)[0]?.nodeId, 'gunfight_0760')
    const endings = Object.entries(guide.buildNodeIndex(lang)).filter(([, entry]) => entry.endingMeta)
    assert.equal(endings.length, 51)
    for (const [id, entry] of endings) {
      const { safeTag, guideNote, spoilerNote } = entry.endingMeta!
      assert.equal(Boolean(spoilerNote), entry.sectionId === 'after-story', id)
      for (const text of [safeTag, guideNote, spoilerNote]) {
        if (!text) continue
        assert.ok(
          raw(text).some((hit) => hit.nodeId === id),
          lang + '/' + id + ' ' + text,
        )
        if (text !== spoilerNote)
          assert.ok(
            safe(text).some((hit) => hit.nodeId === id),
            text,
          )
      }
    }
    t.diagnostic(lang + ': 22 achievements, ' + endings.length + ' ending owners')
  }
})

test('shared badge names remain searchable only at public occurrences under the shield', () => {
  const sentinel = 'SharedBadgeSentinel'
  const changed = loadGuide((file) => {
    const data = readGuideJson(file)
    if (file.endsWith('/core.json')) {
      const { values } = data as { values: Record<string, string> }
      values['badge.fuko.label'] = sentinel
    }
    return data
  })
  const indexes = generateSearchIndexes(changed)
  for (const lang of searchLocales) {
    const entries = Object.values(changed.buildNodeIndex(lang))
    assert.equal(entries.flatMap((entry) => entry.spoilerBadges ?? []).length, 22)
    const index = indexes[lang]
    const raw = createSearcher(index, false)(sentinel)
    const safe = createSearcher(index, true)(sentinel)
    assert.ok(raw.some((hit) => hit.sectionId === 'after-story'))
    assert.ok(safe.length)
    assert.ok(safe.every((hit) => hit.sectionId !== 'after-story'))
  }
})

test('regenerating with every protected field changed preserves complete shielded results', (t) => {
  const sentinels = new Set<string>()
  function sentinel() {
    const value = 'ProtectedSentinel' + sentinels.size
    sentinels.add(value)
    return value
  }
  const protectedBadges: string[] = []
  const changed = loadGuide((file) => {
    const data = readGuideJson(file)
    // Give protected occurrences their own test labels so a shared public badge stays unchanged.
    if (file.startsWith('sections/')) {
      for (const node of (data as NeutralSection).nodes) {
        for (const badge of node.routeBadges) {
          if (!badge.spoiler) continue
          badge.key = 'protected' + protectedBadges.length
          protectedBadges.push('badge.' + badge.key + '.label')
        }
      }
    }
    if (file.endsWith('/core.json')) {
      const { values } = data as { values: Record<string, string> }
      for (const key of protectedBadges) values[key] = sentinel()
    }
    if (file.endsWith('/catalog.json')) {
      const catalog = data as typeof guide.catalogs.en
      for (const item of guide.achievements) {
        if (item.hidden) Object.assign(catalog.achievements[item.id], { title: sentinel(), description: sentinel() })
      }
    }
    if (file.includes('/sections/')) {
      const { values } = data as { values: Record<string, string> }
      for (const { node } of guide.nodeIndex.values()) {
        if (node.spoiler && Object.hasOwn(values, node.textId)) values[node.textId] = sentinel()
        const meta = node.endingMeta
        if (meta && 'spoilerNoteId' in meta && Object.hasOwn(values, meta.spoilerNoteId))
          values[meta.spoilerNoteId] = sentinel()
      }
    }
    return data
  })
  assert.equal(protectedBadges.length, 22)
  assert.equal(sentinels.size, 3 * (4 + 40 + 14 + 22))
  const regenerated = generateSearchIndexes(changed)
  for (const lang of searchLocales) {
    const materialize = (index: (typeof searchIndexes)[typeof lang]) =>
      index.publicDocs.map((doc) => (typeof doc === 'number' ? index.docs[doc] : doc))
    assert.deepEqual(materialize(regenerated[lang]), materialize(searchIndexes[lang]))
    assert.deepEqual(regenerated[lang].publicAggregates, searchIndexes[lang].publicAggregates)
    const before = createSearcher(searchIndexes[lang], true)
    const after = createSearcher(regenerated[lang], true)
    assert.equal(JSON.stringify(regenerated[lang].publicDocs), JSON.stringify(searchIndexes[lang].publicDocs))
    assert.equal(
      JSON.stringify(regenerated[lang].publicAggregates),
      JSON.stringify(searchIndexes[lang].publicAggregates),
    )
    const { achievements, eventAliases } = guide.catalogs[lang]
    const queries = new Set([
      '4/20',
      'Fuko',
      '光',
      'Tomoyo route',
      'endign',
      'ProtectedSentinel',
      ...sentinels,
      ...Object.values(eventAliases),
      ...Object.values(achievements).flatMap((a) => [a.title, a.description, ...(a.safeAliases ?? [])]),
    ])
    for (const entry of Object.values(guide.buildNodeIndex(lang))) {
      for (const value of Object.values(entry.endingMeta ?? {})) queries.add(value)
      if (entry.spoiler) queries.add(entry.text)
    }
    queries.add(hiddenTitle[lang])
    for (const query of queries) assert.deepEqual(after(query), before(query), lang + ' ' + query)
    t.diagnostic(lang + ': ' + queries.size + ' identical ranked result sets including scores and previews')
  }
})

test('checked section resolution rejects conflicting rule and ending declarations', () => {
  function reject(id: string, patch: object, pattern: RegExp) {
    const section = guide.owners.get(id)!
    const file = 'sections/' + section + '.json'
    const raw = readGuideJson(file) as NeutralSection
    Object.assign(
      raw.nodes.find((n) => n.id === id)!,
      patch,
    )
    rejectGuide(file, raw, pattern)
  }
  reject('nagisa_0390', { conditionMatch: { kind: 'inverted' } }, /Redundant/)
  const guard = guide.nodeIndex.get('tomoyo_0900')!.node.persistentGuard!
  reject(
    'tomoyo_0900',
    { persistentGuard: { ...guard, absent: undefined }, conditionMatch: { kind: 'inverted' } },
    /Redundant/,
  )
  reject('nagisa_1671', { conditionMatch: { kind: 'inverted' } }, /Redundant/)
  for (const id of ['nagisa_0980', 'nagisa_1100', 'nagisa_1600'])
    reject(id, { conditionMatch: undefined }, /stage outcome/)
  reject('apr23_0560', { endingKind: undefined }, /endingKind/)
  reject('apr23_0560', { endingKind: 'unknown' }, /endingKind/)
  reject('apr23_0560', { presentation: 'bad' }, /endingKind/)
  reject('nagisa_0390', { endingKind: 'bad' }, /endingKind/)
  reject('apr18_0300', { requiresClause: 'missing' }, /Unknown clause/)
})

test('save markers require planner visit evidence and the physical options of one Steam menu', () => {
  const data = getPlannerData()
  const engine = createPathPlanner(data)
  const plan = engine.plan('fujibayashi_0680', [])
  const { savePoints, saveDates, saveChoices } = data
  const catalog = { savePoints, saveDates, saveChoices }
  const render = (label: (id: string) => string) =>
    activeSavePoints(catalog, () => false, label, JSON.stringify, String, plan)
  const points = render((id) => id)
  const identity = (entries: typeof points) =>
    [...entries].map(([menu, point]) => [menu, point.arms.map((a) => [a.choice, a.destinations.map((d) => d.id)])])
  for (const locale of ['zh', 'en', 'ja'] as const) {
    const index = guide.buildNodeIndex(locale)
    assert.deepEqual(identity(render((id) => index[id].text)), identity(points))
  }
  assert.deepEqual(identity(render(() => 'same')), identity(points))
  assert.ok(points.has('fujibayashi_0200'))
  assert.ok(!points.has('apr18_0290'))
  for (const point of savePoints)
    for (const arm of point.arms)
      for (const id of arm.targets) {
        for (const alternative of data.forks?.[arm.choice]?.[id] ?? []) {
          assert.ok(
            guide.menuTable.bindings.some(
              (b) =>
                b.parentId === point.menu &&
                b.role === 'live-choice' &&
                b.choiceNodes.includes(arm.choice) &&
                b.choiceNodes.includes(alternative.choice),
            ),
            point.menu,
          )
        }
      }
  for (const step of plan.choices) delete step.fork
  assert.equal(render((id) => id).size, 0)
})
