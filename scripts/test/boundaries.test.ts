import { parseSync, Visitor, type Node } from 'oxc-parser'
import { createRequire } from 'node:module'
import { matchesGlob, posix, resolve } from 'node:path'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { buildOptionAttribution } from '@clannad/core/option-events'
import { localizeSection } from '../../packages/web/src/localize-guide.ts'
import type { NeutralSection } from '@clannad/core/types'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { test } from 'vitest'
import { generateSearchIndexes } from '../web/generate-search.ts'
import { guide, guideInputs, localeKey, readLocale } from './guide-fixture.ts'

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
  const copyOnlyData = (file: string) =>
    file === 'data/manual.json' ||
    file === 'data/search-aliases.json' ||
    file === 'data/skip-causes.json' ||
    (file.startsWith('data/locales/') &&
      !matchesGlob(file, 'data/locales/*/menus.json') &&
      !matchesGlob(file, 'data/locales/*/sections/**/*.json'))
  const dataInputs = new Set([
    ...[...guideInputs].filter((file) => !copyOnlyData(file)),
    ...fs.globSync('data/steam/*/*.json').map(localeKey),
  ])
  for (const file of closure) {
    if (dataInputs.has(file)) continue
    assert.match(file, /^(scripts\/(planner|ci|verify)|packages\/core)\//, 'Unexpected Lean dependency: ' + file)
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
      if (path.startsWith('scripts/'))
        assert.ok(
          path === 'scripts/planner/**' ||
            path === 'scripts/verify/**' ||
            path === 'scripts/web/validate.ts' ||
            path === 'scripts/web/validate-*.ts' ||
            path === 'scripts/ci/classify-lean-scope.ts',
        )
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
    'scripts/test/boundaries.test.ts',
    'scripts/web/generate-guide.ts',
    'scripts/test/geometry.test.ts',
    '.oxlintrc.json',
    '.oxfmtrc.json',
    'package.json',
    'pnpm-lock.yaml',
    'pnpm-workspace.yaml',
    'data/manual.json',
    'data/search-aliases.json',
    'data/skip-causes.json',
    'data/locales/zh/catalog.json',
    'data/locales/en/core.json',
    'data/locales/ja/manual.json',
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
        comment.events?.reverse()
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

test('checked loader rejects redundant comment.eventNoteId or comment.events on optionGroups nodes', () => {
  for (const field of ['eventNoteId', 'events'] as const) {
    assert.throws(
      () =>
        loadGuide((file) => {
          const raw = readGuideJson(file)
          if (file === 'sections/public/apr-23.json') {
            const node = (raw as NeutralSection).nodes.find((n) => n.id === 'apr23_1100')!
            if (field === 'eventNoteId') node.comment!.eventNoteId = 'node.apr23_1100.comment.eventNote'
            else node.comment!.events = [false, false, false, false, false, false, true, false]
          }
          return raw
        }),
      /redundant comment event metadata/,
    )
  }
})

test('checked loader rejects eventNoteId on migrated optionGroups and missing graduationGuest', () => {
  assert.throws(
    () =>
      loadGuide((file) => {
        const raw = readGuideJson(file)
        if (file === 'sections/public/apr-15.json') {
          const node = (raw as NeutralSection).nodes.find((n) => n.id === 'apr15_0170')!
          node.comment!.optionGroups[0].eventNoteId = 'node.apr15_0170.comment.optionNote.0'
        }
        return raw
      }),
    /Migrated optionGroup with structured metadata must omit eventNoteId/,
  )
  assert.throws(
    () =>
      loadGuide((file) => {
        const raw = readGuideJson(file)
        if (file === 'sections/public/apr-15.json') {
          const node = (raw as NeutralSection).nodes.find((n) => n.id === 'apr15_0170')!
          delete node.comment!.optionGroups[0].graduationGuest
        }
        return raw
      }),
    /graduationGuest mismatch with Graduation event flag/,
  )
  assert.throws(
    () =>
      loadGuide((file) => {
        const raw = readGuideJson(file) as {
          legendComments?: { comment: { optionGroups: Record<string, unknown>[] } }[]
        }
        if (file === 'manual.json') delete raw.legendComments![0].comment.optionGroups[0].eventNoteId
        return raw
      }),
    /Unmigrated optionGroup must declare eventNoteId/,
  )
  assert.throws(
    () =>
      loadGuide((file) => {
        const raw = readGuideJson(file) as {
          legendComments?: { comment: { optionGroups: Record<string, unknown>[] } }[]
        }
        if (file === 'manual.json') raw.legendComments![0].comment.optionGroups[0].graduationGuest = 'tomoyo'
        return raw
      }),
    /Migrated optionGroup with structured metadata must omit eventNoteId/,
  )
})

test('Windows locale paths resolve nested section keys', () => {
  const file = localeKey('sections\\public\\apr-14.json')
  assert.equal(file, 'sections/public/apr-14.json')
  assert.equal(readLocale('en', file).values, guide.chunkValues('en', 'sections/public/apr-14'))
})

test('editorial routes split loader/component and keep guide and page-only modules decoupled', () => {
  function checkRouteSplit(file: string, source = fs.readFileSync(file, 'utf8')) {
    const { program, errors } = parseSync(file, source)
    assert.equal(errors.length, 0, file + ': ' + errors[0]?.message)
    let matched = false
    new Visitor({
      CallExpression(node) {
        if (
          node.callee.type !== 'CallExpression' ||
          node.callee.callee.type !== 'Identifier' ||
          node.callee.callee.name !== 'createFileRoute'
        )
          return
        const options = node.arguments[0]
        assert.equal(options?.type, 'ObjectExpression', file + ': createFileRoute must receive an object literal')
        const keys = new Set<string>()
        for (const prop of options.properties) {
          assert.notEqual(prop.type, 'SpreadElement', file + ': spread in createFileRoute defeats code-splitting')
          if (prop.type === 'Property' && prop.key.type === 'Identifier') keys.add(prop.key.name)
        }
        assert.ok(keys.has('loader'), file + ': missing explicit loader property')
        assert.ok(keys.has('component'), file + ': missing explicit component property')
        matched = true
      },
    }).visit(program)
    assert.ok(matched, file + ': missing createFileRoute(...)({...}) call')
  }

  for (const name of ['index', 'about', 'buy', 'staff', 'timeline']) {
    checkRouteSplit(`packages/web/src/routes/$lang/_site/${name}.tsx`)
  }
  assert.throws(
    () =>
      checkRouteSplit(
        'packages/web/src/routes/$lang/_site/about.tsx',
        "export const Route = createFileRoute('/$lang/_site/about')({ ...contentRoute('about') })",
      ),
    /defeats code-splitting/,
  )

  function staticImports(file: string) {
    const { program, errors } = parseSync(file, fs.readFileSync(file, 'utf8'))
    assert.equal(errors.length, 0, file + ': ' + errors[0]?.message)
    const specifiers: string[] = []
    new Visitor({
      ImportDeclaration({ source, importKind, specifiers: list }) {
        const typeOnly =
          importKind === 'type' ||
          (list.length > 0 && list.every((s) => s.type === 'ImportSpecifier' && s.importKind === 'type'))
        if (!typeOnly) specifiers.push(source.value)
      },
      CallExpression(node) {
        const callee = fs.readFileSync(file, 'utf8').slice(node.callee.start, node.callee.end)
        if (
          callee === 'import.meta.glob' &&
          node.arguments[0]?.type === 'Literal' &&
          typeof node.arguments[0].value === 'string'
        ) {
          specifiers.push(node.arguments[0].value)
        }
      },
    }).visit(program)
    return specifiers
  }

  assert.ok(
    !staticImports('packages/web/src/state.ts').some(
      (s) => s === '@clannad/core/save' || s.includes('steam-achievements'),
    ),
    'state.ts must not statically import @clannad/core/save or steam-achievements',
  )
  assert.ok(
    !staticImports('packages/web/src/content/page.tsx').some((s) =>
      /^\.\/(components|home-hero|edition-card|timeline-list|about-image)$/.test(s),
    ),
    'content/page.tsx must stay decoupled from ContentProse and page-specific components',
  )
  assert.ok(
    !staticImports('packages/web/src/content/components.tsx').some(
      (s) => /^\.\/(home-hero|edition-card|timeline-list|about-image)$/.test(s) || s.includes('Misc_Logo_'),
    ),
    'content/components.tsx must not statically import page-specific widgets or logo globs',
  )
  assert.ok(
    !staticImports('packages/web/src/content/home-hero.tsx').some(
      (s) => s === '../data' || s === '../steam-achievements',
    ),
    'content/home-hero.tsx must dynamically import data and steam-achievements',
  )
})
