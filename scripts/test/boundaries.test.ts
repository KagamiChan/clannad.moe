import assert from 'node:assert/strict'
import fs from 'node:fs'
import { posix } from 'node:path'
import { parseSync, Visitor, type Node } from 'oxc-parser'
import { test } from 'vitest'
import { guide, localeKey } from './guide-fixture.ts'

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
    if (node?.type === 'TemplateLiteral')
      paths.push({ path: node.quasis[0].value.cooked ?? node.quasis[0].value.raw, typeOnly })
  }
  const checkId = (id: string) => {
    if (file.startsWith('packages/') && !file.includes('/stories/'))
      assert.ok(!guide.nodeIndex.has(id), 'Hardcoded guide node in ' + file + ': ' + id)
  }
  new Visitor({
    ImportDeclaration: ({ source: spec, importKind, specifiers }) =>
      add(
        spec,
        importKind === 'type' ||
          (specifiers.length > 0 && specifiers.every((s) => s.type === 'ImportSpecifier' && s.importKind === 'type')),
      ),
    ExportNamedDeclaration: ({ source: spec, exportKind, specifiers }) =>
      add(spec, exportKind === 'type' || (specifiers.length > 0 && specifiers.every((s) => s.exportKind === 'type'))),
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
    Literal: (node) => void (typeof node.value === 'string' && checkId(node.value)),
    TemplateLiteral: (node) =>
      void (!node.expressions.length && checkId(node.quasis[0].value.cooked ?? node.quasis[0].value.raw)),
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

  for (const name of ['index', 'about', 'buy', 'staff', 'timeline'])
    checkRouteSplit(`packages/web/src/routes/$lang/_site/${name}.tsx`)
  assert.throws(
    () =>
      checkRouteSplit(
        'packages/web/src/routes/$lang/_site/about.tsx',
        "export const Route = createFileRoute('/$lang/_site/about')({ ...contentRoute('about') })",
      ),
    /defeats code-splitting/,
  )

  function staticImports(file: string) {
    const source = fs.readFileSync(file, 'utf8')
    const { program, errors } = parseSync(file, source)
    assert.equal(errors.length, 0, file + ': ' + errors[0]?.message)
    const specifiers: string[] = []
    new Visitor({
      ImportDeclaration({ source: spec, importKind, specifiers: list }) {
        const typeOnly =
          importKind === 'type' ||
          (list.length > 0 && list.every((s) => s.type === 'ImportSpecifier' && s.importKind === 'type'))
        if (!typeOnly) specifiers.push(spec.value)
      },
      CallExpression(node) {
        const callee = source.slice(node.callee.start, node.callee.end)
        if (
          callee === 'import.meta.glob' &&
          node.arguments[0]?.type === 'Literal' &&
          typeof node.arguments[0].value === 'string'
        )
          specifiers.push(node.arguments[0].value)
      },
    }).visit(program)
    return specifiers
  }

  for (const [file, match, message] of [
    [
      'packages/web/src/state.ts',
      (s: string) => s === '@clannad/core/save' || s.includes('steam-achievements'),
      'state.ts must not statically import @clannad/core/save or steam-achievements',
    ],
    [
      'packages/web/src/content/page.tsx',
      (s: string) => /^\.\/(components|home-hero|edition-card|timeline-list|about-image)$/.test(s),
      'content/page.tsx must stay decoupled from ContentProse and page-specific components',
    ],
    [
      'packages/web/src/content/components.tsx',
      (s: string) => /^\.\/(home-hero|edition-card|timeline-list|about-image)$/.test(s) || s.includes('Misc_Logo_'),
      'content/components.tsx must not statically import page-specific widgets or logo globs',
    ],
    [
      'packages/web/src/content/home-hero.tsx',
      (s: string) => s === '../data' || s === '../steam-achievements',
      'content/home-hero.tsx must dynamically import data and steam-achievements',
    ],
  ] as const)
    assert.ok(!staticImports(file).some(match), message)
})
