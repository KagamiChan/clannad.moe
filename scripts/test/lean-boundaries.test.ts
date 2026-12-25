import assert from 'node:assert/strict'
import fs from 'node:fs'
import { createRequire } from 'node:module'
import { matchesGlob, posix, resolve } from 'node:path'
import { parseSync, Visitor, type Node } from 'oxc-parser'
import { test } from 'vitest'
import { guideInputs, localeKey } from './guide-fixture.ts'

function sourceFiles(root: string) {
  return fs
    .readdirSync(root, { recursive: true, encoding: 'utf8' })
    .filter((file) => /\.tsx?$/.test(file))
    .map((file) => root + '/' + localeKey(file))
}

function importPaths(file: string) {
  const source = fs.readFileSync(file, 'utf8')
  const { program, errors } = parseSync(file, source)
  assert.equal(errors.length, 0, file + ': ' + errors[0]?.message)
  const paths: string[] = []
  const add = (node: Node | null | undefined) => {
    if (node?.type === 'Literal' && typeof node.value === 'string') paths.push(node.value)
    if (node?.type === 'TemplateLiteral') paths.push(node.quasis[0].value.cooked ?? node.quasis[0].value.raw)
  }
  const addSource = ({ source: spec }: { source?: Node | null }) => add(spec)
  new Visitor({
    ImportDeclaration: addSource,
    ExportNamedDeclaration: addSource,
    ExportAllDeclaration: addSource,
    TSImportType: addSource,
    ImportExpression: addSource,
    TSImportEqualsDeclaration: ({ moduleReference }) =>
      void (moduleReference.type === 'TSExternalModuleReference' && add(moduleReference.expression)),
    CallExpression(node) {
      const callee = source.slice(node.callee.start, node.callee.end)
      const arg = node.arguments[0]
      if (callee === 'import.meta.glob' && arg?.type === 'ArrayExpression') arg.elements.forEach(add)
      else if (callee === 'require' || callee === 'import.meta.glob') add(arg)
    },
  }).visit(program)
  return paths
}

test('Lean scripts and core stay independent of web and covered by Lean verification', () => {
  function dependencies(file: string) {
    const local: string[] = []
    for (const path of importPaths(file)) {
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
  const workflowBody = workflow.replace(block[0], '')
  const closure = new Set(workflowBody.match(scripts) ?? [])
  for (const config of workflowBody.match(/\bvitest\.[A-Za-z0-9._-]+\.ts\b/g) ?? []) {
    for (const script of fs.readFileSync(config, 'utf8').match(scripts) ?? []) closure.add(script)
  }
  for (const file of fs.globSync('formal/**/*.lean')) {
    for (const script of fs.readFileSync(file, 'utf8').match(scripts) ?? []) closure.add(script)
  }
  assert.ok(closure.has('scripts/planner/export-planner-graph.ts'))
  assert.ok(closure.has('scripts/planner/planner-negative.ts'))
  assert.ok(closure.has('scripts/verify/guide-mutations.spec.ts'))
  const copyOnly = new Set(['data/manual.json', 'data/search-aliases.json', 'data/skip-causes.json'])
  const copyOnlyData = (file: string) =>
    copyOnly.has(file) ||
    (file.startsWith('data/locales/') &&
      !matchesGlob(file, 'data/locales/*/menus.json') &&
      !matchesGlob(file, 'data/locales/*/sections/**/*.json'))
  const dataInputs = new Set([
    ...[...guideInputs].filter((file) => !copyOnlyData(file)),
    ...fs.globSync('data/steam/*/*.json').map(localeKey),
  ])
  for (const file of closure) {
    if (dataInputs.has(file)) continue
    assert.match(
      file,
      /^(scripts\/(planner|ci|verify)\/|scripts\/web\/validate(-[^/]+)?\.ts$|packages\/core\/)/,
      'Unexpected Lean dependency: ' + file,
    )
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
  const allowedScripts = new Set([
    'scripts/planner/**',
    'scripts/verify/**',
    'scripts/web/validate.ts',
    'scripts/web/validate-*.ts',
    'scripts/ci/classify-lean-scope.ts',
  ])
  const checkCoverage = (patterns: string[]) => {
    for (const file of [...closure, ...dataInputs]) assert.ok(covered(file, patterns), 'Missing Lean input: ' + file)
    for (const path of patterns) {
      if (path.startsWith('scripts/')) assert.ok(allowedScripts.has(path))
      assert.doesNotMatch(path, /^(packages\/)?web\//)
    }
  }
  checkCoverage(paths)
  assert.throws(
    () => checkCoverage(paths.filter((p) => p !== 'scripts/planner/**')),
    /Missing Lean input: scripts\/planner\//,
  )
  const unrelated = [
    'packages/web/src/layout.ts',
    'packages/web/src/SiteShell.tsx',
    'packages/web/src/worker.ts',
    'packages/web/src/agent-http.ts',
    'packages/web/vite.config.ts',
    'scripts/test/boundaries.test.ts',
    'scripts/test/lean-boundaries.test.ts',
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
  ]
  for (const file of unrelated) assert.ok(!covered(file, paths), 'Unrelated Lean input: ' + file)
})
