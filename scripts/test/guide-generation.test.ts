import { pathToFileURL } from 'node:url'
import { createPlannerCache, generateGuide, watchGuide } from '../web/generate-guide.ts'
import { hydrateNodeIndex } from '../../packages/web/src/data-codec.ts'
import { join } from 'node:path'
import { tmpdir } from 'node:os'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { test, onTestFinished, vi } from 'vitest'
import { guide } from './guide-fixture.ts'
import { data as plannerData } from './planner-snapshot.ts'

const snapshot = {
  planner: plannerData,
  paths: JSON.parse(fs.readFileSync('packages/web/src/generated/skip-paths.json', 'utf8')),
}

test('watchers replay startup edits and track later UI message changes', async () => {
  const root = fs.mkdtempSync(join(tmpdir(), 'guide-watch-'))
  onTestFinished(() => fs.rmSync(root, { recursive: true }))
  for (const dir of ['data', 'packages/web/messages']) fs.cpSync(dir, join(root, dir), { recursive: true })
  const output = join(root, 'packages/web/src/generated')
  const extra = join(root, 'data/sections/extra.json')
  fs.writeFileSync(extra, '{}')
  assert.throws(() => loadGuide(pathToFileURL(join(root, 'data') + '/')), /unexpected section extra.json/)
  fs.unlinkSync(extra)
  const title = join(root, 'data/locales/en/sections/public/apr-23.json')
  const messages = join(root, 'packages/web/messages/en.json')
  const read = (file: string) => JSON.parse(fs.readFileSync(file, 'utf8'))
  const compile = createPlannerCache(() => snapshot)
  let initial = true
  const close = watchGuide(pathToFileURL(root + '/'), (input, directory, _compile, messageRoot) => {
    assert.equal(directory, output)
    if (initial) {
      initial = false
      const chunk = read(title)
      chunk.values['node.apr23_1100.text'] = 'Startup edit'
      fs.writeFileSync(title, JSON.stringify(chunk))
    }
    generateGuide(input, directory, compile, messageRoot)
  })
  onTestFinished(close)
  const label = () => hydrateNodeIndex(read(join(output, 'node-index-en.json'))).get('apr23_1100')?.text
  assert.notEqual(label(), 'Startup edit')
  await vi.waitFor(() => assert.equal(label(), 'Startup edit'), { timeout: 30000 })
  fs.writeFileSync(messages, JSON.stringify({ ...read(messages), ui_steam: 'Later edit' }))
  await vi.waitFor(() => assert.equal(read(join(output, 'guide-search-en.json')).achievementLabel, 'Later edit'), {
    timeout: 30000,
  })
})

test('guide generation updates cross-section labels, preserves unchanged files and prunes stale files', () => {
  const root = fs.mkdtempSync(join(tmpdir(), 'guide-generated-'))
  onTestFinished(() => fs.rmSync(root, { recursive: true }))
  const compile = createPlannerCache(() => snapshot)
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
  onTestFinished(() => fs.rmSync(clean, { recursive: true }))
  generateGuide(
    edited,
    clean,
    createPlannerCache(() => snapshot),
  )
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
  assert.equal(JSON.parse(fs.readFileSync(join(root, 'save-index.json'), 'utf8')).labels.en.apr23_1100, 'Edited label')
  assert.equal(fs.existsSync(stale), false)
})

test('every structural planner input invalidates the cached planner and skip paths', () => {
  const build = vi.fn(() => ({ planner: { ...plannerData }, paths: {} }))
  const compile = createPlannerCache(build)
  const source = {
    ...guide,
    sections: new Map(guide.sections),
    menuTable: { ...guide.menuTable, bindings: [...guide.menuTable.bindings] },
    saves: { ...guide.saves, targets: [...guide.saves.targets] },
    achievements: [...guide.achievements],
    preferences: { ...guide.preferences, explore: [...guide.preferences.explore] },
    skipCauses: { ...guide.skipCauses },
    manifest: structuredClone(guide.manifest),
  }
  let previous = compile(source)
  const catalogs = structuredClone(source.catalogs)
  catalogs.en.introCard.title += '!'
  const localized = { ...source, catalogs }
  assert.equal(compile(localized), previous)
  for (const [name, change] of [
    [
      'sections',
      () => {
        source.sections.set('public/apr-15', { ...source.sections.get('public/apr-15')!, subtitle: 'Edited' })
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
  assert.equal(build.mock.calls.length, 8)
})
