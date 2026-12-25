import assert from 'node:assert/strict'
import fs from 'node:fs'
import { basename, join, resolve } from 'node:path'
import { pathToFileURL } from 'node:url'

const serverAssets = 'packages/web/dist/server/assets'
const clientAssets = 'packages/web/dist/client/assets'
const manifestFile = fs
  .readdirSync(serverAssets)
  .find((f) => f.startsWith('_tanstack-start-manifest_v-') && f.endsWith('.js'))
assert.ok(manifestFile, 'Missing TanStack Start manifest in built server assets')
const { tsrStartManifest } = (await import(pathToFileURL(resolve(serverAssets, manifestFile)).href)) as {
  tsrStartManifest: () => { routes: Record<string, { preloads?: string[] }> }
}
const { routes } = tsrStartManifest()
for (const id of [
  '/$lang/_site/',
  '/$lang/_site/about',
  '/$lang/_site/buy',
  '/$lang/_site/staff',
  '/$lang/_site/timeline',
]) {
  assert.ok(routes[id]?.preloads?.length, `Expected split route chunks in manifest for ${id}`)
}
const rootPreloads = routes.__root__?.preloads ?? []
const entryAsset = rootPreloads.find((p) => /^\/assets\/index-[^.]+\.js$/.test(p))
assert.ok(entryAsset, 'Missing root index-*.js entry in manifest')
const entryCode = fs.readFileSync(join(clientAssets, basename(entryAsset)), 'utf8')
for (const leaked of [
  'home-hero-backdrop',
  'EditionCard',
  'TimelineList',
  'Misc_Logo_',
  'node-index-',
  'clannad:progress',
  'SaveFormatError',
]) {
  assert.ok(!entryCode.includes(leaked), `Root entry chunk ${entryAsset} must not contain ${leaked}`)
}
