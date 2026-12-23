import assert from 'node:assert/strict'
import fs from 'node:fs'
import { test } from 'vitest'
import {
  buildResumeIndex,
  compactNodeIndex,
  hydrateNodeIndex,
  resolveResumeSection,
} from '../../packages/web/src/data-codec.ts'
import {
  compactSearchIndex,
  hydrateSearchIndex,
  searchLocales,
  type CompactSearchIndex,
} from '../../packages/web/src/search-types.ts'
import { generateSearchIndexes } from '../web/generate-search.ts'
import { guide } from './guide-fixture.ts'
import { data as plannerData } from './planner-snapshot.ts'

test('compactNodeIndex round-trips to the exact NodeIndexEntry map for zh, en, and ja', () => {
  for (const lang of searchLocales) {
    const raw = guide.buildNodeIndex(lang)
    const compact = compactNodeIndex(raw)
    const hydrated = hydrateNodeIndex(JSON.parse(JSON.stringify(compact)))
    assert.deepEqual(hydrated, new Map(Object.entries(raw)), lang)
    const rawBytes = Buffer.byteLength(JSON.stringify(raw))
    const compactBytes = Buffer.byteLength(JSON.stringify(compact))
    assert.ok(compactBytes <= rawBytes * 0.65, `${lang} node-index reduction < 35%: ${compactBytes} vs ${rawBytes}`)
  }
})

test('compactSearchIndex round-trips to the exact SearchIndex with schemaVersion 8 for zh, en, and ja', () => {
  const indexes = generateSearchIndexes(guide)
  for (const lang of searchLocales) {
    const raw = indexes[lang]
    assert.equal(raw.schemaVersion, 8, lang)
    const compact: CompactSearchIndex = JSON.parse(JSON.stringify(compactSearchIndex(raw)))
    assert.equal(compact.schemaVersion, 8, lang)
    const hydrated = hydrateSearchIndex(compact)
    assert.deepEqual(hydrated, JSON.parse(JSON.stringify(raw)), lang)
    const rawBytes = Buffer.byteLength(JSON.stringify(raw))
    const compactBytes = Buffer.byteLength(JSON.stringify(compact))
    assert.ok(compactBytes <= rawBytes * 0.65, `${lang} guide-search reduction < 35%: ${compactBytes} vs ${rawBytes}`)
  }
})

test('resume-index resolves all planner targets, node sections, and section titles under 5 KiB for zh, en, and ja', () => {
  for (const lang of searchLocales) {
    const raw = guide.buildNodeIndex(lang)
    const core = guide.chunkValues(lang, 'core')
    const resume = buildResumeIndex(raw, plannerData.targets, core)
    const bytes = Buffer.byteLength(JSON.stringify(resume))
    assert.ok(bytes < 5 * 1024, `${lang} resume-index exceeds 5 KiB: ${bytes} bytes`)

    assert.equal(Object.keys(resume.targets).length, plannerData.targets.length, lang)
    for (const target of plannerData.targets) {
      assert.equal(resume.targets[target.id], raw[target.id].text, `${lang} target ${target.id}`)
    }
    for (const [id, entry] of Object.entries(raw)) {
      assert.equal(resolveResumeSection(resume, id), entry.sectionId, `${lang} node ${id}`)
      assert.equal(
        resume.sections[entry.sectionId],
        core['section.' + entry.sectionId + '.title'],
        `${lang} section ${entry.sectionId}`,
      )
    }
    assert.equal(resolveResumeSection(resume, 'clear:2'), undefined)
    assert.equal(resolveResumeSection(resume, 'Master'), undefined)
  }
})

test('planner-domain does not eagerly inline planner-data and HomeHero does not import loadNodeIndex', () => {
  const plannerDomain = fs.readFileSync('packages/web/src/planner-domain.ts', 'utf8')
  assert.doesNotMatch(plannerDomain, /eager\s*:\s*true/, 'planner-domain.ts must not eagerly glob planner-data.json')
  assert.doesNotMatch(plannerDomain, /planner-data\.json/, 'planner-domain.ts must load planner data via data.ts')

  const companionPanel = fs.readFileSync('packages/web/src/companion-panel.tsx', 'utf8')
  assert.doesNotMatch(companionPanel, /planner-data\.json/, 'companion-panel.tsx must not import planner-data.json')

  const homeHero = fs.readFileSync('packages/web/src/content/home-hero.tsx', 'utf8')
  assert.doesNotMatch(homeHero, /\bloadNodeIndex\b/, 'home-hero.tsx must not import or call loadNodeIndex')
})
