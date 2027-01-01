import { deriveSkillAsideKeys, formulaParents } from '@clannad/core/condition-formula'
import { registerCatalog } from '../../packages/web/src/catalog.ts'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import { routeTextResolver } from '../../packages/web/src/localize-guide.ts'
import { boundMenus } from '@clannad/core/menu-table'
import assert from 'node:assert/strict'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import type { Check } from '../planner/validate-fields.ts'

export function collect(run: (check: Check) => void): string[] {
  const failures: string[] = []
  run((condition, message) => {
    if (!condition) failures.push(message)
  })
  return failures
}

const rawGuideJson = new Map<string, unknown>()
export const guideInputs = new Set<string>()
export const guide = loadGuide((file) => {
  guideInputs.add('data/' + file)
  const raw = readGuideJson(file)
  rawGuideJson.set(file, raw)
  return structuredClone(raw)
})
export const eventMarks = guide.manifest.assets!.eventMarks!
for (const key of ['zh', 'en', 'ja'] as const) registerCatalog(key === 'zh' ? 'zh-CN' : key, guide.catalogs[key])
export const { menuTable, buildNodeIndex } = guide

export const numberedEndingPattern = /(?:bad ending|game over|バッドエンド)\s+\d+$/i

export function localeKey(file: string) {
  return file.replaceAll('\\', '/')
}

export function readLocale(lang: string, file: string) {
  return { values: guide.chunkValues(lang, file.slice(0, -5)) }
}

export const liveChoices = new Set(
  boundMenus(menuTable)
    .filter((menu) => menu.role === 'live-choice')
    .map((menu) => menu.parentId),
)

export const sections = [...guide.sections.values()]
export const derivedAsides = deriveSkillAsideKeys(sections, menuTable)
export function rejectGuide(file: string, replacement: unknown, reason: RegExp) {
  assert.throws(
    () =>
      loadGuide((path) => {
        if (path === file) return replacement
        if (rawGuideJson.has(path)) return rawGuideJson.get(path)
        return readGuideJson(path)
      }),
    reason,
  )
}

export function commentContext(lang: (typeof searchLocales)[number]) {
  const parents = formulaParents(sections, menuTable)
  const index = buildNodeIndex(lang)
  const nodeIndex = new Map(Object.entries(index).map(([id, entry]) => [id, { ...entry, parentId: parents.get(id) }]))
  const core = readLocale(lang, 'core.json').values
  return {
    lang,
    nodeIndex,
    core,
    routeText: routeTextResolver(core),
    derivedAsides,
    routeRules: guide.routeRules.get(lang),
  }
}
