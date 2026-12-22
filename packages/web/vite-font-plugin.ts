import { readdirSync, readFileSync } from 'node:fs'
import path from 'node:path'
import type { Plugin } from 'vite'

export type CjkLocale = 'zh' | 'ja'

export interface IbmPlexFontPluginOptions {
  /**
   * When true, prunes `@font-face` blocks from emitted `plex-sc*.css` and
   * `plex-jp*.css` assets during `generateBundle` based on the locale text
   * corpus. Leave false for `vite dev` and Storybook builds.
   */
  pruneCjk?: boolean
  /** Repository root used to locate locale corpus files. Defaults to repo root. */
  repoRoot?: string
}

const DEFAULT_REPO_ROOT = path.resolve(import.meta.dirname, '../..')

/**
 * Injects `font-display: swap;` into self-hosted `@ibm/plex-sans*` `@font-face`
 * declarations, which omit `font-display` upstream. Runs in both Vite dev
 * middleware and production CSS asset emission.
 */
export function injectFontDisplaySwap(css: string): string {
  if (!css.includes('IBM Plex Sans')) return css
  return css.replace(/@font-face\s*\{[^}]*\}/g, (block) => {
    if (/font-display\s*:/.test(block)) return block
    return block.replace(/\{/, '{font-display:swap;')
  })
}

/**
 * Parses a CSS `unicode-range` descriptor value into inclusive `[start, end]`
 * codepoint intervals. Supports single codepoints (`U+4E00`), ranges
 * (`U+4E00-9FFF`), and wildcard ranges (`U+9FF?`).
 */
export function parseUnicodeRanges(rangeValue: string): [number, number][] {
  const ranges: [number, number][] = []
  for (const part of rangeValue.split(',')) {
    const match = part.trim().match(/^U\+([0-9A-Fa-f?]+)(?:-([0-9A-Fa-f]+))?$/i)
    if (!match) continue
    const [, startToken, endToken] = match
    if (startToken.includes('?')) {
      const start = Number.parseInt(startToken.replace(/\?/g, '0'), 16)
      const end = Number.parseInt(startToken.replace(/\?/g, 'F'), 16)
      if (!Number.isNaN(start) && !Number.isNaN(end) && start <= end) ranges.push([start, end])
    } else if (endToken) {
      const start = Number.parseInt(startToken, 16)
      const end = Number.parseInt(endToken, 16)
      if (!Number.isNaN(start) && !Number.isNaN(end) && start <= end) ranges.push([start, end])
    } else {
      const value = Number.parseInt(startToken, 16)
      if (!Number.isNaN(value)) ranges.push([value, value])
    }
  }
  return ranges
}

function hasCodepointInRange(sortedCodepoints: readonly number[], start: number, end: number): boolean {
  let lo = 0
  let hi = sortedCodepoints.length - 1
  while (lo <= hi) {
    const mid = (lo + hi) >>> 1
    const cp = sortedCodepoints[mid]
    if (cp < start) lo = mid + 1
    else if (cp > end) hi = mid - 1
    else return true
  }
  return false
}

/**
 * Removes `@font-face` blocks whose `unicode-range` has zero overlap with
 * `codepoints`. Blocks without a `unicode-range` descriptor are conservatively
 * preserved.
 */
export function pruneFontFaces(css: string, codepoints: ReadonlySet<number>): string {
  const sorted = [...codepoints].sort((a, b) => a - b)
  return css.replace(/@font-face\s*\{[^}]*\}/g, (block) => {
    const rangeMatch = block.match(/unicode-range\s*:\s*([^;}]+)/i)
    if (!rangeMatch) return block
    const ranges = parseUnicodeRanges(rangeMatch[1])
    if (ranges.length === 0) return block
    for (const [start, end] of ranges) {
      if (hasCodepointInRange(sorted, start, end)) return block
    }
    return ''
  })
}

function walkFiles(dir: string, out: string[] = []): string[] {
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const fullPath = path.join(dir, entry.name)
    if (entry.isDirectory()) walkFiles(fullPath, out)
    else out.push(fullPath)
  }
  return out
}

function addTextCodepoints(text: string, codepoints: Set<number>): void {
  for (const ch of text) {
    const cp = ch.codePointAt(0)
    if (cp !== undefined) codepoints.add(cp)
  }
}

function collectJsonStringCodepoints(value: unknown, codepoints: Set<number>): void {
  if (typeof value === 'string') {
    addTextCodepoints(value, codepoints)
  } else if (Array.isArray(value)) {
    for (const item of value) collectJsonStringCodepoints(item, codepoints)
  } else if (value && typeof value === 'object') {
    for (const item of Object.values(value)) collectJsonStringCodepoints(item, codepoints)
  }
}

/**
 * Collects all unique Unicode codepoints used across the site corpus for the
 * given CJK locale (`zh` or `ja`).
 */
export function collectLocaleCodepoints(locale: CjkLocale, repoRoot = DEFAULT_REPO_ROOT): Set<number> {
  const langTag = locale === 'zh' ? 'zh-CN' : 'ja'
  const messageFile = path.join(repoRoot, 'packages/web/messages', `${langTag}.json`)
  const contentDir = path.join(repoRoot, 'packages/web/src/content')
  const i18nFile = path.join(repoRoot, 'packages/web/src/i18n.ts')
  const localeDataDir = path.join(repoRoot, 'data/locales', locale)

  const mdxFiles = walkFiles(contentDir).filter((file) => file.endsWith(`.${langTag}.mdx`))
  const dataJsonFiles = walkFiles(localeDataDir).filter((file) => file.endsWith('.json'))

  const codepoints = new Set<number>()
  for (const file of [messageFile, ...dataJsonFiles]) {
    collectJsonStringCodepoints(JSON.parse(readFileSync(file, 'utf8')), codepoints)
  }
  for (const file of [...mdxFiles, i18nFile]) {
    addTextCodepoints(readFileSync(file, 'utf8'), codepoints)
  }
  return codepoints
}

function localeForFontCss(fileName: string): CjkLocale | null {
  if (/(?:^|\/)plex-sc(?:-[^/]+)?\.css$/.test(fileName)) return 'zh'
  if (/(?:^|\/)plex-jp(?:-[^/]+)?\.css$/.test(fileName)) return 'ja'
  return null
}

export function ibmPlexFontDisplaySwap(options: IbmPlexFontPluginOptions = {}): Plugin {
  const pruneCjk = options.pruneCjk ?? false
  const repoRoot = options.repoRoot ?? DEFAULT_REPO_ROOT
  const codepointsCache = new Map<CjkLocale, Set<number>>()

  const getCodepoints = (locale: CjkLocale): Set<number> => {
    let cached = codepointsCache.get(locale)
    if (!cached) {
      cached = collectLocaleCodepoints(locale, repoRoot)
      codepointsCache.set(locale, cached)
    }
    return cached
  }

  return {
    name: 'ibm-plex-font-display-swap',
    transform(code, id) {
      if (!/plex-(sans|sc|jp)\.css/.test(id) && !id.includes('@ibm/plex-sans')) return
      const next = injectFontDisplaySwap(code)
      return next === code ? undefined : { code: next, map: null }
    },
    generateBundle(_options, bundle) {
      for (const asset of Object.values(bundle)) {
        if (asset.type !== 'asset' || !asset.fileName.endsWith('.css')) continue
        if (typeof asset.source !== 'string') continue
        let next = injectFontDisplaySwap(asset.source)
        if (pruneCjk) {
          const locale = localeForFontCss(asset.fileName)
          if (locale) next = pruneFontFaces(next, getCodepoints(locale))
        }
        if (next !== asset.source) asset.source = next
      }
    },
  }
}
