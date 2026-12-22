import { readFileSync } from 'node:fs'
import path from 'node:path'
import { describe, expect, it } from 'vitest'
import {
  collectLocaleCodepoints,
  ibmPlexFontDisplaySwap,
  injectFontDisplaySwap,
  parseUnicodeRanges,
  pruneFontFaces,
} from '../../packages/web/vite-font-plugin.ts'

const REPO_ROOT = path.resolve(import.meta.dirname, '../..')

function loadUnprunedFontCss(pkg: string, prefix: string): string {
  const weights = ['Regular', 'Medium', 'SemiBold', 'Bold']
  return weights
    .map((weight) =>
      readFileSync(
        path.join(REPO_ROOT, 'packages/web/node_modules', pkg, 'fonts/split/woff2/hinted', `${prefix}-${weight}.css`),
        'utf8',
      ),
    )
    .join('\n')
}

function extractFontFaceBlocks(css: string): string[] {
  return css.match(/@font-face\s*\{[^}]*\}/g) ?? []
}

function extractBlockRanges(blocks: string[]): [number, number][][] {
  return blocks.map((block) => {
    const rangeMatch = block.match(/unicode-range\s*:\s*([^;}]+)/i)
    return rangeMatch ? parseUnicodeRanges(rangeMatch[1]) : [[0, 0x10ffff]]
  })
}

function rangesCoverCodepoint(blockRanges: [number, number][][], codepoint: number): boolean {
  return blockRanges.some((ranges) => ranges.some(([start, end]) => codepoint >= start && codepoint <= end))
}

describe('vite-font-plugin', () => {
  it('parses single, range, and wildcard unicode-range descriptors', () => {
    expect(parseUnicodeRanges('U+4E00, U+3041-3096, U+9FF?')).toEqual([
      [0x4e00, 0x4e00],
      [0x3041, 0x3096],
      [0x9ff0, 0x9fff],
    ])
  })

  it('prunes unmatched @font-face blocks while keeping matched blocks and blocks without unicode-range', () => {
    const css = [
      `@font-face{font-display:swap;font-family:"IBM Plex Sans SC";font-weight:400;unicode-range:U+4E00-4E05}`,
      `@font-face{font-display:swap;font-family:"IBM Plex Sans SC";font-weight:700;unicode-range:U+4E00-4E05}`,
      `@font-face{font-display:swap;font-family:"IBM Plex Sans SC";font-weight:400;unicode-range:U+9FF?}`,
      `@font-face{font-display:swap;font-family:"IBM Plex Sans SC";font-weight:400;src:url(/fallback.woff2)}`,
    ].join('')

    const pruned = pruneFontFaces(css, new Set([0x4e02]))
    const blocks = extractFontFaceBlocks(pruned)
    expect(blocks).toHaveLength(3)
    expect(pruned).toContain('font-weight:400;unicode-range:U+4E00-4E05')
    expect(pruned).toContain('font-weight:700;unicode-range:U+4E00-4E05')
    expect(pruned).toContain('src:url(/fallback.woff2)')
    expect(pruned).not.toContain('U+9FF?')
  })

  it('prunes CJK CSS only when pruneCjk is enabled and never prunes Latin plex-sans', () => {
    const sample =
      `@font-face{font-family:"IBM Plex Sans SC";font-weight:400;unicode-range:U+9FF?}` +
      `@font-face{font-family:"IBM Plex Sans SC";font-weight:400;unicode-range:U+4E2D}`

    const makeBundle = () => ({
      sc: { type: 'asset' as const, fileName: 'assets/plex-sc-test.css', source: sample },
      sans: { type: 'asset' as const, fileName: 'assets/plex-sans-test.css', source: sample },
    })

    const unprunedPlugin = ibmPlexFontDisplaySwap({ repoRoot: REPO_ROOT })
    const unprunedBundle = makeBundle()
    const runGenerateBundle = (
      plugin: ReturnType<typeof ibmPlexFontDisplaySwap>,
      bundle: ReturnType<typeof makeBundle>,
    ) => {
      const hook = plugin.generateBundle
      const fn = typeof hook === 'function' ? hook : hook?.handler
      fn?.call({} as never, {} as never, bundle as never, false)
    }

    runGenerateBundle(unprunedPlugin, unprunedBundle)
    expect(extractFontFaceBlocks(unprunedBundle.sc.source)).toHaveLength(2)
    expect(unprunedBundle.sc.source).toContain('font-display:swap;')

    const prunedPlugin = ibmPlexFontDisplaySwap({ pruneCjk: true, repoRoot: REPO_ROOT })
    const prunedBundle = makeBundle()
    runGenerateBundle(prunedPlugin, prunedBundle)
    expect(extractFontFaceBlocks(prunedBundle.sc.source)).toHaveLength(1)
    expect(prunedBundle.sc.source).toContain('U+4E2D')
    expect(prunedBundle.sc.source).not.toContain('U+9FF?')
    expect(prunedBundle.sc.source).toContain('font-display:swap;')
    expect(extractFontFaceBlocks(prunedBundle.sans.source)).toHaveLength(2)
  })

  it.each([
    {
      locale: 'zh' as const,
      pkg: '@ibm/plex-sans-sc',
      prefix: 'IBMPlexSansSC',
      unprunedCount: 864,
      maxPrunedCount: 244,
    },
    {
      locale: 'ja' as const,
      pkg: '@ibm/plex-sans-jp',
      prefix: 'IBMPlexSansJP',
      unprunedCount: 496,
      maxPrunedCount: 408,
    },
  ])(
    'prunes $pkg below target while preserving all four weights for every corpus CJK character',
    ({ locale, pkg, prefix, unprunedCount, maxPrunedCount }) => {
      const rawCss = injectFontDisplaySwap(loadUnprunedFontCss(pkg, prefix))
      const rawBlocks = extractFontFaceBlocks(rawCss)
      expect(rawBlocks).toHaveLength(unprunedCount)

      const codepoints = collectLocaleCodepoints(locale, REPO_ROOT)
      const prunedCss = pruneFontFaces(rawCss, codepoints)
      const prunedBlocks = extractFontFaceBlocks(prunedCss)

      expect(prunedBlocks.length).toBeLessThanOrEqual(maxPrunedCount)
      expect(prunedBlocks.every((block) => /font-display\s*:\s*swap/i.test(block))).toBe(true)

      // Every weight (400, 500, 600, 700) must remain represented.
      for (const weight of ['400', '500', '600', '700']) {
        expect(prunedBlocks.some((block) => new RegExp(`font-weight\\s*:\\s*${weight}\\b`).test(block))).toBe(true)
      }

      // Every CJK character in the locale corpus that matched the unpruned stylesheet must still match.
      const rawRanges = extractBlockRanges(rawBlocks)
      const prunedRanges = extractBlockRanges(prunedBlocks)
      for (const cp of codepoints) {
        const isCjk = (cp >= 0x3000 && cp <= 0x9fff) || (cp >= 0xf900 && cp <= 0xfaff) || (cp >= 0xff00 && cp <= 0xffef)
        if (!isCjk) continue
        if (!rangesCoverCodepoint(rawRanges, cp)) continue
        expect(
          rangesCoverCodepoint(prunedRanges, cp),
          `Missing ${locale} glyph coverage for U+${cp.toString(16).toUpperCase()} (${String.fromCodePoint(cp)})`,
        ).toBe(true)
      }
    },
  )
})
