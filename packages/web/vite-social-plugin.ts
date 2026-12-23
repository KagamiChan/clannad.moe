import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { LANGS, LANG_KEY } from '@clannad/core/language'
// @ts-expect-error subset-font ships no TypeScript declarations
import subsetFont from 'subset-font'
import type { Plugin } from 'vite'
import { loadGuide } from '../../scripts/planner/guide-loader.ts'
import { site } from './src/editorial.ts'

const moduleId = 'virtual:social-cards'

export type SubsetFont = (
  buffer: Buffer,
  text: string,
  options?: { targetFormat?: 'sfnt' | 'woff' | 'woff2' | 'truetype' },
) => Promise<Buffer>

export interface SocialCardsOptions {
  subset?: SubsetFont
}

interface PendingCard {
  key: string
  category: string
  title: string
  subtitle: string
  route?: string
  bodyFontKey: string
  bodyChars: string
  captionFontKey?: string
  captionChars?: string
}

function uniqueSortedChars(text: string) {
  return Array.from(new Set(text)).sort().join('')
}

function font(family: string, weight: string) {
  const suffix = family ? '-' + family.toLowerCase() : ''
  const path = 'node_modules/@ibm/plex-sans' + suffix + '/fonts/complete/woff/'
  return readFileSync(
    new URL(path + (family ? 'hinted/' : '') + 'IBMPlexSans' + family + '-' + weight + '.woff', import.meta.url),
  )
}

export function socialCards(options?: SocialCardsOptions): Plugin {
  const subset: SubsetFont = options?.subset ?? (subsetFont as SubsetFont)
  const assets = new Map<string, Buffer>()
  const cards = new Map<string, object>()

  // Plex ships only WOFF2 in split form. Produce exact WOFF1 subsets for
  // the allowlisted copy, outside the Worker.
  async function emitSubset(source: Buffer, text: string) {
    const bytes = await subset(source, text, { targetFormat: 'woff' })
    const file = 'og-fonts/' + createHash('sha256').update(bytes).digest('hex').slice(0, 16) + '.woff'
    assets.set(file, bytes)
    return '/' + file
  }

  async function generate() {
    const { manifest, chunkValues, catalogs } = loadGuide()
    const pending: PendingCard[] = []
    const fontSpecs = new Map<string, { family: string; weight: string }>()
    const unions = new Map<string, Set<string>>()

    function record(family: string, weight: string, text: string) {
      const fontKey = family + ':' + weight
      if (!fontSpecs.has(fontKey)) fontSpecs.set(fontKey, { family, weight })
      let chars = unions.get(fontKey)
      if (!chars) {
        chars = new Set<string>()
        unions.set(fontKey, chars)
      }
      for (const ch of text) chars.add(ch)
      return { fontKey, chars: uniqueSortedChars(text) }
    }

    for (const locale of LANGS) {
      const prefix = LANG_KEY[locale]
      const ui = JSON.parse(readFileSync(new URL('./messages/' + locale + '.json', import.meta.url), 'utf8'))
      const values = chunkValues(prefix, 'core')
      const family = prefix === 'zh' ? 'SC' : prefix === 'ja' ? 'JP' : ''
      function collect(path: string, category: string, title: string, subtitle = '', route?: string) {
        const body = record(family, 'SemiBold', category + title)
        const caption = subtitle ? record(family, 'Regular', subtitle) : undefined
        pending.push({
          key: '/' + prefix + '/og/' + path + '.png',
          category,
          title,
          subtitle,
          route,
          bodyFontKey: body.fontKey,
          bodyChars: body.chars,
          captionFontKey: caption?.fontKey,
          captionChars: caption?.chars,
        })
      }
      for (const [page, entry] of Object.entries(catalogs[prefix].editorial)) {
        collect(page, '', page === 'home' ? 'CLANNAD' : entry.title, entry.cardSubtitle)
      }
      const { title: introTitle, subtitle: introSubtitle } = catalogs[prefix].introCard
      collect('guide/intro', '', introTitle, introSubtitle)
      for (const route of manifest.routes) {
        const title = values['route.' + route.id + '.label']
        for (const { sectionId } of route.sections) {
          const chapter = values['section.' + sectionId + '.title']
          const category = ui.ui_site_guide + (chapter === title ? '' : '  /  ' + chapter)
          collect('guide/' + sectionId, category, title, '', route.id)
        }
      }
    }

    const brand = await emitSubset(font('', 'Light'), site)

    // Stage 1: pre-subset each full WOFF1 font once into a compact SFNT union buffer.
    const unionBuffers = new Map<string, Buffer>()
    for (const [fontKey, { family, weight }] of fontSpecs) {
      const unionText = Array.from(unions.get(fontKey)!).sort().join('')
      unionBuffers.set(fontKey, await subset(font(family, weight), unionText, { targetFormat: 'sfnt' }))
    }

    // Stage 2: subset each unique (fontKey, uniqueSortedChars) once from its SFNT union.
    const subsetPaths = new Map<string, string>()
    async function sliceFromUnion(fontKey: string, chars: string) {
      const cacheKey = fontKey + '\0' + chars
      const cached = subsetPaths.get(cacheKey)
      if (cached) return cached
      const path = await emitSubset(unionBuffers.get(fontKey)!, chars)
      subsetPaths.set(cacheKey, path)
      return path
    }

    for (const card of pending) {
      const body = await sliceFromUnion(card.bodyFontKey, card.bodyChars)
      const caption =
        card.captionFontKey && card.captionChars
          ? await sliceFromUnion(card.captionFontKey, card.captionChars)
          : undefined
      cards.set(card.key, {
        category: card.category,
        title: card.title,
        subtitle: card.subtitle,
        route: card.route,
        body,
        caption,
      })
    }

    return (
      'export const brand = ' + JSON.stringify(brand) + '; export default new Map(' + JSON.stringify([...cards]) + ')'
    )
  }

  let generated: Promise<string> | undefined
  return {
    name: 'social-cards',
    resolveId(id) {
      if (id === moduleId) return '\0' + id
    },
    load(id) {
      if (id === '\0' + moduleId) return (generated ??= generate())
    },
    async generateBundle() {
      if (this.environment.name !== 'client') return
      await (generated ??= generate())
      for (const [fileName, source] of assets) this.emitFile({ type: 'asset', fileName, source })
    },
    configureServer(server) {
      server.middlewares.use('/og-fonts', (req, res, next) => {
        const bytes = assets.get('og-fonts/' + (req.url ?? '').replace(/^\//, ''))
        if (!bytes) return next()
        res.setHeader('Content-Type', 'font/woff')
        res.end(bytes)
      })
    },
  }
}
