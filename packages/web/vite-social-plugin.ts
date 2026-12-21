import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { LANGS, LANG_KEY } from '@clannad/core/language'
import subsetFont from 'subset-font'
import type { Plugin } from 'vite'
import { loadGuide } from '../../scripts/planner/guide-loader.ts'
import { site } from './src/editorial.ts'

const moduleId = 'virtual:social-cards'

function font(family: string, weight: string) {
  const suffix = family ? '-' + family.toLowerCase() : ''
  const path = 'node_modules/@ibm/plex-sans' + suffix + '/fonts/complete/woff/'
  return readFileSync(
    new URL(path + (family ? 'hinted/' : '') + 'IBMPlexSans' + family + '-' + weight + '.woff', import.meta.url),
  )
}

export function socialCards(): Plugin {
  const assets = new Map<string, Buffer>()
  const cards = new Map<string, object>()

  // Plex ships only WOFF2 in split form. Produce exact WOFF1 subsets for
  // the allowlisted copy, outside the Worker.
  async function slice(source: Buffer, text: string) {
    const bytes = await subsetFont(source, text, { targetFormat: 'woff' })
    const file = 'og-fonts/' + createHash('sha256').update(bytes).digest('hex').slice(0, 16) + '.woff'
    assets.set(file, bytes)
    return '/' + file
  }

  async function generate() {
    const { manifest, chunkValues, catalogs } = loadGuide()
    const brand = await slice(font('', 'Light'), site)
    for (const locale of LANGS) {
      const prefix = LANG_KEY[locale]
      const ui = JSON.parse(readFileSync(new URL('./messages/' + locale + '.json', import.meta.url), 'utf8'))
      const values = chunkValues(prefix, 'core')
      const family = prefix === 'zh' ? 'SC' : prefix === 'ja' ? 'JP' : ''
      const source = font(family, 'SemiBold')
      const regular = font(family, 'Regular')
      async function add(path: string, category: string, title: string, subtitle = '', route?: string) {
        const body = await slice(source, category + title)
        const caption = subtitle ? await slice(regular, subtitle) : undefined
        cards.set('/' + prefix + '/og/' + path + '.png', { category, title, subtitle, route, body, caption })
      }
      for (const [page, entry] of Object.entries(catalogs[prefix].editorial)) {
        await add(page, '', entry.cardTitle ?? entry.title, entry.cardSubtitle)
      }
      const { title: introTitle, subtitle: introSubtitle } = catalogs[prefix].introCard
      await add('guide/intro', '', introTitle, introSubtitle)
      for (const route of manifest.routes) {
        const title = values['route.' + route.id + '.label']
        for (const { sectionId } of route.sections) {
          const chapter = values['section.' + sectionId + '.title']
          const category = ui.ui_site_guide + (chapter === title ? '' : '  /  ' + chapter)
          await add('guide/' + sectionId, category, title, '', route.id)
        }
      }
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
