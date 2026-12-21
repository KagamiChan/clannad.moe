import { DEFAULT_LANG, LANG_KEY, LANGS, type Lang } from '@clannad/core/language'
import { manifest } from '@clannad/core/manifest-data'

export const siteOrigin = 'https://clannad.moe'

export const llmsLink = { rel: 'describedby', type: 'text/plain', title: 'llms.txt', href: siteOrigin + '/llms.txt' }

export function chapterMarkdownLink(lang: Lang, sectionId: string) {
  return { rel: 'alternate', type: 'text/markdown', href: canonicalUrl(lang, markdownPath(sectionId)) }
}

export const editorialPages = {
  home: '/',
  timeline: '/timeline',
  staff: '/staff',
  buy: '/buy',
  about: '/about',
} as const
export type EditorialPage = keyof typeof editorialPages

export const chapterIds = manifest.routes.flatMap((route) => route.sections.map((section) => section.sectionId))

export function chapterPath(sectionId: string) {
  return '/guide/' + sectionId
}

export function markdownPath(sectionId: string) {
  return '/guide-markdown/' + sectionId
}

export function localizedPath(lang: Lang, path: string) {
  return '/' + LANG_KEY[lang] + path
}

export function canonicalUrl(lang: Lang, path: string) {
  return siteOrigin + localizedPath(lang, path)
}

export function languageAlternates(path: string) {
  return [
    ...LANGS.map((lang) => ({
      hreflang: lang === 'zh-CN' ? 'zh-Hans' : lang,
      href: canonicalUrl(lang, path),
    })),
    { hreflang: 'x-default', href: canonicalUrl(DEFAULT_LANG, path) },
  ]
}
