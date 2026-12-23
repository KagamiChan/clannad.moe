import { catalogFor } from './catalog.ts'
import { LANGS, LANGUAGE_LABELS, loadCore, loadUi, localeSeparator, m } from './i18n'
import { manifest } from './manifest'
import { canonicalUrl, chapterIds, chapterPath, editorialPages, languageAlternates, markdownPath } from './public-pages'
import { llmPolicyNotice, markdownLink } from './chapter-markdown'

export function renderSitemap() {
  const escapeXml = (text: string) =>
    text
      .replaceAll('&', '&amp;')
      .replaceAll('<', '&lt;')
      .replaceAll('>', '&gt;')
      .replaceAll('"', '&quot;')
      .replaceAll("'", '&apos;')
  const paths = [...Object.values(editorialPages), '/guide/intro', ...chapterIds.map(chapterPath)]
  const entries = LANGS.flatMap((lang) =>
    paths.map((path) => {
      const alternates = languageAlternates(path).map(
        ({ hreflang, href }) =>
          '    <xhtml:link rel="alternate" hreflang="' + hreflang + '" href="' + escapeXml(href) + '" />',
      )
      return ['  <url>', '    <loc>' + escapeXml(canonicalUrl(lang, path)) + '</loc>', ...alternates, '  </url>'].join(
        '\n',
      )
    }),
  )
  return [
    '<?xml version="1.0" encoding="UTF-8"?>',
    '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9" xmlns:xhtml="http://www.w3.org/1999/xhtml">',
    ...entries,
    '</urlset>',
    '',
  ].join('\n')
}

export async function renderLlms() {
  const locales = await Promise.all(
    LANGS.map(async (lang) => {
      const [core] = await Promise.all([loadCore(lang), loadUi(lang)])
      const pages = Object.entries(editorialPages).map(([key, path]) =>
        markdownLink(catalogFor(lang).editorial[key as keyof typeof editorialPages].title, canonicalUrl(lang, path)),
      )
      pages.push(markdownLink(m.ui_intro({}, { locale: lang }), canonicalUrl(lang, '/guide/intro')))
      const sep = localeSeparator(lang)
      const chapters = manifest.routes.flatMap((route) =>
        route.sections.map(({ sectionId }) => {
          const name = [core[route.labelId ?? ''] ?? route.id, core['section.' + sectionId + '.title'] ?? sectionId]
          const title = [...new Set(name)].join(sep)
          return (
            '- ' +
            markdownLink(title, canonicalUrl(lang, markdownPath(sectionId))) +
            ' (' +
            markdownLink('HTML', canonicalUrl(lang, chapterPath(sectionId))) +
            ')'
          )
        }),
      )
      return ['## ' + LANGUAGE_LABELS[lang], '', '- ' + pages.join(sep), ...chapters, '']
    }),
  )
  return [
    '# CLANNAD',
    '',
    '> Localized walkthroughs based on the 2008 KamiKey/KeyFC guide, with Lean 4 verification for Steam build 6751983.',
    '',
    '> Spoiler warning: Linked chapter Markdown exports contain spoilers.',
    '',
    '> ' + llmPolicyNotice,
    '',
    'The Introduction and other editorial pages are HTML-only.',
    '',
    'Each Markdown file covers one chapter. Branch links identify possibilities from the current node. The HTML links are the canonical source pages.',
    '',
    ...locales.flat(),
  ].join('\n')
}
