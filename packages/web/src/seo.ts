import { catalogFor } from './catalog.ts'
import { serializeJsonLd } from './agent-http'
import { routeEntry } from './manifest'
import { localeSeparator, m, routeLabel, type Lang } from './i18n'
import {
  canonicalUrl,
  chapterMarkdownLink,
  chapterPath,
  editorialPages,
  languageAlternates,
  llmsLink,
  siteOrigin,
  type EditorialPage,
} from './public-pages'
import type { Section } from '@clannad/core/types'
import { site } from './editorial'

function metadata(
  lang: Lang,
  path: string,
  label: string,
  description: string,
  chapter?: { section: Section; route: string },
) {
  const url = canonicalUrl(lang, path)
  const locale = { locale: lang }
  const social = new Intl.Locale(lang).maximize()
  const page = { url, inLanguage: lang, description }
  const game = { '@type': 'VideoGame', name: 'CLANNAD' }
  const isPartOf = { '@type': 'WebSite', name: site, url: siteOrigin }
  const graph: object[] = []
  if (path === '/') {
    graph.push({
      '@type': 'WebSite',
      name: site,
      ...page,
      about: { ...game, author: { '@type': 'Organization', name: 'Key' } },
    })
  } else {
    const crumbs: { name: string; item: string }[] = [
      { name: m.ui_site_home({}, locale), item: canonicalUrl(lang, '/') },
    ]
    if (chapter) {
      graph.push({
        '@type': 'Article',
        headline: label,
        ...page,
        mainEntityOfPage: url,
        isPartOf,
        about: game,
      })
      crumbs.push({ name: m.ui_site_guide({}, locale), item: canonicalUrl(lang, '/guide/intro') })
      const { section, route } = chapter
      const entry = routeEntry(section.route)
      const hasParentCrumb = Boolean(entry && entry !== section.sectionId && route !== section.title)
      if (hasParentCrumb && entry) {
        crumbs.push({ name: route, item: canonicalUrl(lang, chapterPath(entry)) })
      }
      crumbs.push({ name: hasParentCrumb ? section.title : label, item: url })
    } else {
      graph.push({ '@type': 'WebPage', name: label, ...page, isPartOf })
      crumbs.push({ name: label, item: url })
    }
    graph.push({
      '@type': 'BreadcrumbList',
      itemListElement: crumbs.map((crumb, index) => ({ '@type': 'ListItem', position: index + 1, ...crumb })),
    })
  }
  const socialImage = canonicalUrl(lang, '/og' + (path === '/' ? '/home' : path) + '.png')
  const sep = localeSeparator(lang)
  const title = path === '/' ? site + sep + catalogFor(lang).editorial.home.cardSubtitle : label + sep + site
  return {
    scripts: [
      {
        type: 'application/ld+json',
        children: serializeJsonLd({ '@context': 'https://schema.org', '@graph': graph }),
      },
    ],
    meta: [
      { title },
      { name: 'description', content: description },
      { property: 'og:type', content: path.startsWith('/guide/') ? 'article' : 'website' },
      { property: 'og:site_name', content: site },
      { property: 'og:title', content: title },
      { property: 'og:description', content: description },
      { property: 'og:url', content: url },
      { property: 'og:locale', content: social.language + '_' + social.region },
      { property: 'og:image', content: socialImage },
      { property: 'og:image:type', content: 'image/png' },
      { property: 'og:image:width', content: '1200' },
      { property: 'og:image:height', content: '630' },
      { property: 'og:image:alt', content: title },
      { name: 'twitter:card', content: 'summary_large_image' },
      { name: 'twitter:title', content: title },
      { name: 'twitter:description', content: description },
      { name: 'twitter:image', content: socialImage },
      { name: 'twitter:image:alt', content: title },
    ],
    links: [
      { rel: 'canonical', href: url },
      chapter
        ? { ...chapterMarkdownLink(lang, chapter.section.sectionId), title: m.ui_chapter_markdown({}, locale) }
        : llmsLink,
      ...languageAlternates(path).map(({ hreflang, href }) => ({ rel: 'alternate', hrefLang: hreflang, href })),
    ],
  }
}

export function editorialHead(page: EditorialPage) {
  return ({ match }: { match: { context: { lang: Lang } } }) => {
    const { lang } = match.context
    const { title, description } = catalogFor(lang).editorial[page]
    return metadata(lang, editorialPages[page], title, description)
  }
}

export function chapterHead({ loaderData }: { loaderData?: { lang: Lang; section: Section } }) {
  if (!loaderData) return {}
  const { lang, section } = loaderData
  const route = routeLabel(lang, section.route)
  const context = route === section.title ? route : route + localeSeparator(lang) + section.title
  return metadata(
    lang,
    chapterPath(section.sectionId),
    context,
    m.ui_chapter_description({ context }, { locale: lang }),
    { section, route },
  )
}

export function introHead({ match }: { match: { context: { lang: Lang } } }) {
  const locale = { locale: match.context.lang }
  return metadata(locale.locale, '/guide/intro', m.ui_intro({}, locale), m.ui_intro_description({}, locale))
}
