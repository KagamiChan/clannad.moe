import { m, routeLabel, type Lang } from './i18n'
import { canonicalUrl, chapterPath, editorialPages, languageAlternates, markdownPath, type EditorialPage } from './public-pages'
import type { Section } from './types'
import { editorial, site } from './editorial'

const social = {
  'zh-CN': { locale: 'zh_CN', alt: 'CLANNAD.MOE与金色光玉徽记' },
  en: { locale: 'en_US', alt: 'CLANNAD.MOE and its golden Light Orb emblem' },
  ja: { locale: 'ja_JP', alt: 'CLANNAD.MOEと金色の光の玉のエンブレム' },
} satisfies Record<Lang, { locale: string; alt: string }>

function metadata(lang: Lang, path: string, label: string, description: string, type: 'website' | 'article') {
  const url = canonicalUrl(lang, path)
  const { locale, alt: emblem } = social[lang]
  const socialImage = canonicalUrl(lang, '/og' + (path === '/' ? '/home' : path) + '.png')
  const title = label === site ? site : label + ' · ' + site
  const alt = label === site ? emblem : label + ' · ' + emblem
  return {
    meta: [
      { title },
      { name: 'description', content: description },
      { property: 'og:type', content: type },
      { property: 'og:site_name', content: site },
      { property: 'og:title', content: title },
      { property: 'og:description', content: description },
      { property: 'og:url', content: url },
      { property: 'og:locale', content: locale },
      { property: 'og:image', content: socialImage },
      { property: 'og:image:type', content: 'image/png' },
      { property: 'og:image:width', content: '1200' },
      { property: 'og:image:height', content: '630' },
      { property: 'og:image:alt', content: alt },
      { name: 'twitter:card', content: 'summary_large_image' },
      { name: 'twitter:title', content: title },
      { name: 'twitter:description', content: description },
      { name: 'twitter:image', content: socialImage },
      { name: 'twitter:image:alt', content: alt },
    ],
    links: [
      { rel: 'canonical', href: url },
      ...languageAlternates(path).map(({ hreflang, href }) => ({ rel: 'alternate', hrefLang: hreflang, href })),
    ],
  }
}

export function editorialHead(page: EditorialPage) {
  return ({ match }: { match: { context: { lang: Lang } } }) => {
    const { lang } = match.context
    const [title, description] = editorial[lang][page]
    return metadata(lang, editorialPages[page], title, description, 'website')
  }
}

export function chapterHead({ loaderData }: { loaderData?: { lang: Lang; section: Section } }) {
  if (!loaderData) return {}
  const { lang, section } = loaderData
  const route = routeLabel(lang, section.route)
  const context = route === section.title ? route : route + ' · ' + section.title
  const descriptions = {
    'zh-CN': 'CLANNAD ' + context + '攻略。查看游戏选项、分支条件、结局及相连章节。',
    en: 'CLANNAD walkthrough for ' + context + ', with exact game choices, branch conditions, outcomes and links to related chapters.',
    ja: 'CLANNAD『' + context + '』の攻略。ゲーム内の選択肢、分岐条件、エンディング、関連章を確認できます。',
  }
  const head = metadata(lang, chapterPath(section.sectionId), context, descriptions[lang], 'article')
  return {
    ...head,
    links: [
      ...head.links,
      {
        rel: 'alternate',
        type: 'text/markdown',
        title: m.ui_chapter_markdown({}, { locale: lang }),
        href: canonicalUrl(lang, markdownPath(section.sectionId)),
      },
    ],
  }
}

export function introHead({ match }: { match: { context: { lang: Lang } } }) {
  const locale = { locale: match.context.lang }
  return metadata(locale.locale, '/guide/intro', m.ui_intro({}, locale),
    m.ui_intro_description({}, locale), 'article')
}
