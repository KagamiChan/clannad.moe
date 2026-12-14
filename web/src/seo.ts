import { m, routeLabel, type Lang } from './i18n'
import { canonicalUrl, chapterPath, editorialPages, languageAlternates, markdownPath, type EditorialPage } from './public-pages'
import type { Section } from './types'
import { editorial, site } from './editorial'

const socialLocales = { 'zh-CN': 'zh_CN', en: 'en_US', ja: 'ja_JP' } satisfies Record<Lang, string>

function metadata(lang: Lang, path: string, label: string, description: string, type: 'website' | 'article') {
  const url = canonicalUrl(lang, path)
  const socialImage = canonicalUrl(lang, '/og' + (path === '/' ? '/home' : path) + '.png')
  const title = label === site ? site : label + ' · ' + site
  return {
    meta: [
      { title },
      { name: 'description', content: description },
      { property: 'og:type', content: type },
      { property: 'og:site_name', content: site },
      { property: 'og:title', content: title },
      { property: 'og:description', content: description },
      { property: 'og:url', content: url },
      { property: 'og:locale', content: socialLocales[lang] },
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
      ...languageAlternates(path).map(({ hreflang, href }) => ({ rel: 'alternate', hrefLang: hreflang, href })),
    ],
  }
}

export function editorialHead(page: EditorialPage) {
  return ({ match }: { match: { context: { lang: Lang } } }) => {
    const { lang } = match.context
    const { title, description } = editorial[lang][page]
    return metadata(lang, editorialPages[page], title, description, 'website')
  }
}

export function chapterHead({ loaderData }: { loaderData?: { lang: Lang; section: Section } }) {
  if (!loaderData) return {}
  const { lang, section } = loaderData
  const route = routeLabel(lang, section.route)
  const context = route === section.title ? route : route + ' · ' + section.title
  const descriptions = {
    'zh-CN': '《CLANNAD》' + context + ' 攻略流程：查看关键选项、分支条件与结局路线，默认开启防剧透。',
    en: 'CLANNAD walkthrough for ' + context + ': choices, branch conditions, and endings, with Spoiler Shield on by default.',
    ja: '『CLANNAD』' + context + 'の攻略チャート。選択肢・分岐条件・エンディングを、ネタバレ防止が有効な状態で確認できます。',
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
