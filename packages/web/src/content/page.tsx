import { lazyRouteComponent } from '@tanstack/react-router'
import { type Lang } from '../i18n'

export const contentPages = {
  home: {
    'zh-CN': lazyRouteComponent(() => import('./home.zh-CN.mdx')),
    en: lazyRouteComponent(() => import('./home.en.mdx')),
    ja: lazyRouteComponent(() => import('./home.ja.mdx')),
  },
  timeline: {
    'zh-CN': lazyRouteComponent(() => import('./timeline.zh-CN.mdx')),
    en: lazyRouteComponent(() => import('./timeline.en.mdx')),
    ja: lazyRouteComponent(() => import('./timeline.ja.mdx')),
  },
  staff: {
    'zh-CN': lazyRouteComponent(() => import('./staff.zh-CN.mdx')),
    en: lazyRouteComponent(() => import('./staff.en.mdx')),
    ja: lazyRouteComponent(() => import('./staff.ja.mdx')),
  },
  buy: {
    'zh-CN': lazyRouteComponent(() => import('./buy.zh-CN.mdx')),
    en: lazyRouteComponent(() => import('./buy.en.mdx')),
    ja: lazyRouteComponent(() => import('./buy.ja.mdx')),
  },
  about: {
    'zh-CN': lazyRouteComponent(() => import('./about.zh-CN.mdx')),
    en: lazyRouteComponent(() => import('./about.en.mdx')),
    ja: lazyRouteComponent(() => import('./about.ja.mdx')),
  },
}

export type ContentPage = keyof typeof contentPages

export function contentLoader(page: ContentPage) {
  return async ({ context }: { context: { lang: Lang } }) => {
    // Preload the active MDX module before SSR renders the article.
    await contentPages[page][context.lang].preload?.()
  }
}
