import type { MDXComponents, MDXContent } from 'mdx/types'
import type { ComponentProps, ReactNode } from 'react'
import type { Lang as Locale } from '../i18n'
import { Alert } from '../components/ui/alert'
import { EditorialHeader } from './editorial-header'
import { EditionCard, RelatedReleases } from './edition-card'
import { HomeHero } from './home-hero'
import { TimelineList } from './timeline-list'

const logos = import.meta.glob<string>('../assets/guidebook/Ori/Misc/Misc_Logo_*.png', {
  query: '?url',
  import: 'default',
  eager: true,
})

export function Lang({ code, children }: { code: 'ja' | 'zh-CN'; children: ReactNode }) {
  return <span lang={code}>{children}</span>
}

function ScrollableTable(props: ComponentProps<'table'>) {
  return (
    <div
      tabIndex={0}
      className="editorial-table my-6 overflow-x-auto rounded-xl border border-[var(--border-soft)] bg-white shadow-[var(--shadow-card)]"
    >
      <table {...props} className="max-sm:has-[th:nth-child(3)]:min-w-[520px] sm:min-w-0" />
    </div>
  )
}

export const mdxComponents = {
  table: ScrollableTable,
  img({ src, className, ...props }: ComponentProps<'img'>) {
    const logo = src ? logos[src] : undefined
    return (
      <img
        {...props}
        src={logo ?? src}
        className={className ?? (logo ? 'mb-1 inline-block h-7 w-auto align-bottom' : undefined)}
      />
    )
  },
  Alert,
  EditorialHeader,
  EditionCard,
  Lang,
  RelatedReleases,
  TimelineList,
} satisfies MDXComponents

export function ContentProse({
  Content,
  lang,
  variant = 'folio',
}: {
  Content: MDXContent
  lang: Locale
  variant?: 'home' | 'folio'
}) {
  const content = <Content lang={lang} components={mdxComponents} />
  if (variant === 'home') return <HomeHero lang={lang}>{content}</HomeHero>

  return (
    <div className="overflow-x-clip bg-[var(--bg-page)]">
      <article className="site-prose motion-content mx-auto max-w-3xl px-4 pb-9 sm:px-8 sm:pb-14">
        {content}
      </article>
    </div>
  )
}
