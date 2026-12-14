import type { MDXComponents, MDXContent } from 'mdx/types'
import type { ComponentPropsWithoutRef } from 'react'
import type { Lang } from '../i18n'
import { Alert } from '../components/ui/alert'
import { EditorialHeader } from './editorial-header'
import { CreditLogos } from './credit-logos'
import { EditionCard, RelatedReleases } from './edition-card'
import { HomeHero } from './home-hero'
import { TimelineList } from './timeline-list'

function ScrollableTable(props: ComponentPropsWithoutRef<'table'>) {
  return (
    <div className="editorial-table my-6 overflow-x-auto rounded-xl border border-[var(--border-soft)] bg-white shadow-[var(--shadow-card)]">
      <table {...props} className="max-sm:has-[th:nth-child(3)]:min-w-[520px] sm:min-w-0" />
    </div>
  )
}

export const mdxComponents = {
  table: ScrollableTable,
  Alert,
  EditorialHeader,
  CreditLogos,
  EditionCard,
  RelatedReleases,
  TimelineList,
} satisfies MDXComponents

export function ContentProse({
  Content,
  lang,
  variant = 'folio',
}: {
  Content: MDXContent
  lang: Lang
  variant?: 'home' | 'folio'
}) {
  const content = <Content lang={lang} components={mdxComponents} />
  if (variant === 'home') return <HomeHero lang={lang}>{content}</HomeHero>

  return (
    <div className="overflow-x-clip bg-[var(--bg-page)]">
      <article className="site-prose mx-auto max-w-3xl px-4 pb-9 sm:px-8 sm:pb-14">
        {content}
      </article>
    </div>
  )
}
