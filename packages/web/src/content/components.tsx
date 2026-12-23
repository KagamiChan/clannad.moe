import type { MDXComponents, MDXContent } from 'mdx/types'
import type { ComponentProps, ReactNode } from 'react'
import type { Lang as Locale } from '../i18n'
import { Alert } from '../components/ui/alert'
import { Separator } from '../components/ui/separator'
import { EditorialHeader } from './editorial-header'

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

export const sharedMdxComponents = {
  table: ScrollableTable,
  Alert,
  EditorialHeader,
  Lang,
  Separator,
} satisfies MDXComponents

export function ContentProse({
  Content,
  lang,
  components,
}: {
  Content: MDXContent
  lang: Locale
  components?: MDXComponents
}) {
  const mdxComponents = components ? { ...sharedMdxComponents, ...components } : sharedMdxComponents

  return (
    <div className="overflow-x-clip bg-[var(--bg-page)]">
      <article className="site-prose motion-content mx-auto max-w-3xl px-4 pb-9 sm:px-8 sm:pb-14">
        <Content lang={lang} components={mdxComponents} />
      </article>
    </div>
  )
}
