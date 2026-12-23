import type { ReactNode } from 'react'
import { ExternalLink } from 'lucide-react'
import { Badge } from '../components/ui/badge'
import { Button } from '../components/ui/button'
import { Card } from '../components/ui/card'
import { Separator } from '../components/ui/separator'
import { m, type Lang } from '../i18n'
import { companions, editions, type Edition, type EditionId, type TextLanguage } from './editions'

export function RelatedReleases({ lang }: { lang: Lang }) {
  return (
    <section>
      <h2>{m.ui_edition_related({}, { locale: lang })}</h2>
      <Card className="divide-y divide-[var(--border-soft)] px-4">
        {companions.map(({ title, url }) => (
          <a key={url} href={url} target="_blank" rel="noopener noreferrer"
            className="flex items-center justify-between gap-3 py-3 text-sm font-medium no-underline!">
            {title}<ExternalLink size={14} className="shrink-0" aria-hidden="true" />
          </a>
        ))}
      </Card>
    </section>
  )
}

export function EditionCard({ id, lang, children }: { id: EditionId; lang: Lang; children: ReactNode }) {
  const edition: Edition = editions[id]
  const locale = { locale: lang }
  const languages: Record<TextLanguage, string> = {
    'zh-Hans': m.ui_edition_zh({}, locale),
    en: m.ui_edition_en({}, locale),
    ja: m.ui_edition_ja({}, locale),
  }
  const regions = new Intl.DisplayNames(lang, { type: 'region', style: 'short' })
  const languagesText = edition.textLanguages
    .map((code) => languages[code])
    .join(m.ui_edition_separator({}, locale))

  return (
    <Card variant="interactive" className="store-edition my-5 p-5 sm:p-6">
      <div className="flex flex-wrap items-center gap-x-2 gap-y-1">
        <h2 className="m-0 border-0 p-0 text-[1.14rem] font-semibold tracking-[-0.01em] text-[var(--ink-primary)]">
          {edition.platform}
        </h2>
        <Badge variant="sky">{typeof edition.publisher === 'string' ? edition.publisher : edition.publisher({}, locale)}</Badge>
        {edition.compatNote && (
          <span className="text-xs text-[var(--ink-muted)]">
            {edition.compatNote({}, { locale: lang })}
          </span>
        )}
      </div>
      <div className="mt-2 text-[0.93rem] leading-relaxed text-[var(--ink-secondary)] [&>p]:my-0">
        {children}
      </div>
      <Separator className="my-3.5" />
      <dl className="edition-specs text-[0.84rem]">
        <div className="min-w-0">
          <dt className="text-[0.74rem] font-medium text-[var(--ink-muted)]">{m.ui_edition_languages({}, locale)}</dt>
          <dd className="mt-0.5 ml-0 font-medium text-[var(--ink-primary)]">{languagesText}</dd>
        </div>
      </dl>
      <Separator className="my-3.5" />
      <div className="flex flex-wrap items-center justify-between gap-3">
        {edition.stores.length > 0 && (
          <div className="flex min-w-0 flex-wrap gap-1.5">
            {edition.stores.map(({ region, url, label }) => (
              <Button key={region} asChild variant="outline" size="sm" className="rounded-full no-underline!">
                <a href={url} target="_blank" rel="noopener noreferrer">
                  {label?.({}, { locale: lang }) ?? regions.of(region)} {label && <ExternalLink size={12} aria-hidden="true" />}
                </a>
              </Button>
            ))}
          </div>
        )}
        {edition.officialUrl && (
          <a
            href={edition.officialUrl}
            target="_blank"
            rel="noopener noreferrer"
            className="inline-flex items-center gap-1 text-[0.8rem] text-[var(--ink-muted)]! no-underline! hover:text-[var(--accent-sky-deep)]!"
          >
            {m.ui_edition_official({}, locale)}
            <ExternalLink size={12} aria-hidden="true" />
          </a>
        )}
      </div>
    </Card>
  )
}
