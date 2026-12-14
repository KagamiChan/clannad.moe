import type { ReactNode } from 'react'
import { ExternalLink } from 'lucide-react'
import { m, type Lang } from '../i18n'
import { companions, editions, type Edition, type EditionId, type TextLanguage } from './editions'

export function RelatedReleases({ lang }: { lang: Lang }) {
  return (
    <section>
      <h2>{m.ui_edition_related({}, { locale: lang })}</h2>
      <div className="divide-y divide-[var(--border-soft)] rounded-xl border border-[var(--border-soft)] bg-white px-4">
        {companions.map(({ title, url }) => (
          <a key={url} href={url} target="_blank" rel="noopener noreferrer"
            className="flex items-center justify-between gap-3 py-3 text-sm font-medium !no-underline">
            {title}<ExternalLink size={14} className="shrink-0" aria-hidden="true" />
          </a>
        ))}
      </div>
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
    <section className="store-edition my-5 rounded-2xl border border-[var(--border-soft)] bg-white p-5 shadow-[var(--shadow-card)] transition-all duration-150 hover:border-[var(--accent-sky-border)] hover:shadow-[var(--shadow-card-hover)] sm:p-6">
      <div className="flex flex-wrap items-center gap-x-2 gap-y-1">
        <h2 className="m-0 border-0 p-0 text-[1.14rem] font-semibold tracking-[-0.01em] text-[var(--ink-primary)]">
          {edition.platform}
        </h2>
        <span className="inline-flex items-center rounded-full border border-[var(--border-soft)] bg-[var(--bg-sidebar)] px-2.5 py-0.5 text-xs font-medium text-[var(--ink-muted)]">
          {edition.publisher}
        </span>
        {edition.compatNote && (
          <span className="text-xs text-[var(--ink-muted)]">
            {edition.compatNote[lang]}
          </span>
        )}
      </div>
      <div className="mt-2 text-[0.93rem] leading-relaxed text-[var(--ink-secondary)] [&>p]:my-0">
        {children}
      </div>
      <dl className="edition-specs mt-4 border-t border-[#ebf1f7] pt-3.5 text-[0.84rem]">
        <div className="min-w-0">
          <dt className="text-[0.74rem] font-medium text-[var(--ink-muted)]">{m.ui_edition_languages({}, locale)}</dt>
          <dd className="mt-0.5 ml-0 font-medium text-[var(--ink-primary)]">{languagesText}</dd>
        </div>
      </dl>
      <div className="mt-4 flex flex-wrap items-center justify-between gap-3 border-t border-[#f0f4f8] pt-3.5">
        <div className="flex min-w-0 flex-wrap gap-1.5">
          {edition.stores.map(({ region, url, label }) => (
            <a
              key={region}
              href={url}
              target="_blank"
              rel="noopener noreferrer"
              className="inline-flex items-center gap-1 rounded-lg border border-[var(--accent-sky-border)] bg-[var(--accent-sky-soft)]/70 px-2.5 py-1.5 text-[0.82rem] font-medium !no-underline hover:border-[var(--accent-sky)]"
            >
              {label?.[lang] ?? regions.of(region)} {label && <ExternalLink size={12} aria-hidden="true" />}
            </a>
          ))}
        </div>
        {edition.officialUrl && (
          <a
            href={edition.officialUrl}
            target="_blank"
            rel="noopener noreferrer"
            className="inline-flex items-center gap-1 text-[0.8rem] !text-[var(--ink-muted)] !no-underline hover:!text-[var(--accent-sky-deep)]"
          >
            {m.ui_edition_official({}, locale)}
            <ExternalLink size={12} aria-hidden="true" />
          </a>
        )}
      </div>
    </section>
  )
}
