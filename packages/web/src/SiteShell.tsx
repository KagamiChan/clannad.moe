import { cn } from '@/lib/utils'
import { commitUrl, displayTime, isoTime, shortSha } from './build-info'
import { Link, useMatch } from '@tanstack/react-router'
import type { ReactNode } from 'react'
import { BrandWordmark, DangoMark } from './brand'
import { catalogFor } from './catalog'
import { LANG_KEY, localeSeparator, m, type Lang } from './i18n'
import { LocaleSwitcher } from './locale-switcher'

const navLink =
  'inline-flex items-center self-stretch shrink-0 border-b-2 border-transparent px-1 py-1 text-[0.78rem] font-medium text-[var(--ink-secondary)] no-underline hover:text-[var(--accent-sky-deep)] aria-[current=page]:border-[var(--accent-sky)] aria-[current=page]:text-[var(--accent-sky-deep)] sm:px-2 sm:py-1.5 sm:text-[0.84rem]'

export function SkipLink({ lang }: { lang: Lang }) {
  return (
    <a
      className="skip-link fixed top-2 left-2 z-50 -translate-y-[200%] rounded-lg border border-[var(--border-strong)] bg-white px-3 py-1.5 text-sm font-medium text-[var(--ink-primary)] no-underline shadow-md focus:translate-y-0"
      href="#main"
    >
      {m.ui_skip({}, { locale: lang })}
    </a>
  )
}

export function SiteHeader({ lang, menu }: { lang: Lang; menu?: ReactNode }) {
  const guide = useMatch({ from: '/$lang/guide', shouldThrow: false })
  const params = { lang: LANG_KEY[lang] }
  const locale = { locale: lang }
  return (
    <header className="site-header sticky top-0 z-(--z-header) col-span-full flex flex-wrap items-center gap-x-2 border-b border-[var(--border-soft)] bg-[var(--bg-mast)] px-2 shadow-[0_1px_8px_rgba(27,43,58,0.05)] backdrop-blur-md guide-wide:h-12 guide-wide:flex-nowrap guide-wide:gap-x-6 guide-wide:px-4">
      <div className="spring-hairline absolute inset-x-0 top-0 h-[2px]" aria-hidden="true" />
      <div className="w-8 guide-wide:hidden">{menu}</div>
      <Link
        to="/$lang/"
        params={params}
        activeOptions={{ exact: true }}
        aria-label={m.ui_site_home({}, locale)}
        className="site-brand brand flex h-12 shrink-0 items-center text-[var(--ink-primary)] no-underline guide-wide:h-full"
      >
        <BrandWordmark variant="responsive" subtitle={catalogFor(lang).editorial.home.cardSubtitle} />
      </Link>
      <div className="ml-auto">
        <LocaleSwitcher lang={lang} />
      </div>
      <nav
        aria-label={m.ui_site_nav({}, locale)}
        className="flex h-8 w-full items-center justify-evenly whitespace-nowrap border-t border-[var(--border-soft)] guide-wide:h-full guide-wide:w-auto guide-wide:gap-1.5 guide-wide:border-t-0"
      >
        <Link to="/$lang/guide/intro" params={params} className={navLink} aria-current={guide ? 'page' : undefined}>
          {m.ui_site_guide({}, locale)}
        </Link>
        <Link to="/$lang/timeline" params={params} className={navLink}>
          {m.ui_site_timeline({}, locale)}
        </Link>
        <Link to="/$lang/staff" params={params} className={navLink}>
          {m.ui_site_staff({}, locale)}
        </Link>
        <Link to="/$lang/buy" params={params} className={navLink}>
          {m.ui_site_buy({}, locale)}
        </Link>
        <Link to="/$lang/about" params={params} className={navLink}>
          {m.ui_site_about_nav({}, locale)}
        </Link>
      </nav>
    </header>
  )
}

export function SiteShell({ lang, children }: { lang: Lang; children: ReactNode }) {
  return (
    <div className="site-shell flex min-h-dvh flex-col bg-[var(--bg-page)]">
      <SkipLink lang={lang} />
      <SiteHeader lang={lang} />
      <main id="main" className="flex flex-1 flex-col">
        {children}
      </main>
      <SiteFooter lang={lang} />
    </div>
  )
}

export function SiteFooter({
  lang,
  variant = 'default',
  className,
}: {
  lang: Lang
  variant?: 'default' | 'compact' | 'drawer'
  className?: string
}) {
  const locale = { locale: lang }
  const sep = localeSeparator(lang).trim()
  const alignment = variant === 'drawer' ? 'justify-start' : 'justify-center'
  const hash = <code className="font-mono tabular-nums">{shortSha}</code>
  return (
    <footer
      className={cn(
        'flex gap-2 border-t border-[var(--border-soft)]',
        variant === 'default' &&
          'flex-col items-center justify-between bg-white/75 px-4 py-5 text-center text-sm text-muted-foreground sm:flex-row',
        variant === 'compact' &&
          'col-span-full row-start-4 min-h-7 items-center justify-between bg-white/85 px-4 py-1 text-[11px] leading-tight text-[var(--ink-muted)]',
        variant === 'drawer' && 'mt-auto shrink-0 flex-col px-2 pt-3 text-[11px] text-[var(--ink-muted)]',
        className,
      )}
    >
      <div className={cn('flex flex-wrap items-center gap-x-2 gap-y-1', alignment)}>
        <DangoMark size={variant === 'default' ? 17 : 15} />
        <span className="font-light tracking-[0.2em] text-[var(--ink-primary)]">CLANNAD.MOE</span>
        <span aria-hidden="true">{sep}</span>
        <span>{catalogFor(lang).editorial.home.cardSubtitle}</span>
      </div>
      <div
        className={cn(
          'flex flex-wrap items-center gap-x-1.5 gap-y-1 [&_a]:underline [&_a]:underline-offset-2 [&_a]:decoration-current/60 [&_a:hover]:decoration-current',
          alignment,
          variant === 'default' && 'text-xs text-[var(--ink-secondary)]',
        )}
      >
        <a href="https://github.com/KagamiChan/clannad.moe">GitHub</a>
        <span aria-hidden="true">{sep}</span>
        <a href="/llms.txt">llms.txt</a>
        <span aria-hidden="true">{sep}</span>
        <span className="inline-flex gap-0.5 whitespace-nowrap">
          <a rel="license" href="https://creativecommons.org/licenses/by-nc-sa/4.0/">
            CC BY-NC-SA 4.0
          </a>
          <a href="https://github.com/KagamiChan/clannad.moe/blob/master/LICENSE-CONTENT.md">
            {m.ui_site_license_scope({}, locale)}
          </a>
        </span>
        <span aria-hidden="true">{sep}</span>
        {commitUrl ? <a href={commitUrl}>{hash}</a> : hash}
        {displayTime && (
          <>
            <span aria-hidden="true">{sep}</span>
            <time className="font-mono tabular-nums" dateTime={isoTime}>
              {displayTime}
            </time>
          </>
        )}
      </div>
    </footer>
  )
}
