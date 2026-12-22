import { HeadContent, Outlet, Scripts, createRootRoute, useLocation } from '@tanstack/react-router'
import { Provider } from 'jotai'
import { use, useEffect, type ReactNode } from 'react'
import { LANG_KEY, m, hasUiCatalog, loadUi } from '../i18n'
import { DEFAULT_LANG, languageFromPath } from '@clannad/core/language'
import { localeFontStylesheet, plexSansUrl } from '../fonts'
import { NavigationProgress } from '../navigation-progress'
import { LiveAnnouncer } from '@/components/ui/live-announcer'
import { SiteShell } from '../SiteShell'
import { BrandWordmark } from '../brand'
import { site } from '../editorial'
import '../style.css'

export const Route = createRootRoute({
  beforeLoad: async ({ location }) => {
    await loadUi(languageFromPath(location.pathname) ?? DEFAULT_LANG)
  },
  component: RootComponent,
  head: () => ({
    meta: [
      { charSet: 'utf-8' },
      { name: 'viewport', content: 'width=device-width, initial-scale=1' },
      { name: 'theme-color', content: '#fbfcfa' },
    ],
    links: [
      { rel: 'stylesheet', href: plexSansUrl },
      { rel: 'manifest', href: '/manifest.webmanifest' },
      { rel: 'icon', href: '/favicon.ico', sizes: '32x32' },
      { rel: 'icon', type: 'image/svg+xml', href: '/favicon.svg' },
      { rel: 'apple-touch-icon', sizes: '180x180', href: '/apple-touch-icon.png' },
    ],
  }),
  shellComponent: RootDocument,
  notFoundComponent: () => <RootMessage missing />,
  errorComponent: () => <RootMessage />,
})

function RootMessage({ missing = false }: { missing?: boolean }) {
  const lang = useLocation({ select: ({ pathname }) => languageFromPath(pathname) })
  const locale = lang ?? DEFAULT_LANG
  // The client entry preloads catalogs only for URLs with a language prefix.
  if (missing && !lang && typeof window !== 'undefined') use(loadUi(locale))
  const copy = hasUiCatalog(locale)
    ? {
        missing: m.ui_root_missing({}, { locale }),
        error: m.ui_root_error({}, { locale }),
        home: m.ui_root_home({}, { locale }),
        guide: m.ui_root_guide({}, { locale }),
      }
    : { missing: '404', error: 'Error', home: '/', guide: '/guide/' }
  const heading = missing ? copy.missing : copy.error
  const title = `${heading} · ${site}`
  useEffect(() => {
    document.title = title
  }, [title])
  const home = `/${LANG_KEY[locale]}/`
  const card = (
    <div className="flex flex-1 items-center justify-center px-4">
      <div className="load-error w-full max-w-md" role="alert">
        {missing && <span className="tracking-widest text-[var(--ink-muted)]">404</span>}
        <h1 className="text-xl font-medium text-[var(--ink-primary)]">{heading}</h1>
        <div className="mt-2 flex flex-wrap justify-center gap-2 font-medium">
          <a
            className="rounded-lg bg-[var(--accent-sky)] px-4 py-2 text-white hover:bg-[var(--accent-sky-deep)]"
            href={home}
          >
            {copy.home}
          </a>
          <a
            className="rounded-lg border border-[var(--accent-sky-border)] px-4 py-2 text-[var(--accent-sky-deep)] hover:bg-[var(--accent-sky-soft)]"
            href={home + 'guide/intro'}
          >
            {copy.guide}
          </a>
        </div>
      </div>
    </div>
  )
  if (!hasUiCatalog(locale)) {
    return (
      <>
        <title>{title}</title>
        <div className="site-shell flex min-h-dvh flex-col">
          <header className="border-b border-[var(--border-soft)] p-4">
            <a href={home}>
              <BrandWordmark />
            </a>
          </header>
          <main id="main" className="flex flex-1">
            {card}
          </main>
        </div>
      </>
    )
  }
  return (
    <>
      <title>{title}</title>
      <SiteShell lang={locale}>{card}</SiteShell>
    </>
  )
}

function syncLocaleFontStylesheet(href: string | null) {
  const existing = document.head.querySelector<HTMLLinkElement>('link[data-locale-font]')
  if (!href) {
    existing?.remove()
    return
  }
  if (existing && existing.getAttribute('href') === href) return
  existing?.remove()
  const link = document.createElement('link')
  link.rel = 'stylesheet'
  link.href = href
  link.dataset.localeFont = ''
  document.head.appendChild(link)
}

if (typeof document !== 'undefined') {
  const initialLang = languageFromPath(window.location.pathname)
  syncLocaleFontStylesheet(initialLang ? localeFontStylesheet(initialLang) : null)
}

function RootComponent() {
  const localeFontHref = useLocation({
    select: ({ pathname }) => {
      const lang = languageFromPath(pathname)
      return lang ? localeFontStylesheet(lang) : null
    },
  })
  useEffect(() => {
    syncLocaleFontStylesheet(localeFontHref)
  }, [localeFontHref])
  useEffect(() => {
    if (import.meta.env.PROD && 'serviceWorker' in navigator) {
      void navigator.serviceWorker.register('/sw.js').catch(console.error)
    }
  }, [])
  return (
    <Provider>
      <LiveAnnouncer>
        <NavigationProgress />
        <Outlet />
      </LiveAnnouncer>
    </Provider>
  )
}

function RootDocument({ children }: Readonly<{ children: ReactNode }>) {
  const pathLang = useLocation({ select: ({ pathname }) => languageFromPath(pathname) })
  const lang = pathLang ?? DEFAULT_LANG
  const localeFontHref = pathLang ? localeFontStylesheet(pathLang) : null
  return (
    <html lang={lang}>
      <head>
        <HeadContent />
        {localeFontHref && (
          <noscript>
            <link rel="stylesheet" href={localeFontHref} />
          </noscript>
        )}
      </head>
      <body>
        {children}
        <Scripts />
      </body>
    </html>
  )
}
