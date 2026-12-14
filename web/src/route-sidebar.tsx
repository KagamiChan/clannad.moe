import { Fragment, useLayoutEffect, useRef } from 'react'
import { Link } from '@tanstack/react-router'
import { BookOpen, Menu, PanelLeftClose, PanelLeftOpen, X } from 'lucide-react'
import { Button } from '@/components/ui/button'
import { Dialog, DialogContent, DialogTitle, DialogTrigger } from '@/components/ui/dialog'
import { Popover, PopoverContent, PopoverTrigger } from '@/components/ui/popover'
import { cn } from '@/lib/utils'
import { LANG_KEY, coreValue, sectionTitle, m, type Lang } from './i18n'
import { SiteFooter } from './SiteShell'
import { RouteIcon } from './icons'
import { manifest, sectionLink } from './manifest'
import type { Panel } from './state'
import { useMediaQuery } from './use-media-query'

interface RouteNavigation {
  lang: Lang
  sectionId: string
  route?: string
  switchPanel: (next: Panel) => void
}

interface Rail {
  open: boolean
  onOpenChange: (open: boolean) => void
}

export function MobileRouteMenu({ menu, ...navigation }: RouteNavigation & { menu: boolean }) {
  const locale = { locale: navigation.lang }
  return (
    <Dialog open={menu} onOpenChange={open => navigation.switchPanel(open ? 'menu' : null)}>
      <DialogTrigger asChild>
        <Button variant="mast" size="sm" className="menu size-8 p-0" aria-label={m.ui_menu({}, locale)}>
          <Menu size={16} strokeWidth={2} aria-hidden="true" />
        </Button>
      </DialogTrigger>
      <DialogContent
        className="nav open inset-y-0 left-0 max-h-none w-[min(82vw,286px)] translate-x-0 translate-y-0 gap-0.5 overflow-y-auto rounded-none bg-[var(--bg-sidebar)] px-2.5 py-3.5 shadow-[8px_0_32px_rgba(23,38,53,0.22)]"
        aria-modal="true"
        aria-describedby={undefined}
        closeLabel={m.ui_close({}, locale)}
        onOpenAutoFocus={event => {
          const active = (event.currentTarget as HTMLElement).querySelector<HTMLElement>('[aria-current="page"]')
          if (active) {
            event.preventDefault()
            active.focus()
          }
        }}
      >
        <DialogTitle className="mb-1.5 px-2 py-1 pr-10 text-[0.7rem] tracking-[0.16em] uppercase text-[var(--ink-muted)]">
          {m.ui_routes({}, locale)}
        </DialogTitle>
        <RouteLinks {...navigation} />
        <SiteFooter lang={navigation.lang} variant="drawer" />
      </DialogContent>
    </Dialog>
  )
}

export function RouteSidebar({ rail, onToggle, ...navigation }: RouteNavigation & {
  rail?: Rail
  onToggle: () => void
}) {
  const locale = { locale: navigation.lang }
  const navRef = useRef<HTMLElement>(null)
  const collapsed = Boolean(rail)
  const reducedMotion = useMediaQuery('(prefers-reduced-motion: reduce)')

  useLayoutEffect(() => {
    const active = navRef.current?.querySelector<HTMLElement>('[aria-current="page"]')
    active?.scrollIntoView({ block: 'nearest', behavior: reducedMotion ? 'instant' : 'smooth' })
  }, [navigation.sectionId, collapsed, reducedMotion])

  return (
    <aside ref={navRef}
      className={cn(
        'nav relative row-start-3 flex flex-col gap-0.5 overflow-x-hidden overflow-y-auto border-r border-[var(--border-soft)] bg-[var(--bg-sidebar)] py-3.5 guide-compact:hidden',
        collapsed ? 'items-center px-1.5' : 'px-2.5',
      )}
      aria-label={m.ui_routes({}, locale)}
    >
      <div
        className={cn(
          'mb-1.5 flex items-center',
          collapsed ? 'justify-center' : 'justify-between px-2',
        )}
      >
        {!collapsed && (
          <h2 className="m-0 text-[0.7rem] font-semibold tracking-[0.16em] uppercase text-[var(--ink-muted)]">
            {m.ui_routes({}, locale)}
          </h2>
        )}
        <Button
          variant="ghost"
          size="icon"
          className="sidebar-collapse-btn hidden h-7 w-7 p-0 text-muted-foreground hover:bg-[#e4edf6] hover:text-[var(--ink-primary)] guide-wide:inline-flex"
          aria-expanded={!collapsed}
          aria-label={
            collapsed
              ? m.ui_sidebar_expand({}, locale)
              : m.ui_sidebar_collapse({}, locale)
          }
          title={
            collapsed
              ? m.ui_sidebar_expand({}, locale)
              : m.ui_sidebar_collapse({}, locale)
          }
          onClick={onToggle}
        >
          {collapsed ? (
            <PanelLeftOpen size={15} strokeWidth={2} aria-hidden="true" />
          ) : (
            <PanelLeftClose size={15} strokeWidth={2} aria-hidden="true" />
          )}
        </Button>
      </div>
      <RouteLinks {...navigation} rail={rail} />
    </aside>
  )
}

function RouteLinks({ lang, sectionId, route, switchPanel, rail }: RouteNavigation & { rail?: Rail }) {
  const locale = { locale: lang }
  const lookup = (id: string | undefined, fallback = '') => coreValue(lang, id || '', fallback)

  return (
    <>
      <Link
        to="/$lang/guide/intro"
        params={{ lang: LANG_KEY[lang] }}
        title={m.ui_intro({}, locale)}
        aria-current={sectionId === 'intro' ? 'page' : undefined}
        onClick={() => switchPanel(null)}
        className={cn(
          'flex shrink-0 items-center gap-2.5 rounded-lg text-sm font-medium no-underline hover:bg-[#e8f0f8]',
          rail ? 'size-9 justify-center' : 'px-2.5 py-2',
          sectionId === 'intro' && 'bg-[var(--accent-sky-soft)] font-semibold text-[var(--accent-sky-deep)]',
        )}
      >
        <BookOpen size={18} aria-hidden="true" />
        <span className={rail ? 'sr-only' : undefined}>{m.ui_intro({}, locale)}</span>
      </Link>
      <hr className="my-1.5 w-full border-[var(--border-soft)]" />
      {rail ? (
        /* 52px desktop icon mini-rail */
        <div className="flex w-full flex-col items-center gap-1">
          {manifest.routes.map((r) => {
            const isCurrentRoute = r.id === route
            if (r.sections.length === 1) {
              return (
                <Link
                  key={r.id}
                  {...sectionLink(r.sections[0].sectionId, lang)}
                  title={lookup(r.labelId, r.label)}
                  aria-label={lookup(r.labelId, r.label)}
                  aria-current={isCurrentRoute ? 'page' : undefined}
                  className={cn(
                    'inline-flex h-9 w-9 items-center justify-center rounded-lg no-underline transition-colors',
                    isCurrentRoute
                      ? 'bg-[var(--accent-sky-soft)] text-[var(--accent-sky-deep)] shadow-[inset_0_0_0_1px_var(--accent-sky-border)]'
                      : 'text-[var(--ink-primary)] hover:bg-[#e8f0f8]',
                  )}
                  resetScroll={false}
                  onClick={() => switchPanel(null)}
                >
                  <RouteIcon routeId={r.id} size={19} />
                </Link>
              )
            }
            return (
              <Popover key={r.id} open={rail.open} onOpenChange={rail.onOpenChange}>
                <PopoverTrigger asChild>
                  <button
                    type="button"
                    title={lookup(r.labelId, r.label)}
                    aria-label={lookup(r.labelId, r.label)}
                    className={cn(
                      'rail-public-btn inline-flex h-9 w-9 cursor-pointer items-center justify-center rounded-lg border-0 transition-colors',
                      isCurrentRoute || rail.open
                        ? 'bg-[var(--accent-sky-soft)] text-[var(--accent-sky-deep)] shadow-[inset_0_0_0_1px_var(--accent-sky-border)]'
                        : 'bg-transparent text-[var(--ink-primary)] hover:bg-[#e8f0f8]',
                    )}
                  >
                    <RouteIcon routeId={r.id} size={19} />
                  </button>
                </PopoverTrigger>
                <PopoverContent
                  side="right"
                  align="start"
                  sideOffset={10}
                  collisionPadding={8}
                  onOpenAutoFocus={event => {
                    const firstDay = (event.currentTarget as HTMLElement).querySelector('a')
                    if (firstDay) {
                      event.preventDefault()
                      firstDay.focus({ preventScroll: true })
                    }
                  }}
                  className="rail-public-popover w-[200px]"
                  role="dialog"
                  aria-label={lookup(r.labelId, r.label)}
                >
                  <div className="mb-1.5 flex items-center justify-between px-2">
                    <span className="inline-flex items-center gap-1.5 text-xs font-semibold text-[var(--ink-primary)]">
                      <RouteIcon routeId="public" size={14} />
                      <span>{lookup(r.labelId, r.label)}</span>
                    </span>
                    <button
                      type="button"
                      aria-label={m.ui_close({}, locale)}
                      className="rounded p-0.5 text-muted-foreground hover:bg-muted"
                      onClick={() => rail.onOpenChange(false)}
                    >
                      <X size={13} aria-hidden="true" />
                    </button>
                  </div>
                  <div className="flex flex-col gap-0.5">
                    {r.sections.map((s) => {
                      const isCurrent = s.sectionId === sectionId
                      return (
                        <Link
                          key={s.sectionId}
                          {...sectionLink(s.sectionId, lang)}
                          className={cn(
                            'block rounded-md px-2.5 py-1.5 text-xs no-underline transition-colors',
                            isCurrent
                              ? 'bg-[var(--accent-sky-soft)] font-semibold text-[var(--accent-sky-deep)]'
                              : 'text-[var(--ink-secondary)] hover:bg-[#e8f0f8]',
                          )}
                          resetScroll={false}
                          onClick={() => switchPanel(null)}
                        >
                          {sectionTitle(lang, s.sectionId)}
                        </Link>
                      )
                    })}
                  </div>
                </PopoverContent>
              </Popover>
            )
          })}
        </div>
      ) : (
        /* Full route sidebar */
        <>
          {manifest.routes.map((r, index) => {
            if (r.sections.length === 1) {
              const isCurrent = r.sections[0].sectionId === sectionId
              return (
                <Fragment key={r.id}>
                  {(index === 1 || r.id === 'after-story') && (
                    <hr className="my-1.5 border-[var(--border-soft)]" />
                  )}
                  <Link
                    {...sectionLink(r.sections[0].sectionId, lang)}
                    title={lookup(r.labelId, r.label)}
                    aria-current={isCurrent ? 'page' : undefined}
                    className={cn(
                      'flex items-center gap-2.5 rounded-lg px-2.5 py-[7px] text-[0.86rem] no-underline transition-colors',
                      isCurrent
                        ? 'bg-[var(--accent-sky-soft)] font-semibold text-[var(--accent-sky-deep)] shadow-[inset_0_0_0_1px_var(--accent-sky-border)]'
                        : 'font-medium text-[var(--ink-primary)] hover:bg-[#e8f0f8]',
                    )}
                    resetScroll={false}
                    onClick={() => switchPanel(null)}
                  >
                    <RouteIcon routeId={r.id} size={18} className="shrink-0" />
                    <span className="min-w-0">{lookup(r.labelId, r.label)}</span>
                  </Link>
                </Fragment>
              )
            }
            return (
              <div key={r.id} className="flex flex-col">
                <h3 className="flex items-center gap-2.5 px-2.5 py-1.5 text-sm font-semibold">
                  <RouteIcon routeId={r.id} size={18} />
                  {lookup(r.labelId, r.label)}
                </h3>
                <div className="ml-[18px] flex flex-col gap-0.5 border-l border-[#d1dfec] pl-2.5">
                  {r.sections.map((s) => {
                    const isCurrent = s.sectionId === sectionId
                    return (
                      <Link
                        key={s.sectionId}
                        {...sectionLink(s.sectionId, lang)}
                        title={sectionTitle(lang, s.sectionId)}
                        aria-current={isCurrent ? 'page' : undefined}
                        className={cn(
                          'block w-full truncate rounded-md px-2.5 py-1.5 text-left text-[0.83rem] no-underline transition-colors',
                          isCurrent
                            ? 'bg-[var(--accent-sky-soft)] font-semibold text-[var(--accent-sky-deep)] shadow-[inset_0_0_0_1px_var(--accent-sky-border)]'
                            : 'text-[var(--ink-secondary)] hover:bg-[#e8f0f8]',
                        )}
                        resetScroll={false}
                        onClick={() => switchPanel(null)}
                      >
                        {sectionTitle(lang, s.sectionId)}
                      </Link>
                    )
                  })}
                </div>
              </div>
            )
          })}
        </>
      )}
    </>
  )
}
