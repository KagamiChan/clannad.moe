import { Separator } from '@/components/ui/separator'
import { Fragment, memo, useLayoutEffect, useRef } from 'react'
import { Link } from '@tanstack/react-router'
import { Bookmark, BookOpen, Menu, PanelLeftClose, PanelLeftOpen, X } from 'lucide-react'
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
  saveCounts?: ReadonlyMap<string, number>
  switchPanel: (next: Panel) => void
}

interface Rail {
  open: boolean
  onOpenChange: (open: boolean) => void
}

export function MobileRouteMenu({ menu, ...navigation }: RouteNavigation & { menu: boolean }) {
  const locale = { locale: navigation.lang }
  return (
    <Dialog open={menu} onOpenChange={(open) => navigation.switchPanel(open ? 'menu' : null)}>
      <DialogTrigger asChild>
        <Button variant="mast" size="sm" className="menu size-8 p-0" aria-label={m.ui_menu({}, locale)}>
          <Menu size={16} strokeWidth={2} aria-hidden="true" />
        </Button>
      </DialogTrigger>
      <DialogContent
        className="nav open inset-y-0 left-0 max-h-none w-[min(82vw,286px)] translate-x-0 translate-y-0 gap-0.5 overflow-y-auto rounded-none bg-[var(--bg-sidebar)] px-2.5 py-3.5 shadow-[8px_0_32px_rgba(23,38,53,0.22)]"
        aria-modal="true"
        aria-describedby={undefined}
        closeLabel={m.ui_routes_close({}, locale)}
        onOpenAutoFocus={(event) => {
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

export function RouteSidebar({
  rail,
  onToggle,
  ...navigation
}: RouteNavigation & {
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
    <aside
      ref={navRef}
      className={cn(
        'nav relative row-start-3 flex flex-col gap-0.5 overflow-x-hidden overflow-y-auto border-r border-[var(--border-soft)] bg-[var(--bg-sidebar)] py-3.5 guide-compact:hidden',
        collapsed ? 'items-center px-1.5' : 'px-2.5',
      )}
      aria-label={m.ui_routes({}, locale)}
    >
      <div className={cn('mb-1.5 flex items-center', collapsed ? 'justify-center' : 'justify-between px-2')}>
        {!collapsed && (
          <h2 className="m-0 text-[0.7rem] font-semibold tracking-[0.16em] uppercase text-[var(--ink-muted)]">
            {m.ui_routes({}, locale)}
          </h2>
        )}
        <Button
          variant="ghost"
          size="icon"
          className="sidebar-collapse-btn hidden h-7 w-7 p-0 text-muted-foreground hover:bg-[var(--accent-sky-soft)] hover:text-[var(--ink-primary)] guide-wide:inline-flex"
          aria-expanded={!collapsed}
          aria-label={collapsed ? m.ui_sidebar_expand({}, locale) : m.ui_sidebar_collapse({}, locale)}
          title={collapsed ? m.ui_sidebar_expand({}, locale) : m.ui_sidebar_collapse({}, locale)}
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

const navItem =
  'relative rounded-lg no-underline transition-colors focus-visible:outline-2 focus-visible:outline-offset-1 focus-visible:outline-ring'
const activeItem =
  'bg-[var(--accent-sky-soft)] font-semibold text-[var(--accent-sky-deep)] inset-ring inset-ring-[var(--accent-sky-border)]'
const idleItem = 'hover:bg-[var(--accent-sky-soft)]/75 hover:text-[var(--accent-sky-deep)]'

const RouteLinks = memo(function RouteLinks({
  saveCounts,
  lang,
  sectionId,
  route,
  switchPanel,
  rail,
}: RouteNavigation & { rail?: Rail }) {
  const locale = { locale: lang }
  function marker(section: string) {
    const count = saveCounts?.get(section)
    if (!count) return null
    const label = m.ui_save_count({ count }, locale)
    return (
      <span
        data-save-count={count}
        role="img"
        aria-label={label}
        title={label}
        className={cn(
          'absolute text-amber-700',
          rail && !section.includes('/') ? 'top-0 right-0' : 'top-1/2 right-1 -translate-y-1/2',
        )}
      >
        <Bookmark size={12} fill="currentColor" aria-hidden />
      </span>
    )
  }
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
          navItem,
          'flex shrink-0 items-center gap-2.5 text-sm font-medium',
          rail ? 'size-9 justify-center' : 'px-2.5 py-2',
          sectionId === 'intro' ? activeItem : idleItem,
        )}
      >
        <BookOpen size={18} aria-hidden="true" />
        <span className={rail ? 'sr-only' : undefined}>{m.ui_intro({}, locale)}</span>
      </Link>
      <Separator className="my-1.5" />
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
                    navItem,
                    'inline-flex h-9 w-9 items-center justify-center text-[var(--ink-primary)]',
                    isCurrentRoute ? activeItem : idleItem,
                  )}
                  resetScroll={false}
                  onClick={() => switchPanel(null)}
                >
                  <RouteIcon routeId={r.id} size={19} />
                  {marker(r.sections[0].sectionId)}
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
                      navItem,
                      'rail-public-btn inline-flex size-9 cursor-pointer items-center justify-center bg-transparent text-[var(--ink-primary)]',
                      isCurrentRoute || rail.open ? activeItem : idleItem,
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
                  onOpenAutoFocus={(event) => {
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
                      aria-label={m.ui_route_popover_close({ route: lookup(r.labelId, r.label) }, locale)}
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
                          aria-current={isCurrent ? 'page' : undefined}
                          className={cn(
                            navItem,
                            'block px-2.5 py-1.5 text-xs text-[var(--ink-secondary)]',
                            isCurrent ? activeItem : idleItem,
                          )}
                          resetScroll={false}
                          onClick={() => switchPanel(null)}
                        >
                          {sectionTitle(lang, s.sectionId)}
                          {marker(s.sectionId)}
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
                  {(index === 1 || r.id === 'after-story') && <Separator className="my-1.5" />}
                  <Link
                    {...sectionLink(r.sections[0].sectionId, lang)}
                    title={lookup(r.labelId, r.label)}
                    aria-current={isCurrent ? 'page' : undefined}
                    className={cn(
                      navItem,
                      'flex items-center gap-2.5 px-2.5 py-2 text-sm font-medium text-[var(--ink-primary)]',
                      isCurrent ? activeItem : idleItem,
                    )}
                    resetScroll={false}
                    onClick={() => switchPanel(null)}
                  >
                    <RouteIcon routeId={r.id} size={18} className="shrink-0" />
                    <span className={cn('min-w-0', saveCounts?.has(r.sections[0].sectionId) && 'pr-1.5')}>
                      {lookup(r.labelId, r.label)}
                    </span>
                    {marker(r.sections[0].sectionId)}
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
                <div className="ml-[18px] flex flex-col gap-0.5 border-l border-[var(--border-soft)] pl-2.5">
                  {r.sections.map((s) => {
                    const isCurrent = s.sectionId === sectionId
                    return (
                      <Link
                        key={s.sectionId}
                        {...sectionLink(s.sectionId, lang)}
                        title={sectionTitle(lang, s.sectionId)}
                        aria-current={isCurrent ? 'page' : undefined}
                        className={cn(
                          navItem,
                          'block w-full truncate px-2.5 py-1.5 text-left text-[0.83rem] text-[var(--ink-secondary)]',
                          isCurrent ? activeItem : idleItem,
                        )}
                        resetScroll={false}
                        onClick={() => switchPanel(null)}
                      >
                        {sectionTitle(lang, s.sectionId)}
                        {marker(s.sectionId)}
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
})
