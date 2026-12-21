import type { NodeIndexEntry } from '@clannad/core/types'
import { activeSavePointForMenu, activeSavePointsBySection } from './save-points'
import {
  createContext,
  type ComponentProps,
  type ReactNode,
  useCallback,
  useEffect,
  useLayoutEffect,
  useMemo,
  useRef,
  useState,
} from 'react'
import { useAtom, useAtomValue } from 'jotai'
import { ArrowLeft } from 'lucide-react'
import { useLocation, useHydrated, useNavigate, useRouter, useRouterState } from '@tanstack/react-router'
import { SideSheet } from '@/components/ui/sheet'
import { cn, isImeKey } from '@/lib/utils'
import { SiteFooter, SiteHeader, SkipLink } from './SiteShell'
import type { Section, GraphNode } from '@clannad/core/types'
import { cacheChapter } from './chapter-content'
import type { ChapterContent } from './chapter-types'
import type { Chart } from './chart'
import { NodeDetailPanel } from './node-detail-panel'
import { ChapterHeader } from './chapter-header'
import { GuideMasthead } from './guide-masthead'
import { MobileCompanionBar } from './mobile-companion-bar'
import { MobileRouteMenu, RouteSidebar } from './route-sidebar'
import { useMediaQuery } from './use-media-query'
import './style.css'
import { m, routeLabel, sectionTitle, type Lang } from './i18n'
import { languageFromPath } from '@clannad/core/language'
import { useAsyncResource } from './use-async-resource'
import { buildOptionAttribution } from '@clannad/core/option-events'
import { cachedLoad, loadNodeIndex, loadMenuTable, type SteamMenus } from './data'
import { getSteamAchievement, presentAchievement } from './steam-achievements'
import { eventMarks, routeOfSection, sectionLink } from './manifest'
import { visibleText, visibleBadge } from './visibility'
import { GuideCompanion } from './companion-tabs'
import { countOrbs } from '@clannad/core/save'
import { metNodeIds } from '@clannad/core/progress'
import {
  companionTabAtom,
  guidePanelAtom,
  type Panel,
  plannerHistoryAtom,
  plannerOverlayAtom,
  plannerReplayAtom,
  plannerTargetAtom,
  progressAtom,
  sidebarCollapsedAtom,
  saveHintsAtom,
  spoilerShieldAtom,
  ZOOM_MAX,
  ZOOM_MIN,
  zoomAtom,
  type CompanionTab,
} from './state'

type NodeIndex = Record<string, NodeIndexEntry>

const companionModules = new Map<string, Promise<typeof import('./companion-panel')>>()
const loadCompanion = (key: string) => cachedLoad(companionModules, key, () => import('./companion-panel'))

declare module '@tanstack/react-router' {
  interface HistoryState {
    guideCursor?: number
    guideStep?: string
    guideSelect?: boolean
  }
}

export const GuideChartContext = createContext<ComponentProps<typeof Chart> | null>(null)

// Planner edits can change reminder details without changing any visible markers.
function useStableMap<T extends number | boolean>(next: ReadonlyMap<string, T>) {
  const [previous, setPrevious] = useState(next)
  if (
    previous === next ||
    (previous.size === next.size && [...next].every(([key, value]) => previous.get(key) === value))
  )
    return previous
  setPrevious(next)
  return next
}

export function Guide({
  children,
  chapter,
  lang,
  section: data,
  pendingSectionId,
  node: focus = '',
  steamMenus,
  nodeIndex: nodeIndexData,
}: {
  children: ReactNode
  lang: Lang
  node?: string
  steamMenus?: SteamMenus | null
  nodeIndex?: NodeIndex | null
} & (
  | { chapter?: ChapterContent | null; section: Section; pendingSectionId?: never }
  | { chapter?: never; section?: never; pendingSectionId?: string }
)) {
  const navigate = useNavigate()
  const hydrated = useHydrated()
  const router = useRouter()
  const {
    __TSR_index: locationIndex,
    __TSR_key: locationKey,
    guideSelect,
    guideCursor,
  } = useLocation({ select: (location) => location.state })

  const [zoom, setZoomAtom] = useAtom(zoomAtom)
  const value = useAtomValue(progressAtom)
  const spoilerShield = useAtomValue(spoilerShieldAtom)
  const [sidebarCollapsed, setSidebarCollapsed] = useAtom(sidebarCollapsedAtom)
  const [companionTab, setCompanionTab] = useAtom(companionTabAtom)
  const replayTarget = useAtomValue(plannerReplayAtom)
  const target = useAtomValue(plannerTargetAtom)
  const [history, setHistory] = useAtom(plannerHistoryAtom)
  const overlay = useAtomValue(plannerOverlayAtom)

  const [searchOpen, setSearchOpen] = useState(false)
  const [panel, setPanel] = useAtom(guidePanelAtom)
  const [railPublicOpen, setRailPublicOpen] = useState(false)
  const isMediumDesktop = useMediaQuery('(min-width: 960px) and (max-width: 1120px)')
  const mobile = useMediaQuery('(max-width: 760px)')
  const [bottomSheet, setBottomSheet] = useState<HTMLElement | null>(null)
  const [suppressedStep, setSuppressedStep] = useState<{ id: string; index: number } | null>(null)
  const [mobileBarOpen, setMobileBarOpen] = useState(false)

  const menu = panel === 'menu'
  const companionOpen = panel === 'companion'
  const guideOpen = panel === 'help'
  const n = data?.nodes.find((node) => node.id === focus)
  const atStep = suppressedStep?.id === focus && suppressedStep.index === locationIndex
  const nodeDrawerOpen = !panel && !searchOpen && Boolean(n) && !atStep

  const menuResource = useAsyncResource(
    loadMenuTable,
    companionOpen || (nodeDrawerOpen && !steamMenus) ? lang : undefined,
  )
  const saveHints = useAtomValue(saveHintsAtom)
  const needsPlanner = Boolean(target) || companionOpen || saveHints
  const plannerResource = useAsyncResource(loadCompanion, needsPlanner ? 'companion' : undefined)
  const companion = plannerResource.value
  const indexResource = useAsyncResource(
    loadNodeIndex,
    (needsPlanner || nodeDrawerOpen) && !nodeIndexData ? lang : undefined,
  )
  const nodeIndex = useMemo(
    () => (nodeIndexData ? new Map(Object.entries(nodeIndexData)) : indexResource.value),
    [nodeIndexData, indexResource.value],
  )
  function retryPlanner() {
    if (plannerResource.failed) plannerResource.retry()
    if (indexResource.failed) indexResource.retry()
  }
  const attribution = useMemo(() => data && buildOptionAttribution(data, eventMarks), [data])
  const companionBody = useRef<HTMLDivElement>(null)
  useLayoutEffect(() => {
    companionBody.current?.scrollTo(0, 0)
  }, [companionTab, target, companion])

  // Repeating a jump to the current card does not change the URL.
  const [repeat, setRepeat] = useState<{ seq: number; key?: string; mode?: 'jump' | 'select' }>({ seq: 0 })
  const [locateSeq, setLocateSeq] = useState(0)

  const sectionId = data?.sectionId ?? pendingSectionId ?? 'intro'
  // Observe resolved visits so router links, search and planner steps share the same stack.
  const [visits, setVisits] = useState<{ entries: { sectionId: string; nodeId: string }[]; cursor: number }>(() =>
    n ? { entries: [{ sectionId, nodeId: focus }], cursor: 0 } : { entries: [], cursor: -1 },
  )
  const { entries, cursor } = visits
  const current = entries[cursor]
  if (n && (current?.sectionId !== sectionId || current.nodeId !== focus)) {
    const replay = guideCursor === undefined ? undefined : entries[guideCursor]
    if (guideCursor !== undefined && replay?.sectionId === sectionId && replay.nodeId === focus) {
      setVisits({ entries, cursor: guideCursor })
    } else {
      setVisits({ entries: [...entries.slice(0, cursor + 1), { sectionId, nodeId: focus }], cursor: cursor + 1 })
    }
  }

  function historyAction(index: number) {
    const entry = entries[index]
    if (!entry) return undefined
    return () => {
      setSuppressedStep(null)
      void navigate({
        ...sectionLink(entry.sectionId, lang),
        search: { node: entry.nodeId },
        state: { guideCursor: index },
        resetScroll: false,
      })
    }
  }

  useEffect(() => {
    if (data && chapter) cacheChapter(data, chapter)
  }, [data, chapter])
  const changingChapter = useRouterState({
    select: (state) =>
      state.status === 'pending' &&
      state.location.pathname !== state.resolvedLocation?.pathname &&
      /^\/[^/]+\/guide\//.test(state.location.pathname),
  })

  const plan = useMemo(
    () => (target ? companion?.domain.buildActivePlan(target, value, history, replayTarget === target) : undefined),
    [companion, target, value, history, replayTarget],
  )
  const savePoints = useMemo(
    () =>
      saveHints && nodeIndex
        ? companion?.domain.savePointsForGuide(
            new Set(value),
            nodeIndex,
            lang,
            spoilerShield,
            target ? { plan, full: !history.start } : { school: history.school },
          )
        : undefined,
    [saveHints, companion, value, nodeIndex, lang, spoilerShield, history, plan, target],
  )
  const saveCounts = useStableMap(useMemo(() => activeSavePointsBySection(savePoints), [savePoints]))
  const saveBadges = useStableMap(
    useMemo(() => {
      const badges = new Map<string, boolean>()
      if (savePoints)
        for (const { id } of data?.nodes ?? []) {
          if (savePoints.has(id)) badges.set(id, true)
        }
      return badges
    }, [data, savePoints]),
  )

  const switchPanel = useCallback(
    (next: Panel) => {
      setSearchOpen(false)
      setRailPublicOpen(false)
      if (next === 'companion') setMobileBarOpen(false)
      if (next === null) {
        setMobileBarOpen(false)
      }
      setPanel(next)
    },
    [setMobileBarOpen, setPanel],
  )

  const jumpToNode = useCallback(
    (section: string, id: string, mode: 'jump' | 'select' = 'jump', replace = false) => {
      setSuppressedStep(null)
      switchPanel(null)
      if (section === 'guide') {
        setPanel('help')
        return
      }
      if (section === sectionId && id === focus) {
        setRepeat((previous) => ({ seq: previous.seq + 1, key: locationKey, mode }))
        if (!replace) return
      }
      void navigate({
        ...sectionLink(section, lang),
        search: { node: id || undefined },
        hash: '',
        replace,
        state: { guideSelect: mode === 'select' },
        resetScroll: false,
      })
    },
    [focus, lang, locationKey, navigate, sectionId, setPanel, setSuppressedStep, switchPanel],
  )

  const hash = useRouterState({ select: (state) => (state.status === 'idle' ? state.location.hash : '') })
  useEffect(() => {
    if (data && hash && hash !== 'main') jumpToNode(data.sectionId, hash, 'jump', true)
  }, [data, hash, jumpToNode])

  useEffect(
    () =>
      router.history.subscribe(({ action, location }) => {
        if (action.type === 'REPLACE') return
        // Switching languages keeps the current panel open in the new locale.
        if (action.type === 'PUSH' && languageFromPath(location.pathname) !== lang) return
        const { guideStep, __TSR_index: index } = location.state
        if (action.type === 'PUSH' && guideStep) {
          setSuppressedStep({ id: guideStep, index })
          if (mobile) {
            setPanel(null)
            setMobileBarOpen(true)
          }
        } else {
          switchPanel(null)
        }
      }),
    [lang, mobile, router, setPanel, switchPanel],
  )

  useEffect(
    () => () => {
      setPanel((old) => (old === 'reading' ? null : old))
    },
    [sectionId, setPanel],
  )

  const openCompanion = useCallback(
    (tab?: CompanionTab) => {
      if (tab) setCompanionTab(tab)
      if (companionOpen && tab && tab === companionTab) {
        companionBody.current?.scrollTo(0, 0)
        return
      }
      if (companionOpen && !tab) {
        switchPanel(null)
        return
      }
      switchPanel('companion')
    },
    [companionOpen, companionTab, setCompanionTab, switchPanel],
  )

  const setZoom = useCallback(
    (next: number) => {
      const clamped = Math.min(ZOOM_MAX, Math.max(ZOOM_MIN, Math.round(next * 100) / 100))
      setZoomAtom(clamped)
    },
    [setZoomAtom],
  )

  const hidden = m.ui_spoiler_hidden({}, { locale: lang })
  const localizedBadge = useCallback(
    (badge: GraphNode['routeBadges'][number]) => visibleBadge(badge, spoilerShield, hidden),
    [spoilerShield, hidden],
  )
  const localizedText = useCallback(
    (node: GraphNode) => visibleText(node, spoilerShield, hidden),
    [spoilerShield, hidden],
  )

  function jumpToStep(section: string, id: string) {
    void navigate({
      ...sectionLink(section, lang),
      search: { node: id },
      state: { guideStep: id },
      resetScroll: false,
    })
  }

  function navigateNode(nodeId: string) {
    const dest = nodeIndex?.get(nodeId)
    jumpToNode(dest?.sectionId ?? sectionId, nodeId)
  }

  const readingOpener = useRef<string | null>(null)
  useLayoutEffect(() => {
    if (readingOpener.current !== focus) readingOpener.current = null
  }, [focus, sectionId])
  const pendingReadingFocus = useRef<string | null>(null)
  useLayoutEffect(() => {
    if (panel !== 'reading' || !pendingReadingFocus.current) return
    const link = document.getElementById(pendingReadingFocus.current)?.querySelector<HTMLAnchorElement>('a[data-chart]')
    pendingReadingFocus.current = null
    link?.focus()
  }, [panel])

  const close = useCallback(() => {
    if (panel) {
      if (panel === 'reading')
        document.querySelector<HTMLElement>('.chapter-reading summary')?.focus({ preventScroll: true })
      switchPanel(null)
    } else if (focus) {
      setSuppressedStep(null)
      const returnToReading = readingOpener.current === focus
      readingOpener.current = null
      void navigate({ ...sectionLink(sectionId, lang), search: {}, resetScroll: false }).then(() => {
        if (returnToReading) {
          pendingReadingFocus.current = focus
          switchPanel('reading')
        }
      })
    }
  }, [panel, switchPanel, focus, sectionId, lang, navigate, setSuppressedStep])

  useEffect(() => {
    const key = (e: globalThis.KeyboardEvent) => {
      if (isImeKey(e) || e.defaultPrevented || searchOpen || guideOpen) return
      if (
        sectionId === 'intro' &&
        !panel &&
        !nodeDrawerOpen &&
        !railPublicOpen &&
        !e.metaKey &&
        !e.ctrlKey &&
        !e.altKey &&
        ['PageDown', 'PageUp', 'Home', 'End'].includes(e.key)
      ) {
        const intro = document.querySelector<HTMLElement>('.guide-intro')
        if (intro && (e.target === document.body || e.target === intro)) {
          e.preventDefault()
          if (e.key === 'Home' || e.key === 'End') intro.scrollTo(0, e.key === 'Home' ? 0 : intro.scrollHeight)
          else intro.scrollBy(0, intro.clientHeight * (e.key === 'PageDown' ? 0.9 : -0.9))
        }
      }
      const editing =
        e.target instanceof HTMLElement && (e.target.isContentEditable || e.target.matches('input, textarea, select'))
      const slash = e.key === '/' && !editing && !e.metaKey && !e.ctrlKey && !e.altKey
      if (slash || ((e.metaKey || e.ctrlKey) && !e.altKey && e.key.toLowerCase() === 'k')) {
        e.preventDefault()
        setRailPublicOpen(false)
        setSearchOpen(true)
      }
      if (e.key === 'Escape') {
        if (e.target instanceof HTMLSelectElement && CSS.supports('selector(:open)') && e.target.matches(':open'))
          return
        if (!menu && !railPublicOpen && (panel || nodeDrawerOpen)) close()
      }
    }
    window.addEventListener('keydown', key)
    return () => window.removeEventListener('keydown', key)
  }, [sectionId, searchOpen, close, guideOpen, panel, nodeDrawerOpen, menu, railPublicOpen])

  const met = useMemo(() => metNodeIds(data?.nodes ?? [], value), [data, value])
  const orbCount = countOrbs(value)
  const branch = routeOfSection(sectionId)

  const isSingleSectionRoute = Boolean(branch && branch.sections.length === 1)
  const localizedRouteName = branch ? routeLabel(lang, branch.id) : ''
  const title = data?.title ?? (pendingSectionId ? sectionTitle(lang, pendingSectionId) : undefined)
  const chapterHeading = isSingleSectionRoute ? localizedRouteName : title
  const chapterEyebrow = isSingleSectionRoute ? title : localizedRouteName

  const locale = { locale: lang }

  const hasRightDrawer = companionOpen || nodeDrawerOpen
  const effectiveSidebarCollapsed = hydrated && (sidebarCollapsed || (isMediumDesktop && hasRightDrawer))

  const wide = useMediaQuery('(min-width: 960px)')
  useEffect(() => {
    if (wide) setPanel((old) => (old === 'menu' ? null : old))
    else setRailPublicOpen(false)
  }, [wide, setPanel])

  function toggleSidebar() {
    setRailPublicOpen(false)
    setSidebarCollapsed(!effectiveSidebarCollapsed)
    if (effectiveSidebarCollapsed && isMediumDesktop && hasRightDrawer) {
      switchPanel(null)
      if (focus) void navigate({ ...sectionLink(sectionId, lang), search: {}, resetScroll: false })
    }
  }

  const activeTargetTitle = useMemo(() => {
    if (!target) return ''
    const achievement = getSteamAchievement(target)
    if (achievement) return presentAchievement(achievement, lang, spoilerShield, value).title
    const raw = nodeIndex?.get(target) ?? data?.nodes.find((node) => node.id === target)
    if (!raw) return ''
    return visibleText(raw, spoilerShield, hidden)
  }, [target, nodeIndex, data?.nodes, lang, spoilerShield, value, hidden])

  const navigation = { lang, sectionId, saveCounts, route: branch?.id, switchPanel }
  const chartOverlay = overlay ? plan?.overlay : undefined
  const hasOverlay = Boolean(target && chartOverlay)
  const rail = useMemo(
    () => (effectiveSidebarCollapsed ? { open: railPublicOpen, onOpenChange: setRailPublicOpen } : undefined),
    [effectiveSidebarCollapsed, railPublicOpen],
  )
  const chart = useMemo<ComponentProps<typeof Chart> | null>(
    () =>
      data && attribution
        ? {
            data,
            attribution,
            saveBadges,
            focus,
            focusSeq: repeat.seq,
            locateSeq,
            bottomSheet,
            mode: repeat.mode && repeat.key === locationKey ? repeat.mode : guideSelect ? 'select' : 'jump',
            zoom,
            onZoomChange: setZoom,
            onSelect: (node) => jumpToNode(sectionId, node.id, 'select'),
            visited: value,
            met,
            onJump: (ref) => jumpToNode(ref.sectionId, ref.nodeId),
            badgeLabel: localizedBadge,
            textOf: localizedText,
            lang,
            overlay: chartOverlay,
          }
        : null,
    [
      data,
      attribution,
      saveBadges,
      focus,
      repeat,
      locateSeq,
      bottomSheet,
      locationKey,
      guideSelect,
      zoom,
      setZoom,
      jumpToNode,
      sectionId,
      value,
      met,
      localizedBadge,
      localizedText,
      lang,
      chartOverlay,
    ],
  )

  return (
    <div
      className={cn(
        'app grid h-dvh overflow-hidden grid-rows-[auto_44px_minmax(0,1fr)] guide-wide:grid-rows-[auto_44px_minmax(0,1fr)_auto] guide-compact:grid-cols-[minmax(0,1fr)_auto]',
        effectiveSidebarCollapsed ? 'grid-cols-[52px_minmax(0,1fr)_auto]' : 'grid-cols-[272px_minmax(0,1fr)_auto]',
      )}
      data-sidebar-collapsed={effectiveSidebarCollapsed ? 'true' : 'false'}
    >
      <SkipLink lang={lang} />
      <SiteHeader lang={lang} menu={<MobileRouteMenu {...navigation} menu={menu} />} />
      <GuideMasthead
        lang={lang}
        panel={panel}
        switchPanel={switchPanel}
        searchOpen={searchOpen}
        onSearchChange={(open) => {
          setRailPublicOpen(false)
          setSearchOpen(open)
        }}
        jumpToNode={jumpToNode}
        orbCount={orbCount}
        hasOverlay={hasOverlay}
        openCompanion={() => openCompanion()}
      />
      {!menu && <RouteSidebar {...navigation} rail={rail} onToggle={toggleSidebar} />}

      <main
        className={cn(
          'book row-start-3 flex min-h-0 min-w-0 flex-col [&_.chart-shell]:transition-opacity [&_.chart-shell]:duration-150 motion-reduce:[&_.chart-shell]:transition-none',
          changingChapter && '[&_.chart-shell]:opacity-60',
        )}
        id="main"
      >
        <ChapterHeader
          heading={chapterHeading ?? m.ui_intro({}, locale)}
          eyebrow={chapterEyebrow}
          route={branch?.id}
          lang={lang}
          sectionId={sectionId}
          chapter={data ? (chapter ?? null) : undefined}
          switchPanel={switchPanel}
          jumpToNode={(section, id) => {
            readingOpener.current = id
            jumpToNode(section, id)
          }}
          overlayTitle={hasOverlay ? activeTargetTitle : undefined}
          onShowPlan={() => openCompanion('plan')}
        />
        <GuideChartContext.Provider value={chart}>{children}</GuideChartContext.Provider>
      </main>

      {mobileBarOpen && atStep && !panel && !nodeDrawerOpen && target && (
        <MobileCompanionBar
          lang={lang}
          title={activeTargetTitle}
          onExpand={() => openCompanion('plan')}
          onClose={() => setMobileBarOpen(false)}
        />
      )}

      {companionOpen && (
        <SideSheet
          key="companion"
          className="guide-desktop:max-w-[340px]"
          bodyRef={companionBody}
          flush
          label={m.ui_companion_title({}, locale)}
          closeLabel={m.ui_close({}, locale)}
          ref={mobile ? setBottomSheet : undefined}
          onClose={close}
        >
          <GuideCompanion
            lang={lang}
            companion={companion}
            savePoints={savePoints}
            retry={plannerResource.failed || indexResource.failed ? retryPlanner : undefined}
            focus={focus || data?.nodes.find((node) => node.dateRole === 'entry')?.id || ''}
            plan={plan}
            onJumpStep={jumpToStep}
            nodeIndex={nodeIndex}
            steamMenus={menuResource.value ?? steamMenus ?? undefined}
          />
        </SideSheet>
      )}

      {/* Node Details Drawer (with back-strip to My Guide whenever a target is active) */}
      {nodeDrawerOpen && data && attribution && n && (
        <SideSheet
          key={focus}
          fallbackFocus={`[data-node="${focus}"] .node-main`}
          locateAction={{ label: m.ui_detail_locate({}, locale), onLocate: () => setLocateSeq((seq) => seq + 1) }}
          historyNav={{
            backLabel: m.ui_detail_back({}, locale),
            forwardLabel: m.ui_detail_forward({}, locale),
            onBack: historyAction(cursor - 1),
            onForward: historyAction(cursor + 1),
          }}
          label={m.ui_drawer_label({}, locale)}
          closeLabel={m.ui_close({}, locale)}
          ref={mobile ? setBottomSheet : undefined}
          onClose={close}
        >
          {target && (
            <button
              type="button"
              className="back-to-companion mb-3 flex w-full items-center gap-1.5 rounded-lg border border-[var(--accent-sky-border)] bg-[var(--accent-sky-soft)]/80 px-2.5 py-1.5 text-left text-xs font-semibold text-[var(--accent-sky-deep)] transition-colors hover:bg-[var(--accent-sky-soft)]"
              onClick={() => openCompanion('plan')}
            >
              <ArrowLeft size={13} strokeWidth={2.2} className="shrink-0" aria-hidden="true" />
              <span className="min-w-0 [overflow-wrap:anywhere]">
                {m.ui_companion_back_to_plan({ target: activeTargetTitle }, locale)}
              </span>
            </button>
          )}
          <NodeDetailPanel
            attribution={attribution}
            data={data}
            chapterHeading={chapterHeading ?? data.title}
            node={n}
            savePoint={
              activeSavePointForMenu(savePoints, n.id) ?? savePoints?.returns.find((entry) => entry.menu === n.id)
            }
            lang={lang}
            nodeIndex={nodeIndex}
            steamMenus={steamMenus ?? menuResource.value}
            steamMenusLoading={!steamMenus && !menuResource.value && !menuResource.failed}
            steamMenusFailed={menuResource.failed || indexResource.failed}
            spoilerShield={spoilerShield}
            jumpToNode={jumpToNode}
            navigateNode={navigateNode}
            planFromHere={
              target && companion?.domain.canContinue(n.id, target, history, plan)
                ? () => {
                    setHistory({ start: n.id, school: history.school })
                    openCompanion('plan')
                  }
                : undefined
            }
          />
        </SideSheet>
      )}

      <SiteFooter lang={lang} variant="compact" className="hidden guide-wide:flex" />
    </div>
  )
}
