import type { NodeIndexEntry } from '@clannad/core/types'
import type { SaveBadge } from './card-slots'
import { resolveSavePointForMenu, activeSavePointsBySection } from './save-points'
import {
  Activity,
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
import { useLocation, useHydrated, useNavigate, useRouter, useRouterState } from '@tanstack/react-router'
import { SideSheet, SideSheetBodyRefContext } from '@/components/ui/sheet'
import { cn, isImeKey } from '@/lib/utils'
import { SiteFooter, SiteHeader, SkipLink } from './SiteShell'
import type { Section } from '@clannad/core/types'
import { cacheChapter } from './chapter-content'
import type { ChapterContent } from './chapter-types'
import type { Chart, ChartView } from './chart'
import { ReferenceOverlay } from './comment-body'
import { NodeDetailPanel } from './node-detail-panel'
import { plannerState } from './node-schema'
import { displayKinds } from './presentation'
import { ChapterHeader } from './chapter-header'
import { GuideMasthead } from './guide-masthead'
import { MobileRouteMenu, RouteSidebar, SidebarToggle } from './route-sidebar'
import { useMediaQuery } from './use-media-query'
import './style.css'
import { m, routeLabel, sectionTitle, type Lang } from './i18n'
import { languageFromPath } from '@clannad/core/language'
import { useAsyncResource } from './use-async-resource'
import { buildOptionAttribution } from '@clannad/core/option-events'
import { cachedLoad, loadNodeIndex, loadMenuTable, type SteamMenus } from './data'
import { getSteamAchievement, steamAchievementTitle } from './steam-achievements'
import { eventMarks, routeOfSection, sectionLink } from './manifest'
import type { OrbPreview } from './companion-model'
import { GuideCompanion, type CompanionBundle } from './companion-tabs'
import { loadPlannerDomain } from './planner-domain'
import { countOrbs } from '@clannad/core/save'
import { metNodeIds } from '@clannad/core/progress'
import {
  companionOpenAtom,
  companionTabAtom,
  guidePanelAtom,
  type Panel,
  plannerHistoryAtom,
  plannerOverlayAtom,
  plannerReplayAtom,
  plannerTargetAtom,
  readingBookmarkAtom,
  progressAtom,
  sidebarCollapsedAtom,
  saveHintsAtom,
  ZOOM_MAX,
  ZOOM_MIN,
  zoomAtom,
  type CompanionTab,
} from './state'

type NodeIndex = Record<string, NodeIndexEntry>

const companionModules = new Map<string, Promise<CompanionBundle>>()
const loadCompanion = (key: string) =>
  cachedLoad(companionModules, key, async () => {
    const [{ PlannerTab }, domain] = await Promise.all([import('./companion-panel'), loadPlannerDomain()])
    return { PlannerTab, domain }
  })

declare module '@tanstack/react-router' {
  interface HistoryState {
    guideCursor?: number
    guideStep?: string
    guideSelect?: ChartView
    guidePreview?: OrbPreview | true
  }
}

export const GuideChartContext = createContext<ComponentProps<typeof Chart> | null>(null)

// Planner edits can change reminder details without changing any visible markers.
function useStableMap<T extends number | SaveBadge>(next: ReadonlyMap<string, T>) {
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
  const pathname = useLocation({ select: (location) => location.pathname })
  const {
    __TSR_index: locationIndex,
    __TSR_key: locationKey,
    guideSelect,
    guideCursor,
  } = useLocation({ select: (location) => location.state })

  const [zoom, setZoomAtom] = useAtom(zoomAtom)
  const value = useAtomValue(progressAtom)
  const [sidebarCollapsed, setSidebarCollapsed] = useAtom(sidebarCollapsedAtom)
  const [companionTab, setCompanionTab] = useAtom(companionTabAtom)
  const [replayTarget, setReplayTarget] = useAtom(plannerReplayAtom)
  const [target, setTarget] = useAtom(plannerTargetAtom)
  const [history, setHistory] = useAtom(plannerHistoryAtom)
  const [overlay, setOverlay] = useAtom(plannerOverlayAtom)
  const [bookmark, setBookmark] = useAtom(readingBookmarkAtom)

  const [searchOpen, setSearchOpen] = useState(false)
  const [panel, setPanel] = useAtom(guidePanelAtom)
  const [railPublicOpen, setRailPublicOpen] = useState(false)
  const compact = useMediaQuery('(width < 960px)')
  const wide = !compact
  const tablet = useMediaQuery('(960px <= width < 1280px)')
  const effectiveSidebarCollapsed = hydrated && sidebarCollapsed
  const inlineDetail = tablet && !effectiveSidebarCollapsed
  const [sheet, setSheet] = useState<HTMLElement | null>(null)
  const [readingNode, setReadingNode] = useState<string>()
  const [suppressedStep, setSuppressedStep] = useState<{ id: string; index: number } | null>(null)

  const menu = panel === 'menu'
  const [companionOpen, setCompanionOpen] = useAtom(companionOpenAtom)
  const [showPlanFirst, setShowPlanFirst] = useState(false)
  const guideOpen = panel === 'help'
  const n = data?.nodes.find((node) => node.id === focus)
  const atStep = suppressedStep?.id === focus && suppressedStep.index === locationIndex
  const nodeDrawerOpen = !panel && !searchOpen && Boolean(n) && !atStep && !(compact && companionOpen && showPlanFirst)
  const companionVisible =
    companionOpen && !menu && !(wide && effectiveSidebarCollapsed) && !((compact || inlineDetail) && nodeDrawerOpen)
  // Keep the loaded planner and the compact sheet's local state between visits.
  const [visitedGuide, setVisitedGuide] = useState(false)
  if (companionOpen && !visitedGuide) setVisitedGuide(true)

  const menuResource = useAsyncResource(
    loadMenuTable,
    visitedGuide || (nodeDrawerOpen && !steamMenus) ? lang : undefined,
  )
  const saveHints = useAtomValue(saveHintsAtom)
  const needsPlanner = Boolean(target) || visitedGuide || saveHints
  const plannerResource = useAsyncResource(loadCompanion, needsPlanner ? 'companion' : undefined)
  const companion = plannerResource.value
  const hasNodeIndexForFocus = Boolean(nodeIndexData && focus && focus in nodeIndexData)
  const indexResource = useAsyncResource(
    loadNodeIndex,
    needsPlanner || (nodeDrawerOpen && !hasNodeIndexForFocus) ? lang : undefined,
  )
  const fullNodeIndex = indexResource.value
  const sliceNodeIndex = useMemo(
    () => (nodeIndexData ? new Map(Object.entries(nodeIndexData)) : undefined),
    [nodeIndexData],
  )
  const nodeIndex = fullNodeIndex ?? sliceNodeIndex
  function retryPlanner() {
    if (plannerResource.failed) plannerResource.retry()
    if (indexResource.failed) indexResource.retry()
  }
  const attribution = useMemo(() => data && buildOptionAttribution(data, eventMarks), [data])
  const kindById = useMemo(() => data && displayKinds(data), [data])
  const companionBody = useRef<HTMLDivElement>(null)
  const readView = useRef<() => ChartView>(null)
  const [previewVisit, setPreviewVisit] = useState<{
    from?: string
    to?: string
    preview?: OrbPreview
    view?: ChartView
  }>()
  const returning = previewVisit && previewVisit.from === locationKey ? previewVisit : undefined
  useLayoutEffect(() => {
    companionBody.current?.scrollTo(0, 0)
  }, [companionTab, target])

  useLayoutEffect(() => {
    if (returning?.preview)
      companionBody.current
        ?.querySelector<HTMLElement>('[data-preview-target][aria-expanded=true]')
        ?.focus({ preventScroll: true })
  }, [returning])

  // Repeating a jump to the current card does not change the URL.
  const [repeat, setRepeat] = useState<{ seq: number; key?: string; mode?: 'jump' | 'select' }>({ seq: 0 })
  const [locateSeq, setLocateSeq] = useState(0)
  const [targetSelectSeq, setTargetSelectSeq] = useState(0)

  const sectionId = data?.sectionId ?? pendingSectionId ?? 'intro'
  // Observe resolved visits so router links, search and planner steps share the same stack.
  const [visits, setVisits] = useState<{
    entries: { sectionId: string; nodeId: string; view?: ChartView }[]
    cursor: number
  }>(() =>
    n ? { entries: [{ sectionId, nodeId: focus, view: guideSelect }], cursor: 0 } : { entries: [], cursor: -1 },
  )
  const { entries, cursor } = visits
  const current = entries[cursor]
  if (n && (current?.sectionId !== sectionId || current.nodeId !== focus)) {
    const replay = guideCursor === undefined ? undefined : entries[guideCursor]
    if (guideCursor !== undefined && replay?.sectionId === sectionId && replay.nodeId === focus) {
      setVisits({ entries, cursor: guideCursor })
    } else {
      setVisits({
        entries: [...entries.slice(0, cursor + 1), { sectionId, nodeId: focus, view: guideSelect }],
        cursor: cursor + 1,
      })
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
        state: { guideCursor: index, guideSelect: entry.view },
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

  const replay = Boolean(target) && replayTarget === target
  const plan = useMemo(
    () => (target ? companion?.domain.buildActivePlan(target, value, history, replay) : undefined),
    [companion, target, value, history, replay],
  )
  const savePoints = useMemo(
    () =>
      saveHints && fullNodeIndex
        ? companion?.domain.savePointsForGuide(
            new Set(value),
            fullNodeIndex,
            lang,
            plan ? { plan, full: !history.start, replay, current: history.current } : { school: history.school },
          )
        : undefined,
    [saveHints, companion, value, fullNodeIndex, lang, history, plan, replay],
  )
  const saveCounts = useStableMap(useMemo(() => activeSavePointsBySection(savePoints), [savePoints]))
  const saveBadges = useStableMap(
    useMemo(() => {
      const badges = new Map<string, SaveBadge>()
      if (savePoints)
        for (const { id } of data?.nodes ?? []) {
          const point = resolveSavePointForMenu(savePoints, id)
          if (point) badges.set(id, point.kind === 'return' ? 'return' : 'save')
        }
      return badges
    }, [data, savePoints]),
  )

  const switchPanel = useCallback(
    (next: Panel) => {
      setSearchOpen(false)
      setRailPublicOpen(false)
      setPanel(next)
    },
    [setPanel],
  )

  const jumpToNode = useCallback(
    (section: string, id: string, view?: ChartView, replace = false) => {
      setSuppressedStep(null)
      setShowPlanFirst(false)
      switchPanel(null)
      if (section === 'guide') {
        setPanel('help')
        return
      }
      if (section === sectionId && id === focus) {
        setRepeat((previous) => ({ seq: previous.seq + 1, key: locationKey, mode: view ? 'select' : 'jump' }))
        if (!replace) return
      }
      void navigate({
        ...sectionLink(section, lang),
        search: { node: id || undefined },
        hash: '',
        replace,
        state: { guideSelect: view },
        resetScroll: false,
      })
    },
    [focus, lang, locationKey, navigate, sectionId, setPanel, setSuppressedStep, switchPanel],
  )

  const hash = useRouterState({ select: (state) => (state.status === 'idle' ? state.location.hash : '') })
  useEffect(() => {
    if (data && hash && hash !== 'main') jumpToNode(data.sectionId, hash, undefined, true)
  }, [data, hash, jumpToNode])

  const navStateRef = useRef({
    focus,
    lang,
    compact,
    pathname,
    companionOpen,
    locationKey,
    previewVisit,
    switchPanel,
    setCompanionOpen,
  })
  navStateRef.current = {
    focus,
    lang,
    compact,
    pathname,
    companionOpen,
    locationKey,
    previewVisit,
    switchPanel,
    setCompanionOpen,
  }

  useEffect(() => {
    const applyPush = (targetPathname: string, searchStr: string, state: typeof router.history.location.state) => {
      const current = navStateRef.current
      // Switching languages keeps the current panel open in the new locale.
      if (languageFromPath(targetPathname) !== current.lang) return
      const { guideStep, guideSelect: select, __TSR_index: index, __TSR_key: key } = state
      const targetNode = new URLSearchParams(searchStr).get('node')
      if (current.focus && targetPathname === current.pathname && targetNode === current.focus && !select) {
        setRepeat((previous) => ({ seq: previous.seq + 1, key, mode: 'jump' }))
      }
      if (state.guidePreview && current.companionOpen) {
        setPreviewVisit({
          from: current.locationKey,
          to: key,
          view: readView.current?.(),
          preview: state.guidePreview === true ? undefined : state.guidePreview,
        })
      } else if (current.companionOpen) setPreviewVisit(undefined)
      setShowPlanFirst(false)
      if (current.compact && !state.guidePreview && (guideStep || targetNode || targetPathname !== current.pathname))
        current.setCompanionOpen(false)
      if (guideStep) {
        setSuppressedStep({ id: guideStep, index })
      } else {
        current.switchPanel(null)
      }
    }

    const unsubscribeHistory = router.history.subscribe(({ action, location }) => {
      if (action.type === 'REPLACE') return
      const current = navStateRef.current
      if (action.type === 'PUSH') {
        applyPush(location.pathname, location.search, location.state)
      } else {
        const restoring = !!current.previewVisit && current.previewVisit.from === location.state.__TSR_key
        setShowPlanFirst(restoring)
        if (restoring) current.setCompanionOpen(true)
        else if (current.compact) current.setCompanionOpen(false)
        current.switchPanel(null)
      }
    })

    // TanStack Router skips history.push when href and user state are unchanged, calling
    // load() directly instead. Observe same-entry navigations so repeating the active
    // planner step link still re-centers the chart and dismisses the mobile sheet.
    const unsubscribeSameLocation = router.subscribe(
      'onBeforeNavigate',
      ({ fromLocation, toLocation, hrefChanged }) => {
        if (hrefChanged || !fromLocation || fromLocation.state.__TSR_key !== toLocation.state.__TSR_key) return
        applyPush(toLocation.pathname, toLocation.searchStr, toLocation.state)
      },
    )

    return () => {
      unsubscribeHistory()
      unsubscribeSameLocation()
    }
  }, [router])

  useEffect(
    () => () => {
      setPanel((old) => (old === 'reading' ? null : old))
    },
    [sectionId, setPanel],
  )

  function closeCompanion() {
    setPreviewVisit(undefined)
    setCompanionOpen(false)
    setShowPlanFirst(false)
  }

  function openCompanion(tab?: CompanionTab) {
    if (companionVisible && !tab) return closeCompanion()
    if (wide) setSidebarCollapsed(false)
    if (tablet && nodeDrawerOpen && n) setSuppressedStep({ id: n.id, index: locationIndex })
    if (tab) setCompanionTab(tab)
    if (companionVisible && tab === companionTab) companionBody.current?.scrollTo(0, 0)
    switchPanel(null)
    setShowPlanFirst(true)
    setCompanionOpen(true)
  }

  function openAchievement(achievementId: string) {
    setTargetSelectSeq((seq) => seq + 1)
    if (achievementId !== target) {
      setHistory((old) => ({ school: old.school, start: undefined }))
      const next = getSteamAchievement(achievementId)
      setReplayTarget('')
      setTarget(achievementId)
      if (achievementId) setOverlay(!next || next.kind === 'target')
    }
    openCompanion('plan')
  }

  const setZoom = useCallback(
    (next: number) => {
      const clamped = Math.min(ZOOM_MAX, Math.max(ZOOM_MIN, Math.round(next * 100) / 100))
      setZoomAtom(clamped)
    },
    [setZoomAtom],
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
    } else if (compact && previewVisit && previewVisit.to === locationKey) {
      router.history.back()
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
  }, [
    compact,
    previewVisit,
    locationKey,
    router,
    panel,
    switchPanel,
    focus,
    sectionId,
    lang,
    navigate,
    setSuppressedStep,
  ])

  useEffect(() => {
    const key = (e: globalThis.KeyboardEvent) => {
      if (isImeKey(e) || e.defaultPrevented || searchOpen || guideOpen) return
      if (
        sectionId === 'intro' &&
        !panel &&
        !companionOpen &&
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
      if (e.key === 'Escape' && panel === 'reading') {
        if (e.target instanceof HTMLSelectElement && CSS.supports('selector(:open)') && e.target.matches(':open'))
          return
        if (!railPublicOpen) close()
      }
    }
    window.addEventListener('keydown', key)
    return () => window.removeEventListener('keydown', key)
  }, [sectionId, searchOpen, close, guideOpen, panel, companionOpen, nodeDrawerOpen, railPublicOpen])

  const met = useMemo(() => metNodeIds(data?.nodes ?? [], value), [data, value])
  const orbCount = countOrbs(value)
  const branch = routeOfSection(sectionId)

  const isSingleSectionRoute = Boolean(branch && branch.sections.length === 1)
  const localizedRouteName = branch ? routeLabel(lang, branch.id) : ''
  const title = data?.title ?? (pendingSectionId ? sectionTitle(lang, pendingSectionId) : undefined)
  const chapterHeading = isSingleSectionRoute ? localizedRouteName : title
  const chapterEyebrow = isSingleSectionRoute ? title : localizedRouteName

  const locale = { locale: lang }

  useEffect(() => {
    if (wide) setPanel((old) => (old === 'menu' ? null : old))
    else setRailPublicOpen(false)
  }, [wide, setPanel])

  function toggleSidebar() {
    setRailPublicOpen(false)
    setSidebarCollapsed(!effectiveSidebarCollapsed)
  }

  const activeTargetTitle = useMemo(() => {
    if (!target) return ''
    const achievement = getSteamAchievement(target)
    if (achievement) return steamAchievementTitle(achievement, lang)
    const raw = nodeIndex?.get(target) ?? data?.nodes.find((node) => node.id === target)
    return raw?.text ?? ''
  }, [target, nodeIndex, data?.nodes, lang])

  const navigation = { lang, sectionId, saveCounts, route: branch?.id, switchPanel }
  const chartOverlay = overlay ? plan?.overlay : undefined
  const readingRoute =
    companionOpen && !(wide && effectiveSidebarCollapsed) && companionTab === 'plan' && !!chartOverlay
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
            steamMenus: menuResource.value ?? steamMenus,
            focus,
            focusSeq: repeat.seq,
            locateSeq,
            sheet,
            detailOpen: nodeDrawerOpen,
            mode: repeat.mode && repeat.key === locationKey ? repeat.mode : guideSelect ? 'select' : 'jump',
            zoom,
            onZoomChange: setZoom,
            onReadingNode: readingRoute ? setReadingNode : undefined,
            readView,
            returnView: returning?.view,
            selection: guideCursor === undefined ? undefined : guideSelect,
            onSelect: (node, view) =>
              jumpToNode(sectionId, node.id, readingRoute && wide && !inlineDetail ? undefined : view),
            visited: value,
            met,
            onJump: (ref) => jumpToNode(ref.sectionId, ref.nodeId),
            lang,
            overlay: chartOverlay,
          }
        : null,
    [
      data,
      attribution,
      saveBadges,
      menuResource.value,
      steamMenus,
      focus,
      repeat,
      locateSeq,
      sheet,
      nodeDrawerOpen,
      locationKey,
      guideSelect,
      guideCursor,
      zoom,
      setZoom,
      jumpToNode,
      sectionId,
      value,
      met,
      lang,
      chartOverlay,
      readingRoute,
      wide,
      inlineDetail,
      returning,
    ],
  )

  const routes = <RouteSidebar {...navigation} rail={rail} onToggle={toggleSidebar} />
  const guidePanel = (
    <ReferenceOverlay value={chartOverlay}>
      <GuideCompanion
        sidebar={
          wide
            ? {
                routes: rail ? null : routes,
                toggle: !rail && <SidebarToggle lang={lang} onToggle={toggleSidebar} />,
                showRoutes: !companionOpen,
                onRoutes: closeCompanion,
                onOpen: () => setCompanionOpen(true),
              }
            : undefined
        }
        lang={lang}
        companion={companion}
        targetSelectSeq={targetSelectSeq}
        initialPreview={returning?.preview}
        savePoints={savePoints}
        retry={plannerResource.failed || indexResource.failed ? retryPlanner : undefined}
        focus={focus || data?.nodes.find((node) => node.dateRole === 'entry')?.id || ''}
        plan={plan}
        sectionId={sectionId}
        readingNode={readingRoute ? readingNode : undefined}
        onJumpStep={jumpToStep}
        onFindScene={() => {
          switchPanel(null)
          setSearchOpen(true)
        }}
        onViewChart={() => {
          if (n) setSuppressedStep({ id: n.id, index: locationIndex })
          closeCompanion()
        }}
        nodeIndex={fullNodeIndex}
        steamMenus={menuResource.value ?? steamMenus ?? undefined}
      />
    </ReferenceOverlay>
  )
  return (
    <div
      className={cn(
        'app relative grid h-dvh overflow-hidden grid-rows-[auto_44px_minmax(0,1fr)] guide-wide:grid-rows-[auto_44px_minmax(0,1fr)_auto] guide-compact:grid-cols-[minmax(0,1fr)]',
        effectiveSidebarCollapsed ? 'grid-cols-[52px_minmax(0,1fr)]' : 'grid-cols-[320px_minmax(0,1fr)]',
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
        companionOpen={companionVisible}
        openCompanion={openCompanion}
        openAchievement={openAchievement}
      />
      {wide && (
        <>
          {rail && routes}
          <div
            className={cn(
              'guide-sidebar guide-compact:hidden row-start-3 flex min-h-0 flex-col border-r border-[var(--border-soft)] bg-white leading-[1.65]',
              (rail || (inlineDetail && nodeDrawerOpen)) && 'hidden',
            )}
          >
            <SideSheetBodyRefContext value={companionBody}>{guidePanel}</SideSheetBodyRefContext>
          </div>
        </>
      )}

      <main
        className={cn(
          'book guide-wide:col-start-2 row-start-3 flex min-h-0 min-w-0 flex-col [&_.chart-shell]:transition-opacity [&_.chart-shell]:duration-150 motion-reduce:[&_.chart-shell]:transition-none',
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
          savePoints={savePoints}
          switchPanel={switchPanel}
          jumpToNode={(section, id) => {
            readingOpener.current = id
            jumpToNode(section, id)
          }}
          overlayTitle={hasOverlay ? activeTargetTitle : undefined}
          onShowPlan={() => openCompanion('plan')}
        />
        <GuideChartContext value={chart}>{children}</GuideChartContext>
      </main>

      {((compact && visitedGuide) || nodeDrawerOpen) && (
        <div
          ref={inlineDetail || (!nodeDrawerOpen && !companionVisible) ? undefined : setSheet}
          className="guide-sheets"
          hidden={!nodeDrawerOpen && !companionVisible}
          data-inline={inlineDetail}
        >
          {compact && visitedGuide && (
            <Activity mode={companionVisible ? 'visible' : 'hidden'}>
              <SideSheet
                bodyRef={companionBody}
                scrollable={false}
                label={m.ui_companion_title({}, locale)}
                closeLabel={m.ui_companion_close({}, locale)}
                data-companion-sheet
                onClose={closeCompanion}
              >
                {guidePanel}
              </SideSheet>
            </Activity>
          )}

          {nodeDrawerOpen && data && attribution && n && (
            <SideSheet
              key={focus}
              fallbackFocus={`[data-node="${focus}"] .node-main`}
              bookmarkAction={
                kindById?.get(n.id) === 'selection'
                  ? {
                      label: (bookmark === n.id ? m.ui_bookmark_remove : m.ui_bookmark_set)({}, locale),
                      pressed: bookmark === n.id,
                      onToggle: () => setBookmark(bookmark === n.id ? '' : n.id),
                    }
                  : undefined
              }
              locateAction={{ label: m.ui_detail_locate({}, locale), onLocate: () => setLocateSeq((seq) => seq + 1) }}
              historyNav={{
                backLabel: m.ui_detail_back({}, locale),
                forwardLabel: m.ui_detail_forward({}, locale),
                onBack:
                  previewVisit && previewVisit.to === locationKey
                    ? () => router.history.back()
                    : historyAction(cursor - 1),
                onForward: historyAction(cursor + 1),
              }}
              label={m.ui_drawer_label({}, locale)}
              closeLabel={m.ui_close({}, locale)}
              data-node-sheet
              onClose={close}
            >
              <ReferenceOverlay value={chartOverlay}>
                <NodeDetailPanel
                  attribution={attribution}
                  data={data}
                  chapterHeading={chapterHeading ?? data.title}
                  node={n}
                  savePoint={resolveSavePointForMenu(savePoints, n.id)}
                  lang={lang}
                  nodeIndex={nodeIndex}
                  steamMenus={steamMenus ?? menuResource.value}
                  steamMenusLoading={!steamMenus && !menuResource.value && !menuResource.failed}
                  detailLoadFailed={menuResource.failed || indexResource.failed}
                  jumpToNode={jumpToNode}
                  navigateNode={navigateNode}
                  planner={kindById ? plannerState(kindById.get(n.id)!, n.id, chartOverlay) : undefined}
                  plan={chartOverlay ? plan : undefined}
                />
              </ReferenceOverlay>
            </SideSheet>
          )}
        </div>
      )}
      <SiteFooter lang={lang} variant="compact" className="hidden guide-wide:flex" />
    </div>
  )
}
