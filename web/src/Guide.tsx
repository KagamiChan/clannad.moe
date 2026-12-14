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
import { useAtom, useAtomValue, useStore } from 'jotai'
import { ArrowLeft } from 'lucide-react'
import {
  useLocation,
  useHydrated,
  useNavigate,
  useRouter,
} from '@tanstack/react-router'
import { Button } from '@/components/ui/button'
import { SideSheet } from '@/components/ui/sheet'
import { cn, isImeKey } from '@/lib/utils'
import { SiteHeader, SkipLink } from './SiteShell'
import type { Section, GraphNode } from './types'
import type { ChapterContent } from './chapter-types'
import type { Chart } from './chart'
import { NodeDetailPanel, jumpTargetTitle } from './node-detail-panel'
import { ChapterHeader } from './chapter-header'
import { GuideMasthead } from './guide-masthead'
import { MobileCompanionBar } from './mobile-companion-bar'
import { MobileRouteMenu, RouteSidebar } from './route-sidebar'
import { useMediaQuery } from './use-media-query'
import './style.css'
import { LANG_KEY, m, routeLabel, type Lang } from './i18n'
import { languageFromPath } from './language'
import { loadNodeIndex, type SteamMenus } from './data'
import { manifest, sectionLink } from './manifest'
import { readSaves, type SaveSource } from './save-files'
import type { LoadedSaveReport } from './companion-panel'
import { maskNodeTitle } from './ending-meta'
import { activeOfflineWorker } from './offline-client'
import { ProgressPanel } from './progress-panel'
import {
  applySaveImport,
  countOrbs,
  setOrbCount,
  summarizeSaveSync,
} from './save'
import { metNodeIds } from './progress'
import {
  companionModuleAtom,
  companionTabAtom,
  guidePanelAtom,
  type Panel,
  lastSaveSyncAtom,
  saveRequestSeqAtom,
  saveReportAtom,
  saveBusyAtom,
  saveErrorAtom,
  plannerChecklistAtom,
  plannerHistoryAtom,
  plannerOverlayAtom,
  plannerReplayAtom,
  plannerTargetAtom,
  progressAtom,
  sidebarCollapsedAtom,
  spoilerShieldAtom,
  ZOOM_MAX,
  ZOOM_MIN,
  zoomAtom,
  type CompanionTab,
} from './state'

type NodeIndex = Record<string, { sectionId: string; text: string }>

const assets = manifest.assets!
const marks = assets.eventMarks ?? []

declare module '@tanstack/react-router' {
  interface HistoryState {
    guideStep?: string
    guideSelect?: boolean
  }
}

export const GuideChartContext = createContext<ComponentProps<typeof Chart> | null>(null)

export function Guide({
  children,
  chapter,
  lang,
  section: data,
  node: focus = '',
  steamMenus,
  nodeIndex: nodeIndexData,
}: {
  children: ReactNode
  lang: Lang
  node?: string
  steamMenus?: SteamMenus | null
  nodeIndex?: NodeIndex | null
} & ({ chapter: ChapterContent; section: Section } | { chapter?: never; section?: never })) {
  const navigate = useNavigate()
  const hydrated = useHydrated()
  const router = useRouter()
  const { __TSR_index: locationIndex, guideSelect } = useLocation({ select: location => location.state })

  const [zoom, setZoomAtom] = useAtom(zoomAtom)
  const [value, setValue] = useAtom(progressAtom)
  const spoilerShield = useAtomValue(spoilerShieldAtom)
  const [sidebarCollapsed, setSidebarCollapsed] = useAtom(sidebarCollapsedAtom)
  const [companionTab, setCompanionTab] = useAtom(companionTabAtom)
  const [companion, setCompanion] = useAtom(companionModuleAtom)
  const [replayTarget, setReplayTarget] = useAtom(plannerReplayAtom)
  const [target, setTarget] = useAtom(plannerTargetAtom)
  const [history, setHistory] = useAtom(plannerHistoryAtom)
  const [overlay, setOverlay] = useAtom(plannerOverlayAtom)
  const [, setChecklist] = useAtom(plannerChecklistAtom)

  const [searchOpen, setSearchOpen] = useState(false)
  const [panel, setPanel] = useAtom(guidePanelAtom)
  const [railPublicOpen, setRailPublicOpen] = useState(false)
  const isMediumDesktop = useMediaQuery('(min-width: 960px) and (max-width: 1120px)')
  const mobile = useMediaQuery('(max-width: 760px)')
  const [bottomSheet, setBottomSheet] = useState<HTMLElement | null>(null)
  const [suppressedStep, setSuppressedStep] = useState<{ id: string; index: number } | null>(null)
  const [mobileBarOpen, setMobileBarOpen] = useState(false)
  const [companionError, setCompanionError] = useState(false)

  const menu = panel === 'menu'
  const companionOpen = panel === 'companion'
  const guideOpen = panel === 'help'
  const [loadedNodeIndex, setLoadedNodeIndex] = useState<{
    lang: Lang
    map: Map<string, { sectionId: string; text: string }>
  } | null>(null)
  const companionBody = useRef<HTMLDivElement>(null)
  useLayoutEffect(() => {
    companionBody.current?.scrollTo(0, 0)
  }, [companionTab, target, companion])

  // Repeating a jump to the current card does not change the URL.
  const [focusSeq, setFocusSeq] = useState(0)

  const sectionId = data?.sectionId ?? 'intro'
  useEffect(() => {
    let current = true
    const key = LANG_KEY[lang]
    void activeOfflineWorker()
      .then((worker) => {
        if (!current || !worker) return
        const resources = performance.getEntriesByType('resource').map((entry) => entry.name)
        worker.postMessage({
          type: 'visit',
          lang: key,
          path: '/' + key + '/guide/' + sectionId,
          resources,
        })
      })
      .catch(() => {})
    return () => {
      current = false
    }
  }, [lang, sectionId])

  // Lazy-load node index whenever an active planner target needs a title and the
  // route loader did not include nodeIndex (no ?node= query parameter).
  useEffect(() => {
    if (!target) return
    if (nodeIndexData?.[target] || loadedNodeIndex?.lang === lang) return
    let active = true
    void loadNodeIndex(lang).then(
      (map) => {
        if (active) setLoadedNodeIndex({ lang, map })
      },
      () => {},
    )
    return () => {
      active = false
    }
  }, [target, lang, nodeIndexData, loadedNodeIndex])

  const store = useStore()
  const [saveReport, setSaveReport] = useAtom(saveReportAtom)
  const [saveError, setSaveError] = useAtom(saveErrorAtom)
  const [saveBusy, setSaveBusy] = useAtom(saveBusyAtom)
  const [, setLastSync] = useAtom(lastSaveSyncAtom)

  const plan = useMemo(
    () => (target ? companion?.buildActivePlan(target, value, history, replayTarget === target) : undefined),
    [companion, target, value, history, replayTarget],
  )

  useEffect(() => {
    if (replayTarget && (target !== replayTarget || plan?.canReplay === false)) setReplayTarget('')
  }, [plan?.canReplay, replayTarget, target, setReplayTarget])

  const ensureCompanionLoaded = useCallback(() => {
    if (companion) return
    setCompanionError(false)
    void import('./companion-panel').then(setCompanion, () => setCompanionError(true))
  }, [companion, setCompanion])

  useEffect(() => {
    if (target || companionOpen) ensureCompanionLoaded()
  }, [target, companionOpen, ensureCompanionLoaded])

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

  useEffect(() => router.history.subscribe(({ action, location }) => {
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
  }), [lang, mobile, router, setPanel, switchPanel])

  useEffect(() => () => {
    setPanel(old => old === 'reading' ? null : old)
  }, [sectionId, setPanel])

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

  function toggle(key: string) {
    setValue((old) => (old.includes(key) ? old.filter((k) => k !== key) : [...old, key]))
  }

  function replace(update: (old: string[]) => string[]) {
    setValue(update)
  }

  function resetAllProgress() {
    store.set(saveRequestSeqAtom, seq => seq + 1)
    setSaveBusy(false)
    setLastSync(null)
    setReplayTarget('')
    setValue([])
    setHistory({})
    setChecklist([])
    setSaveReport(null)
    setSaveError(false)
  }

  const setZoom = useCallback(
    (next: number) => {
      const clamped = Math.min(ZOOM_MAX, Math.max(ZOOM_MIN, Math.round(next * 100) / 100))
      setZoomAtom(clamped)
    },
    [setZoomAtom],
  )

  async function importSave(source: SaveSource) {
    const seq = store.get(saveRequestSeqAtom) + 1
    store.set(saveRequestSeqAtom, seq)
    setSaveBusy(true)
    try {
      const { report, fileName, folder } = await readSaves(source)
      if (store.get(saveRequestSeqAtom) !== seq) return
      setSaveError(false)
      if (report.import.inspectOnly) {
        setSaveReport({ ...report, fileName, folder })
        return
      }
      let sync: LoadedSaveReport['sync']
      setReplayTarget('')
      const schoolBefore = store.get(plannerHistoryAtom).school
      const school = report.import.schoolHistory
      if (school) setHistory(old => ({ ...old, school }))
      setValue(current => {
        const next = applySaveImport(current, report.import)
        sync = summarizeSaveSync(current, next, report.import, schoolBefore)
        return next
      })
      if (sync?.orbsAfter !== undefined && sync.schoolClearsCount !== undefined && sync.clearedTotal !== undefined) {
        setLastSync({
          fileName,
          syncedAt: Date.now(),
          orbs: sync.orbsAfter,
          schoolClears: sync.schoolClearsCount,
        })
      }
      setSaveReport({ ...report, fileName, folder, sync })
    } catch (error) {
      if (store.get(saveRequestSeqAtom) !== seq || (error instanceof DOMException && error.name === 'AbortError')) return
      setSaveReport(null)
      setSaveError(true)
    } finally {
      if (store.get(saveRequestSeqAtom) === seq) setSaveBusy(false)
    }
  }

  const nodeIndex = useMemo(() => {
    if (nodeIndexData) return new Map(Object.entries(nodeIndexData))
    if (loadedNodeIndex?.lang === lang) return loadedNodeIndex.map
    return new Map<string, { sectionId: string; text: string }>()
  }, [nodeIndexData, loadedNodeIndex, lang])

  const badgeLabel = useCallback(
    (key: string, text: string) =>
      key === 'ushio' && spoilerShield
        ? m.ui_spoiler_hidden_character({}, { locale: lang })
        : text,
    [spoilerShield, lang],
  )

  const localizedText = useCallback(
    (node: GraphNode) =>
      maskNodeTitle(node.id, node.text, lang, spoilerShield),
    [lang, spoilerShield],
  )

  const jumpLabel = useCallback(
    (j: GraphNode['jumps'][number]) => {
      if (j.kind === 'menuReturn') return m.ui_chapter_return({}, { locale: lang })
      const retry = j.kind === 'retry' && data?.nodes.find(node => node.id === j.target.nodeId)
      return retry ? retry.text : jumpTargetTitle(j.target.sectionId, lang)
    },
    [data, lang],
  )

  function jumpToNode(section: string, id: string, mode: 'jump' | 'select' = 'jump') {
    setSuppressedStep(null)
    switchPanel(null)
    if (section === 'guide') {
      setPanel('help')
      return
    }
    if (section === sectionId && id === focus) {
      setFocusSeq(seq => seq + 1)
      return
    }
    void navigate({
      ...sectionLink(section, lang),
      search: { node: id },
      state: { guideSelect: mode === 'select' },
      resetScroll: false,
    })
  }

  function jumpToStep(section: string, id: string) {
    void navigate({
      ...sectionLink(section, lang),
      search: { node: id },
      state: { guideStep: id },
      resetScroll: false,
    })
  }

  function navigateNode(nodeId: string) {
    const dest = nodeIndex.get(nodeId)
    if (dest) jumpToNode(dest.sectionId, nodeId)
  }

  const n = data?.nodes.find((node) => node.id === focus)
  const atStep = suppressedStep?.id === focus && suppressedStep.index === locationIndex
  const nodeDrawerOpen = !panel && !searchOpen && Boolean(n) && !atStep

  const close = useCallback(() => {
    if (panel) {
      switchPanel(null)
    } else if (focus) {
      setSuppressedStep(null)
      void navigate({ ...sectionLink(sectionId, lang), search: {}, resetScroll: false })
    }
  }, [panel, switchPanel, focus, sectionId, lang, navigate, setSuppressedStep])

  useEffect(() => {
    const key = (e: globalThis.KeyboardEvent) => {
      if (isImeKey(e) || e.defaultPrevented || searchOpen || guideOpen) return
      const editing = e.target instanceof HTMLElement &&
        (e.target.isContentEditable || e.target.matches('input, textarea, select'))
      const slash = e.key === '/' && !editing && !e.metaKey && !e.ctrlKey && !e.altKey
      if (slash || ((e.metaKey || e.ctrlKey) && !e.altKey && e.key.toLowerCase() === 'k')) {
        e.preventDefault()
        setRailPublicOpen(false)
        setSearchOpen(true)
      }
      if (e.key === 'Escape') {
        if (e.target instanceof HTMLSelectElement && CSS.supports('selector(:open)') && e.target.matches(':open')) return
        if (!menu && !railPublicOpen && (panel || nodeDrawerOpen)) close()
      }
    }
    window.addEventListener('keydown', key)
    return () => window.removeEventListener('keydown', key)
  }, [
    searchOpen,
    close,
    guideOpen,
    panel,
    nodeDrawerOpen,
    menu,
    railPublicOpen,
  ])

  const conditionRefLabel = useCallback(
    (ref: { sectionId: string; nodeId: string }) => {
      const prefix = m.ui_condition_source_short({}, { locale: lang })
      if (ref.sectionId === sectionId) return prefix
      return prefix + ' · ' + jumpTargetTitle(ref.sectionId, lang)
    },
    [sectionId, lang],
  )
  const met = useMemo(() => metNodeIds(data?.nodes ?? [], value), [data, value])
  const orbCount = countOrbs(value)
  const branch = manifest.routes.find((r) => r.id === data?.route)

  const isSingleSectionRoute = Boolean(branch && branch.sections.length === 1)
  const localizedRouteName = data ? routeLabel(lang, data.route) : ''
  const chapterHeading = isSingleSectionRoute ? localizedRouteName : data?.title
  const chapterEyebrow = isSingleSectionRoute ? data?.title : localizedRouteName

  const locale = { locale: lang }

  const hasRightDrawer = companionOpen || nodeDrawerOpen
  const effectiveSidebarCollapsed =
    hydrated && (sidebarCollapsed || (isMediumDesktop && hasRightDrawer))

  const wide = useMediaQuery('(min-width: 960px)')
  useEffect(() => {
    if (wide) setPanel(old => old === 'menu' ? null : old)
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
    const raw =
      nodeIndex.get(target)?.text ||
      data?.nodes.find((node) => node.id === target)?.text
    if (!raw) return ''
    return maskNodeTitle(target, raw, lang, spoilerShield)
  }, [target, nodeIndex, data?.nodes, lang, spoilerShield])

  const navigation = { lang, sectionId, route: data?.route, switchPanel }
  const hasOverlay = Boolean(target && overlay && plan?.overlay)

  return (
    <div
      className={cn(
        'app grid h-dvh grid-rows-[auto_44px_minmax(0,1fr)] guide-compact:grid-cols-[minmax(0,1fr)_auto]',
        effectiveSidebarCollapsed
          ? 'grid-cols-[52px_minmax(0,1fr)_auto]'
          : 'grid-cols-[272px_minmax(0,1fr)_auto]',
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
        onSearchChange={open => {
          setRailPublicOpen(false)
          setSearchOpen(open)
        }}
        jumpToNode={jumpToNode}
        orbCount={orbCount}
        hasOverlay={hasOverlay}
        openCompanion={() => openCompanion()}
      />
      {!menu && (
        <RouteSidebar
          {...navigation}
          rail={effectiveSidebarCollapsed ? { open: railPublicOpen, onOpenChange: setRailPublicOpen } : undefined}
          onToggle={toggleSidebar}
        />
      )}

      <main className="book flex min-h-0 min-w-0 flex-col" id="main">
        <ChapterHeader
          heading={chapterHeading ?? m.ui_intro({}, locale)}
          eyebrow={chapterEyebrow}
          route={branch?.id}
          lang={lang}
          sectionId={sectionId}
          chapter={chapter}
          switchPanel={switchPanel}
          jumpToNode={jumpToNode}
          badgeLabel={badgeLabel}
          overlayTitle={hasOverlay ? activeTargetTitle : undefined}
          onShowPlan={() => openCompanion('plan')}
        />
        <GuideChartContext.Provider value={data ? {
          data,
          focus,
          focusSeq,
          bottomSheet,
          mode: guideSelect ? 'select' : 'jump',
          zoom,
          onZoomChange: setZoom,
          onSelect: node => jumpToNode(sectionId, node.id, 'select'),
          visited: value,
          met,
          onJump: j => jumpToNode(j.target.sectionId, j.target.nodeId),
          jumpLabel,
          onConditionRef: ref => jumpToNode(ref.sectionId, ref.nodeId),
          conditionRefLabel,
          badgeLabel,
          textOf: localizedText,
          lang,
          overlay: overlay ? plan?.overlay : undefined,
        } : null}>
          {children}
        </GuideChartContext.Provider>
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
          bodyRef={companionBody}
          flush
          label={m.ui_companion_title({}, locale)}
          closeLabel={m.ui_close({}, locale)}
          ref={mobile ? setBottomSheet : undefined}
          onClose={close}
        >
          {companion ? (
            <companion.CompanionPanel
              lang={lang}
              tab={companionTab}
              onTabChange={setCompanionTab}
              focus={focus}
              target={target}
              onTarget={(id) => {
                if (id !== target) setReplayTarget('')
                setTarget(id)
              }}
              plan={plan}
              progress={value}
              onSchoolClears={replace}
              orbCount={orbCount}
              onOrbCountChange={(next) => replace((old) => setOrbCount(old, next))}
              marks={marks}
              onToggle={(key) => setValue(old => companion.toggleProgress(old, key))}
              onResetProgress={resetAllProgress}
              history={history}
              onHistory={setHistory}
              onJumpStep={jumpToStep}
              overlay={overlay}
              onOverlay={setOverlay}
              spoilerShield={spoilerShield}
              saveBusy={saveBusy}
              saveError={saveError}
              saveReport={saveReport}
              onImportSave={importSave}
              initialNodeIndex={nodeIndex.size > 0 ? nodeIndex : undefined}
            />
          ) : (
            <ProgressPanel
              lang={lang}
              tab={companionTab}
              onTabChange={setCompanionTab}
              progress={value}
              orbCount={orbCount}
              onOrbCountChange={(next) => replace((old) => setOrbCount(old, next))}
              marks={marks}
              onToggle={toggle}
              onResetProgress={resetAllProgress}
              saveBusy={saveBusy}
              saveError={saveError}
              saveReport={saveReport}
              onImportSave={importSave}
            >
              {companionError ? (
                <>
                  <p role="alert" className="m-0 text-xs text-rose-800">
                    {m.ui_planner_offline({}, locale)}
                  </p>
                  <Button type="button" variant="outline" size="sm" onClick={ensureCompanionLoaded}>
                    {m.ui_planner_retry({}, locale)}
                  </Button>
                </>
              ) : (
                <p role="status">{m.ui_plan_loading({}, locale)}</p>
              )}
            </ProgressPanel>
          )}
        </SideSheet>
      )}

      {/* Node Details Drawer (with back-strip to My Guide whenever a target is active) */}
      {nodeDrawerOpen && data && n && (
        <SideSheet
          key={focus}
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
            data={data}
            chapter={chapter}
            chapterHeading={chapterHeading ?? data.title}
            node={n}
            lang={lang}
            nodeIndex={nodeIndex}
            steamMenus={steamMenus}
            spoilerShield={spoilerShield}
            jumpToNode={jumpToNode}
            navigateNode={navigateNode}
            planFromHere={target && companion?.canContinue(n.id, target, history, plan)
              ? () => {
                  setHistory({ start: n.id, school: history.school })
                  openCompanion('plan')
                }
              : undefined}
          />
        </SideSheet>
      )}

    </div>
  )
}
