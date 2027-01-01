import { variantChoiceLabels } from './localize-guide'
import { getSteamAchievement, steamAchievementTitle, toggleGoal } from './steam-achievements'
import { Skeleton } from '@/components/ui/skeleton'
import { Alert } from '@/components/ui/alert'
import { Badge } from '@/components/ui/badge'
import { Card } from '@/components/ui/card'
import { Progress } from '@/components/ui/progress'
import { SideSheetBody } from '@/components/ui/sheet'
import { Tabs, TabsContent, TabsList, TabsTrigger } from '@/components/ui/tabs'
import { type ReactNode, useLayoutEffect, useRef, useState } from 'react'
import { useAtom, useAtomValue, useSetAtom } from 'jotai'
import { ArrowLeft, Check, Compass, FileUp, GraduationCap, ListChecks, Pin, Sparkles, X } from 'lucide-react'
import { Button } from '@/components/ui/button'
import { cn } from '@/lib/utils'
import { localeSentenceJoin, localeSeparator, sectionTitle, m, routeLabel, type Lang } from './i18n'
import { schoolClearLabel } from './school-label'
import { countSchoolClears } from '@clannad/core/progress'
import { ProgressTab, saveImportNote } from './progress-panel'
import type { CompanionModel, OrbPreview, PlannerControls, ProgressControls, SaveControls } from './companion-model'
import type { PlannerDomain, TargetGroup } from './planner-domain'

export type CompanionBundle = {
  PlannerTab: typeof import('./companion-panel').PlannerTab
  domain: PlannerDomain
}
import { droppedSaves } from './save-files'
import { AFTER_STORY_CLEAR_FLAGS, countOrbs } from '@clannad/core/save'
import {
  applyReviewedSaveAtom,
  importSaveAtom,
  saveReviewAtom,
  resetProgressAtom,
  saveBusyAtom,
  saveErrorAtom,
  saveReportAtom,
} from './save-actions'
import {
  companionTabAtom,
  lastSaveSyncAtom,
  plannerChecklistAtom,
  plannerHistoryAtom,
  plannerOverlayAtom,
  plannerReplayAtom,
  plannerTargetAtom,
  progressAtom,
  readingBookmarkAtom,
  type CompanionTab,
} from './state'

type Sidebar = {
  routes: ReactNode
  toggle: ReactNode
  showRoutes: boolean
  onRoutes: () => void
  onOpen: () => void
}

type GuideCompanionProps = Pick<
  PlannerControls,
  | 'focus'
  | 'sectionId'
  | 'readingNode'
  | 'plan'
  | 'onJumpStep'
  | 'onViewChart'
  | 'nodeIndex'
  | 'savePoints'
  | 'steamMenus'
> & {
  lang: Lang
  sidebar?: Sidebar
  companion?: CompanionBundle
  targetSelectSeq?: number
  initialPreview?: OrbPreview
  onFindScene: () => void
  retry?: () => void
}

export function GuideCompanion({
  sidebar,
  lang,
  companion,
  targetSelectSeq,
  retry,
  onFindScene,
  initialPreview,
  ...navigation
}: GuideCompanionProps) {
  const [tab, onTabChange] = useAtom(companionTabAtom)
  const [progress, update] = useAtom(progressAtom)
  const [target, onTarget] = useAtom(plannerTargetAtom)
  const [history, onHistory] = useAtom(plannerHistoryAtom)
  const [overlay, onOverlay] = useAtom(plannerOverlayAtom)
  const [replayTarget, setReplayTarget] = useAtom(plannerReplayAtom)
  const [checked, setChecked] = useAtom(plannerChecklistAtom)
  const save: SaveControls = {
    lastSync: useAtomValue(lastSaveSyncAtom),
    saveBusy: useAtomValue(saveBusyAtom),
    saveError: useAtomValue(saveErrorAtom),
    saveReport: useAtomValue(saveReportAtom),
    review: useAtomValue(saveReviewAtom),
    onApply: useSetAtom(applyReviewedSaveAtom),
    onFindScene,
    onImportSave: useSetAtom(importSaveAtom),
    onResetProgress: useSetAtom(resetProgressAtom),
  }
  return (
    <CompanionTabs
      lang={lang}
      companion={companion}
      targetSelectSeq={targetSelectSeq}
      initialPreview={initialPreview}
      retry={retry}
      tab={tab}
      sidebar={sidebar}
      onTabChange={(next) => {
        onTabChange(next)
        sidebar?.onOpen()
      }}
      tracking={{ progress, update }}
      save={save}
      planner={{
        ...navigation,
        target,
        onTarget,
        history,
        onHistory,
        overlay,
        onOverlay,
        replayTarget,
        setReplayTarget,
        checked,
        setChecked,
      }}
    />
  )
}

export function CompanionTabs({
  sidebar,
  lang,
  tab,
  onTabChange,
  companion,
  planner,
  tracking,
  save,
  retry,
  targetSelectSeq = 0,
  initialGroup,
  initialPreview,
}: {
  lang: Lang
  sidebar?: Sidebar
  tab: CompanionTab
  onTabChange: (next: CompanionTab) => void
  companion?: CompanionBundle
  planner: PlannerControls
  tracking: ProgressControls
  save: SaveControls
  targetSelectSeq?: number
  initialGroup?: TargetGroup
  initialPreview?: OrbPreview
  retry?: () => void
}) {
  const { progress, update } = tracking
  const [bookmark, setBookmark] = useAtom(readingBookmarkAtom)
  const marked = planner.nodeIndex?.get(bookmark)
  const { nodeIndex: index, target, onTarget, history, onHistory, onOverlay } = planner
  const domain = companion?.domain
  const achievement = getSteamAchievement(target)
  const item = domain?.plannerTargets.find((entry) => entry.id === target)
  const chosen = achievement ?? item
  const orbCount = countOrbs(progress)
  const locale = { locale: lang }
  const [dragging, setDragging] = useState(false)
  const schoolClearsCount = countSchoolClears(progress)
  const afterStoryUnlocked = schoolClearsCount >= AFTER_STORY_CLEAR_FLAGS.length
  const [query, setQuery] = useState(initialPreview?.query ?? '')
  const [filter, setFilter] = useState<OrbPreview['filter']>(initialPreview?.filter ?? 'all')
  const [browsing, setBrowsing] = useState<TargetGroup | 'next' | undefined>(initialPreview ? 'orb' : initialGroup)
  const [previewId, setPreviewId] = useState(initialPreview?.id)
  const [lastSelectSeq, setLastSelectSeq] = useState(targetSelectSeq)
  if (targetSelectSeq !== lastSelectSeq) {
    setLastSelectSeq(targetSelectSeq)
    setPreviewId(undefined)
    setBrowsing(undefined)
    setQuery('')
    setFilter('all')
  }
  const home = browsing === 'next' || (!chosen && !browsing)
  const picking = !chosen || browsing !== undefined
  const switching = !!chosen && picking
  const body = useRef<HTMLDivElement>(null)
  // Only move focus when a user action replaces the control that had it.
  const focusAfterChange = useRef<'plan' | 'save' | 'recommendations' | null>(null)
  useLayoutEffect(() => {
    const destination = focusAfterChange.current
    if (!destination) return
    focusAfterChange.current = null
    // Radix mounts the incoming tab's children after the tab changes.
    const frame = requestAnimationFrame(() => {
      const panel = body.current
      if (!panel) return
      const planControl =
        '[data-resume-target], [data-change-target], [data-recommend-target], [data-open-catalog], [data-category][aria-pressed=true]'
      const control = panel.querySelector<HTMLElement>(
        {
          plan: planControl,
          recommendations: '[data-reconcile-orbs], [data-recommend-target], [data-open-catalog]',
          save: '[data-save-heading]',
        }[destination],
      )
      if (destination === 'save' || destination === 'recommendations') control?.scrollIntoView({ block: 'start' })
      else panel.scrollTo(0, 0)
      control?.focus({ preventScroll: true })
    })
    return () => cancelAnimationFrame(frame)
  }, [tab, picking, switching, target, home])
  const labels = variantChoiceLabels(planner.steamMenus?.menus ?? [], planner.plan?.path ?? [], history.current)
  const displayTitle = (id: string) => {
    return labels.get(id) ?? index?.get(id)?.text ?? id
  }
  const chapterTitle = (section: string) =>
    section.includes('/') ? sectionTitle(lang, section) : routeLabel(lang, section)
  const markedDate = domain?.plannerData.saveDates[bookmark]
  const schoolLabel = (id: string) =>
    schoolClearLabel(
      id,
      domain?.plannerClears,
      domain?.pathPlanner.sectionOf,
      (section) => routeLabel(lang, section),
      displayTitle,
    )

  const showPlan = (group?: TargetGroup | 'next') => {
    setPreviewId(undefined)
    setBrowsing(group)
    setQuery('')
    setFilter('all')
    onTabChange('plan')
  }

  const browse: CompanionModel['browse'] = (group) => {
    if (group === 'next') focusAfterChange.current = 'recommendations'
    else if (!picking || home) focusAfterChange.current = 'plan'
    showPlan(group ?? (achievement ? 'achievement' : domain && item ? domain.groupOf(item) : 'ending'))
  }

  const choose: CompanionModel['choose'] = (id, from) => {
    focusAfterChange.current = 'plan'
    showPlan()
    if (id !== target || from) {
      onHistory({ school: history.school, start: from === 'focus' ? planner.focus : undefined })
    }
    if (id === target) return
    const next = getSteamAchievement(id)
    planner.setReplayTarget('')
    onTarget(id)
    if (id) onOverlay(!next || next.kind === 'target')
  }

  const model: CompanionModel = {
    lang,
    domain,
    progress,
    orbCount,
    schoolClearsCount,
    nodeIndex: index,
    displayTitle,
    chapterTitle,
    schoolLabel,
    browse,
    reviewProgress: () => {
      focusAfterChange.current = 'save'
      onTabChange('progress')
    },
    choose,
    onJumpStep: planner.onJumpStep,
    onToggle: (key) => update((old) => toggleGoal(old, key)),
  }

  return (
    <Tabs
      value={sidebar?.showRoutes ? 'routes' : tab}
      onValueChange={(value) => (value === 'routes' ? sidebar?.onRoutes() : onTabChange(value as CompanionTab))}
      className={cn(
        !sidebar?.showRoutes && 'companion-panel',
        'min-h-0 flex-1 text-[0.84rem] transition-colors',
        dragging && 'ring-2 ring-inset ring-[var(--accent-gold)]',
      )}
      onDragOver={(event) => {
        if (!event.dataTransfer.types.includes('Files')) return
        event.preventDefault()
        setDragging(true)
      }}
      onDragLeave={(event) => {
        if (!event.currentTarget.contains(event.relatedTarget as Node | null)) setDragging(false)
      }}
      onDrop={(event) => {
        event.preventDefault()
        setDragging(false)
        if (!event.dataTransfer.types.includes('Files')) return
        onTabChange('progress')
        void save.onImportSave(droppedSaves(event.dataTransfer))
      }}
    >
      <div
        data-companion-tablist-bar
        className={cn(
          'shrink-0 border-b border-[var(--border-soft)] bg-white py-2 guide-mobile:py-1.5',
          sidebar ? 'flex flex-row-reverse items-center gap-1 px-2' : 'px-5 guide-mobile:px-3',
        )}
      >
        {sidebar?.toggle}
        <TabsList
          className={
            sidebar
              ? 'min-w-0 flex-1 [&>button]:flex-auto [&>button]:px-1.5 [&>button]:text-[0.78rem] [&>button]:whitespace-nowrap'
              : undefined
          }
          aria-label={m.ui_companion_title({}, locale)}
        >
          {sidebar && (
            <TabsTrigger value="routes" data-companion-tab="routes">
              {m.ui_routes({}, locale)}
            </TabsTrigger>
          )}
          {(
            [
              ['plan', Compass, m.ui_companion_tab_plan],
              ['progress', ListChecks, m.ui_companion_tab_progress],
            ] as const
          ).map(([value, Icon, label]) => {
            const activePlanDot =
              sidebar && value === 'plan' && Boolean(target && planner.overlay && planner.plan?.overlay)
            return (
              <TabsTrigger key={value} value={value} data-companion-tab={value} className="relative">
                {!sidebar && <Icon size={14} strokeWidth={2} aria-hidden="true" />}
                <span>{(sidebar && value === 'plan' ? m.ui_companion_title : label)({}, locale)}</span>
                {activePlanDot && (
                  <span
                    className="ml-0.5 inline-block size-1.5 shrink-0 rounded-full bg-[var(--accent-leaf)]"
                    aria-hidden="true"
                  />
                )}
              </TabsTrigger>
            )
          })}
        </TabsList>
      </div>
      {sidebar && (
        <TabsContent value="routes" forceMount className={cn('min-h-0 flex-1', !sidebar.showRoutes && 'hidden')}>
          {sidebar.routes}
        </TabsContent>
      )}

      {dragging && tab === 'plan' && (
        <div className={cn('shrink-0 pt-2', sidebar ? 'px-3' : 'px-5 guide-mobile:px-3')}>
          <Alert variant="warm">
            {localeSentenceJoin(lang, [m.ui_save_import_hint({}, locale), saveImportNote(model)])}
          </Alert>
        </div>
      )}

      <SideSheetBody
        ref={body}
        flush
        className={cn(
          'flex flex-col gap-2 pt-2 guide-mobile:gap-1 guide-mobile:pt-1.5',
          sidebar && 'px-3',
          sidebar?.showRoutes && 'hidden',
        )}
      >
        {tab === 'progress' && (
          <Card variant="warm" className="companion-summary flex flex-wrap items-center gap-2.5 p-3">
            <div className="grid min-w-0 flex-1 basis-36 gap-2 text-xs font-medium tabular-nums">
              <div className="grid gap-1">
                <span className="flex items-center gap-1 text-[#754911]" data-summary-orbs={orbCount}>
                  <Sparkles size={13} aria-hidden="true" />
                  {m.ui_light_orbs_count_label({}, locale)}
                  <strong className="ml-auto">{orbCount}/13</strong>
                </span>
                <Progress tone="gold" aria-label={m.ui_light_orbs({}, locale)} value={orbCount} max={13} />
              </div>
              <div className="grid gap-1 text-[var(--accent-sky-deep)]">
                <span className="flex items-center gap-1">
                  <GraduationCap size={13} aria-hidden="true" />
                  {m.ui_route_era_school({}, locale)}
                  <strong className="ml-auto">
                    {schoolClearsCount}/{AFTER_STORY_CLEAR_FLAGS.length}
                  </strong>
                </span>
                <Progress
                  aria-label={m.ui_route_era_school({}, locale)}
                  aria-valuetext={m.ui_companion_school_progress({ count: schoolClearsCount }, locale)}
                  value={schoolClearsCount}
                  max={AFTER_STORY_CLEAR_FLAGS.length}
                />
              </div>
            </div>
            {afterStoryUnlocked && (
              <Badge icon="leading" variant="leaf" className="whitespace-normal">
                <Check size={11} aria-hidden="true" />
                {m.ui_companion_after_unlocked({}, locale)}
              </Badge>
            )}
          </Card>
        )}

        <TabsContent
          value="plan"
          forceMount={tab === 'plan' || undefined}
          className="planner-panel min-w-0 space-y-2 guide-mobile:space-y-1"
          data-active-target={picking ? undefined : chosen.id}
          data-plan-status={picking ? 'idle' : (planner.plan?.status ?? 'idle')}
        >
          {(home || switching) && (
            <div className="flex items-center justify-between gap-2">
              {switching && index ? (
                <>
                  <Button
                    data-resume-target
                    variant="ghost"
                    size="sm"
                    className="h-auto min-w-0 justify-start px-1 text-left whitespace-normal text-[var(--accent-sky-deep)]"
                    onClick={() => choose(target)}
                  >
                    <ArrowLeft size={14} aria-hidden="true" />
                    <span className="wrap-anywhere">
                      {m.ui_plan_resume(
                        { target: achievement ? steamAchievementTitle(achievement, lang) : displayTitle(target) },
                        locale,
                      )}
                    </span>
                  </Button>
                  <Button
                    data-end-plan
                    variant="ghost"
                    size="sm"
                    className="shrink-0 text-xs text-[var(--ink-secondary)]"
                    onClick={() => choose('')}
                  >
                    {m.ui_companion_end_plan({}, locale)}
                  </Button>
                </>
              ) : (
                <>
                  <h3 className="text-sm font-semibold text-[var(--ink-primary)]">{m.ui_guide_next({}, locale)}</h3>
                  <Button data-import-save size="sm" variant="mast" onClick={model.reviewProgress}>
                    <FileUp size={13} aria-hidden="true" />
                    {m.ui_companion_import_save({}, locale)}
                  </Button>
                </>
              )}
            </div>
          )}
          {marked && (home || !picking) && (
            <div className="flex items-center rounded-lg border border-[var(--accent-sky-border)] bg-[var(--accent-sky-soft)]">
              <button
                type="button"
                data-open-bookmark
                className="flex min-w-0 flex-1 items-center gap-1.5 rounded-lg px-2 py-1.5 text-left text-xs text-[var(--accent-sky-deep)] hover:underline"
                onClick={() => {
                  planner.onViewChart()
                  planner.onJumpStep(marked.sectionId, bookmark)
                }}
              >
                <Pin size={14} className="shrink-0" aria-hidden />
                <span className="min-w-0 wrap-anywhere">
                  <span className="font-semibold">{m.ui_bookmark_return({}, locale)}</span>
                  {localeSeparator(lang)}
                  {(markedDate && index?.get(markedDate)?.text) || chapterTitle(marked.sectionId)}
                  {localeSeparator(lang)}
                  {marked.text}
                </span>
              </button>
              <Button
                size="icon"
                variant="ghost"
                className="size-9 shrink-0"
                data-clear-bookmark
                title={m.ui_bookmark_remove({}, locale)}
                aria-label={m.ui_bookmark_remove({}, locale)}
                onClick={() => {
                  setBookmark('')
                  body.current?.querySelector<HTMLElement>('[data-import-save], [data-change-target]')?.focus()
                }}
              >
                <X size={14} aria-hidden />
              </Button>
            </div>
          )}
          {retry ? (
            <>
              <Alert variant="destructive" live="assertive">
                {m.ui_planner_offline({}, locale)}
              </Alert>
              <Button type="button" variant="outline" size="sm" onClick={retry}>
                {m.ui_planner_retry({}, locale)}
              </Button>
            </>
          ) : !companion || !index ? (
            <div role="status" className="grid gap-3 py-2">
              <span className="sr-only">{m.ui_plan_loading({}, locale)}</span>
              <Skeleton className="h-4 w-2/3" />
              <Skeleton className="h-9" />
              <Skeleton className="h-16" />
            </div>
          ) : (
            <companion.PlannerTab
              model={model}
              planner={planner}
              picker={
                picking
                  ? {
                      home,
                      group: browsing && browsing !== 'next' ? browsing : 'ending',
                      preview: previewId,
                      setPreview: setPreviewId,
                      query,
                      setQuery,
                      filter,
                      setFilter,
                    }
                  : undefined
              }
            />
          )}
        </TabsContent>
        <TabsContent
          value="progress"
          forceMount={tab === 'progress' || undefined}
          className="progress-panel flex min-w-0 flex-col gap-2"
        >
          <ProgressTab model={model} save={save} dragging={dragging} />
        </TabsContent>
      </SideSheetBody>
    </Tabs>
  )
}
