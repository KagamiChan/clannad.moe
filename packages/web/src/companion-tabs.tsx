import { variantChoiceLabels } from './localize-guide'
import { getSteamAchievement } from './steam-achievements'
import { Skeleton } from '@/components/ui/skeleton'
import { Alert } from '@/components/ui/alert'
import { Badge } from '@/components/ui/badge'
import { Card } from '@/components/ui/card'
import { Progress } from '@/components/ui/progress'
import { SideSheetBody } from '@/components/ui/sheet'
import { Tabs, TabsContent, TabsList, TabsTrigger } from '@/components/ui/tabs'
import { useState } from 'react'
import { useAtom, useAtomValue, useSetAtom } from 'jotai'
import { Check, Compass, FileUp, GraduationCap, ListChecks, Sparkles } from 'lucide-react'
import { Button } from '@/components/ui/button'
import { cn } from '@/lib/utils'
import { localeSentenceJoin, sectionTitle, m, routeLabel, type Lang } from './i18n'
import { schoolClearLabel } from './school-label'
import { countSchoolClears } from '@clannad/core/progress'
import { ProgressTab, saveImportNote } from './progress-panel'
import type { CompanionModel, PlannerControls, ProgressControls, SaveControls } from './companion-model'
import type { PlannerDomain, TargetGroup } from './planner-domain'

export type CompanionBundle = {
  PlannerTab: typeof import('./companion-panel').PlannerTab
  domain: PlannerDomain
}
import { droppedSaves } from './save-files'
import { AFTER_STORY_CLEAR_FLAGS, countOrbs, setOrbCount, setSchoolClears } from '@clannad/core/save'
import { importSaveAtom, resetProgressAtom, saveBusyAtom, saveErrorAtom, saveReportAtom } from './save-actions'
import {
  companionTabAtom,
  lastSaveSyncAtom,
  plannerChecklistAtom,
  plannerHistoryAtom,
  plannerOverlayAtom,
  plannerReplayAtom,
  plannerTargetAtom,
  progressAtom,
  type CompanionTab,
} from './state'

type GuideCompanionProps = Pick<
  PlannerControls,
  'focus' | 'plan' | 'onJumpStep' | 'nodeIndex' | 'savePoints' | 'steamMenus'
> & {
  lang: Lang
  companion?: CompanionBundle
  retry?: () => void
}

export function GuideCompanion({ lang, companion, retry, ...navigation }: GuideCompanionProps) {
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
    onImportSave: useSetAtom(importSaveAtom),
    onResetProgress: useSetAtom(resetProgressAtom),
  }
  return (
    <CompanionTabs
      lang={lang}
      companion={companion}
      retry={retry}
      tab={tab}
      onTabChange={onTabChange}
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
  lang,
  tab,
  onTabChange,
  companion,
  planner,
  tracking,
  save,
  retry,
  initialGroup = 'ending',
}: {
  lang: Lang
  tab: CompanionTab
  onTabChange: (next: CompanionTab) => void
  companion?: CompanionBundle
  planner: PlannerControls
  tracking: ProgressControls
  save: SaveControls
  initialGroup?: TargetGroup
  retry?: () => void
}) {
  const { progress, update } = tracking
  const { nodeIndex: index, target, onTarget, history, onHistory, onOverlay } = planner
  const domain = companion?.domain
  const achievement = getSteamAchievement(target)
  const chosen = achievement ?? domain?.plannerTargets.find((item) => item.id === target)
  const orbCount = countOrbs(progress)
  const locale = { locale: lang }
  const [dragging, setDragging] = useState(false)
  const schoolClearsCount = countSchoolClears(progress)
  const afterStoryUnlocked = schoolClearsCount >= AFTER_STORY_CLEAR_FLAGS.length
  const [query, setQuery] = useState('')
  const [filter, setFilter] = useState<'all' | 'good' | 'bad' | 'incomplete'>('all')
  const [categoryTab, setCategoryTab] = useState<TargetGroup>(initialGroup)
  const labels = variantChoiceLabels(planner.steamMenus?.menus ?? [], planner.plan?.path ?? [], history.current)
  const displayTitle = (id: string) => {
    return labels.get(id) ?? index?.get(id)?.text ?? id
  }
  const chapterTitle = (section: string) =>
    section.includes('/') ? sectionTitle(lang, section) : routeLabel(lang, section)
  const schoolLabel = (id: string) =>
    schoolClearLabel(
      id,
      domain?.plannerClears,
      domain?.pathPlanner.sectionOf,
      (section) => routeLabel(lang, section),
      displayTitle,
    )

  const choose = (id: string, group?: TargetGroup, start?: string) => {
    const next = getSteamAchievement(id)
    const item = domain?.plannerTargets.find((entry) => entry.id === (id || target))
    setCategoryTab(
      group ?? (next || (!id && achievement) ? 'achievement' : domain && item ? domain.groupOf(item) : categoryTab),
    )
    setQuery('')
    setFilter('all')
    onHistory({ school: history.school, start })
    if (id !== target) planner.setReplayTarget('')
    onTarget(id)
    if (id) onOverlay(!next || next.kind === 'target')
    onTabChange('plan')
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
    choose,
    onJumpStep: planner.onJumpStep,
    onToggle: (key) =>
      update((old) => {
        const item = getSteamAchievement(key)
        if (item && domain) return domain.toggleAchievement(old, item)
        if (domain) return domain.toggleProgress(old, key)
        return old.includes(key) ? old.filter((k) => k !== key) : [...old, key]
      }),
    onOrbCountChange: (next) => update((old) => setOrbCount(old, next)),
    markSchool: (marked) => {
      if (domain) update((old) => setSchoolClears(old, marked, domain.orbKeys))
    },
  }

  return (
    <Tabs
      value={tab}
      onValueChange={(value) => onTabChange(value as CompanionTab)}
      className={cn(
        'companion-panel min-h-0 flex-1 text-[0.84rem] transition-colors',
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
      {/* Two primary tabs in a fixed flex slot above the scrollable body */}
      <div
        data-companion-tablist-bar
        className="shrink-0 border-b border-[var(--border-soft)] bg-white px-5 py-2 guide-mobile:px-3 guide-mobile:py-1.5"
      >
        <TabsList aria-label={m.ui_companion_title({}, locale)}>
          {(
            [
              ['plan', Compass, m.ui_companion_tab_plan],
              ['progress', ListChecks, m.ui_companion_tab_progress],
            ] as const
          ).map(([value, Icon, label]) => (
            <TabsTrigger key={value} value={value} data-companion-tab={value}>
              <Icon size={14} strokeWidth={2} aria-hidden="true" />
              <span>{label({}, locale)}</span>
            </TabsTrigger>
          ))}
        </TabsList>
      </div>

      {dragging && tab === 'plan' && (
        <div className="shrink-0 px-5 pt-2 guide-mobile:px-3">
          <Alert variant="warm">
            {localeSentenceJoin(lang, [m.ui_save_import_hint({}, locale), saveImportNote(model)])}
          </Alert>
        </div>
      )}

      <SideSheetBody flush className="flex flex-col gap-2 pt-2 guide-mobile:gap-1 guide-mobile:pt-1.5">
        {!(chosen && tab === 'plan') && (
          <Card variant="warm" className="companion-summary flex flex-wrap items-center gap-2.5 p-3">
            <div className="grid min-w-0 flex-1 basis-36 gap-2 text-xs font-medium tabular-nums">
              <div className="grid gap-1">
                <span className="flex items-center gap-1 text-[#754911]" data-summary-orbs={orbCount}>
                  <Sparkles size={13} aria-hidden="true" />
                  {m.ui_light_orbs({}, locale)}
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
            {tab === 'plan' && (
              <Button size="sm" variant="mast" onClick={() => onTabChange('progress')}>
                <FileUp size={13} aria-hidden="true" />
                {m.ui_companion_import_save({}, locale)}
              </Button>
            )}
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
          className="planner-panel min-w-0 space-y-2 guide-mobile:space-y-1"
          data-active-target={chosen?.id}
          data-plan-status={planner.plan?.status ?? 'idle'}
        >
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
              picker={{ group: categoryTab, query, setQuery, filter, setFilter }}
              onTabChange={onTabChange}
            />
          )}
        </TabsContent>
        <TabsContent value="progress" className="progress-panel flex min-w-0 flex-col gap-4">
          <ProgressTab model={model} save={save} dragging={dragging} />
        </TabsContent>
      </SideSheetBody>
    </Tabs>
  )
}
