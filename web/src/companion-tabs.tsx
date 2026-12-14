import { Tabs, TabsContent, TabsList, TabsTrigger } from '@/components/ui/tabs'
import { useEffect, useState } from 'react'
import { useAtom, useAtomValue, useSetAtom } from 'jotai'
import { Check, Compass, FileUp, ListChecks, Sparkles } from 'lucide-react'
import { Button } from '@/components/ui/button'
import { cn } from '@/lib/utils'
import { coreValue, m, routeLabel, type Lang } from './i18n'
import { loadNodeIndex } from './data'
import { maskNodeTitle } from './ending-meta'
import { ProgressTab } from './progress-panel'
import type { CompanionModel, PlannerControls, ProgressControls, SaveControls } from './companion-model'
import type { TargetGroup } from './planner-domain'
import { droppedSaves } from './save-files'
import { AFTER_STORY_CLEAR_FLAGS, countOrbs, plannerClearKey, setOrbCount, setSchoolClears } from './save'
import { importSaveAtom, resetProgressAtom, saveBusyAtom, saveErrorAtom, saveReportAtom } from './save-actions'
import {
  companionTabAtom, lastSaveSyncAtom, plannerChecklistAtom, plannerHistoryAtom,
  plannerOverlayAtom, plannerReplayAtom, plannerTargetAtom, progressAtom, spoilerShieldAtom,
  type CompanionTab,
} from './state'

type GuideCompanionProps = Pick<PlannerControls, 'focus' | 'plan' | 'onJumpStep' | 'initialNodeIndex'> & {
  lang: Lang
  companion?: typeof import('./companion-panel')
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
  const spoilerShield = useAtomValue(spoilerShieldAtom)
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
        ...navigation, target, onTarget, history, onHistory, overlay, onOverlay,
        replayTarget, setReplayTarget, checked, setChecked, spoilerShield,
      }}
    />
  )
}

export function CompanionTabs({
  lang, tab, onTabChange, companion, planner, tracking, save, retry,
}: {
  lang: Lang
  tab: CompanionTab
  onTabChange: (next: CompanionTab) => void
  companion?: typeof import('./companion-panel')
  planner: PlannerControls
  tracking: ProgressControls
  save: SaveControls
  retry?: () => void
}) {
  const { progress, update } = tracking
  const { initialNodeIndex, target, onTarget, history, onHistory, onOverlay, spoilerShield } = planner
  const domain = companion?.domain
  const chosen = domain?.plannerTargets.find(item => item.id === target)
  const orbCount = countOrbs(progress)
  const locale = { locale: lang }
  const [dragging, setDragging] = useState(false)
  const schoolClearsCount = AFTER_STORY_CLEAR_FLAGS.filter((flag) =>
    progress.includes(plannerClearKey(flag)),
  ).length
  const afterStoryUnlocked = schoolClearsCount >= AFTER_STORY_CLEAR_FLAGS.length
  const [query, setQuery] = useState('')
  const [filter, setFilter] = useState<'all' | 'good' | 'bad' | 'incomplete'>('all')
  const [labels, setLabels] = useState<
    { lang: Lang; index: Awaited<ReturnType<typeof loadNodeIndex>> } | undefined
  >(() => (initialNodeIndex ? { lang, index: initialNodeIndex } : undefined))
  const [error, setError] = useState(false)
  const [categoryTab, setCategoryTab] = useState<TargetGroup>('ending')
  const index = labels?.lang === lang ? labels.index : initialNodeIndex
  useEffect(() => {
    if (!domain || initialNodeIndex) return
    let current = true
    setError(false)
    loadNodeIndex(lang).then(
      (next) => {
        if (current) setLabels({ lang, index: next })
      },
      () => {
        if (current) setError(true)
      },
    )
    return () => {
      current = false
    }
  }, [domain, lang, initialNodeIndex])

  const rawText = (id: string) => (index && index.get(id)?.text) || id
  const displayTitle = (id: string) => maskNodeTitle(id, rawText(id), lang, spoilerShield)
  const chapterTitle = (section: string) =>
    section.includes('/')
      ? coreValue(lang, 'section.' + section + '.title', section)
      : routeLabel(lang, section)
  const schoolLabel = (id: string) => {
    if ([1, 31, 15, 30].some((flag) => domain?.plannerClears[flag] === id)) return displayTitle(id)
    return domain ? routeLabel(lang, domain.pathPlanner.sectionOf(id)) : displayTitle(id)
  }

  const choose = (id: string, group?: TargetGroup) => {
    const item = domain?.plannerTargets.find(entry => entry.id === id) ?? chosen
    setCategoryTab(group ?? (domain && item ? domain.groupOf(item) : categoryTab))
    setQuery('')
    setFilter('all')
    onHistory(history.school ? { school: history.school } : {})
    if (id !== target) planner.setReplayTarget('')
    onTarget(id)
    if (id) onOverlay(true)
    onTabChange('plan')
  }

  const model: CompanionModel = {
    lang, domain, progress, orbCount, schoolClearsCount, indexReady: Boolean(index),
    displayTitle, chapterTitle, schoolLabel, choose, onJumpStep: planner.onJumpStep,
    onToggle: key => update(old => domain
      ? domain.toggleProgress(old, key)
      : old.includes(key) ? old.filter(k => k !== key) : [...old, key]),
    onOrbCountChange: next => update(old => setOrbCount(old, next)),
    markSchool: marked => {
      if (domain) update(old => setSchoolClears(old, marked, domain.orbKeys))
    },
  }

  return (
    <Tabs
      value={tab}
      onValueChange={value => onTabChange(value as CompanionTab)}
      className={cn(
        'companion-panel flex min-h-full min-w-0 flex-col gap-2 pt-2 text-[0.84rem] guide-mobile:gap-1 guide-mobile:pt-0 transition-colors',
        dragging && 'rounded-xl ring-2 ring-[var(--accent-gold)] ring-offset-2',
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
      {dragging && tab === 'plan' && (
        <p className="sticky top-0 z-10 bg-amber-50 p-2 text-xs text-amber-950">
          {m.ui_save_import_hint({}, locale)} {m.ui_save_import_merge_note({}, locale)}
        </p>
      )}
      {!(chosen && tab === 'plan') && (
        <div className="companion-summary flex min-h-10 items-center justify-between gap-2 rounded-xl border border-[var(--border-soft)] bg-[linear-gradient(135deg,#fffef9_0%,#f4f9fe_100%)] px-3 py-2">
          <div className="flex min-w-0 flex-wrap items-center gap-x-2 gap-y-1">
            <span
              className="inline-flex items-center gap-1 text-[0.8rem] font-semibold tabular-nums text-[#9c6510]"
              data-summary-orbs={orbCount}
            >
              <Sparkles size={13} strokeWidth={2.2} aria-hidden="true" />
              <span>{orbCount}/13</span>
            </span>
            <span className="text-[var(--border-strong)]" aria-hidden="true">
              ·
            </span>
            {afterStoryUnlocked ? (
              <span className="inline-flex items-center gap-1 rounded-full border border-[#e7cb85] bg-[#fdf3d7] px-2 py-0.5 text-[0.72rem] font-semibold text-[#8a580e]">
                <Check size={11} strokeWidth={2.6} aria-hidden="true" />
                <span>{m.ui_companion_after_unlocked({}, locale)}</span>
              </span>
            ) : (
              <span className="text-[0.78rem] font-medium tabular-nums text-[var(--ink-secondary)]">
                {m.ui_companion_school_progress({ count: schoolClearsCount }, locale)}
              </span>
            )}
          </div>
          {tab === 'plan' && (
            <Button size="sm" variant="outline" onClick={() => onTabChange('progress')}>
              <FileUp size={13} aria-hidden="true" />
              {m.ui_companion_import_save({}, locale)}
            </Button>
          )}
        </div>
      )}

      {/* Two primary tabs */}
      <div className="sticky top-0 z-[2] -mx-5 bg-white px-5 py-1 guide-mobile:-mx-3 guide-mobile:px-3">
        <TabsList
          aria-label={m.ui_companion_title({}, locale)}
          className="grid grid-cols-2 gap-1 rounded-xl border border-[var(--border-soft)] bg-[#f1f6fb] p-1"
        >
          {([
            ['plan', Compass, m.ui_companion_tab_plan],
            ['progress', ListChecks, m.ui_companion_tab_progress],
          ] as const).map(([value, Icon, label]) => (
            <TabsTrigger
              key={value}
              value={value}
              data-companion-tab={value}
              className="inline-flex items-center justify-center gap-1.5 rounded-lg px-2.5 py-1.5 text-[0.8rem] font-semibold transition-colors duration-100 motion-reduce:transition-none aria-selected:bg-white aria-selected:text-[var(--accent-sky-deep)] aria-selected:shadow-xs data-[state=inactive]:text-[var(--ink-secondary)] data-[state=inactive]:hover:text-[var(--ink-primary)]"
            >
              <Icon size={14} strokeWidth={2} aria-hidden="true" />
              <span>{label({}, locale)}</span>
            </TabsTrigger>
          ))}
        </TabsList>
      </div>

      <TabsContent
        value="plan"
        className="planner-panel min-w-0 space-y-2 guide-mobile:space-y-1"
        data-active-target={chosen?.id}
        data-plan-status={planner.plan?.status ?? 'idle'}
      >
        {retry ? (
          <>
            <p role="alert" className="m-0 text-xs text-rose-800">
              {m.ui_planner_offline({}, locale)}
            </p>
            <Button type="button" variant="outline" size="sm" onClick={retry}>
              {m.ui_planner_retry({}, locale)}
            </Button>
          </>
        ) : !companion || !index ? (
          <p role={error ? 'alert' : 'status'}>
            {(error ? m.ui_load_failed : m.ui_plan_loading)({}, locale)}
          </p>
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
    </Tabs>
  )
}
