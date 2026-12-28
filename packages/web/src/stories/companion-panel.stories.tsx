import { useMemo, useState } from 'react'
import type { Meta, StoryObj } from '@storybook/react-vite'
import { RouterContextProvider } from '@tanstack/react-router'
import { storyRouter } from './node-example-loader'
import { SideSheet } from '@/components/ui/sheet'
import { PlannerTab } from '@/companion-panel'
import { loadNodeIndex } from '@/data'
import { useAsyncResource } from '@/use-async-resource'
import { CompanionTabs } from '@/companion-tabs'
import { loadPlannerDomain } from '@/planner-domain'
import type { LoadedSaveReport, SaveImportError } from '@/save-actions'
import { m, type Lang } from '@/i18n'
import type { RunHistory } from '@clannad/core/path-planner'
import {
  AFTER_STORY_CLEAR_FLAGS,
  PLANNER_CLEAR_FLAGS,
  plannerClearKey,
  saveChanges,
  setOrbCount,
} from '@clannad/core/save'
import type { CompanionTab } from '@/state'
import { storyLocale } from './story-locale'

const GLOBAL_REPORT: LoadedSaveReport = {
  fileName: 'global.sav',
  folder: { name: 'savedata_zh', count: 1, slots: [], hasReadSav: false },
  kind: 'global',
  facts: [
    { key: 'orbs', value: '13' },
    { key: 'master', value: 'true' },
    { key: 'hit64', value: 'true' },
  ],
  import: {
    inspectOnly: false,
    orbs: 13,
    events: ['Master', '64HIT'],
  },
  sync: {
    orbsBefore: 6,
    orbsAfter: 13,
    orbsChanged: true,
    clearedTotal: 14,
    schoolClearsCount: 12,
    clearsChanged: true,
    targetsChanged: false,
    verifiedTargets: 0,
    clearedTargetIds: [],
    addedEvents: ['64HIT'],
    anyChange: true,
  },
}

const BLANK_GLOBAL_REPORT: LoadedSaveReport = {
  fileName: 'global.sav',
  folder: { name: 'savedata_zh', count: 1, slots: [], hasReadSav: false },
  kind: 'global',
  facts: [
    { key: 'orbs', value: '0' },
    { key: 'master', value: 'false' },
    { key: 'hit64', value: 'false' },
  ],
  import: {
    inspectOnly: false,
    orbs: 0,
    events: [],
    clears: PLANNER_CLEAR_FLAGS.map((flag) => ({ flag, cleared: false })),
  },
  sync: {
    orbsBefore: 0,
    orbsAfter: 0,
    orbsChanged: false,
    clearedTotal: 0,
    schoolClearsCount: 0,
    clearsChanged: false,
    targetsChanged: false,
    verifiedTargets: 0,
    clearedTargetIds: [],
    addedEvents: [],
    anyChange: false,
  },
}

const SLOT_REPORT: LoadedSaveReport = {
  fileName: '0000.sav',
  folder: {
    name: 'savedata_zh',
    count: 1,
    hasReadSav: false,
    slots: [
      {
        fileName: '0000.sav',
        savedAt: '2026-12-06 21:30',
        title: '4月20日',
        scene: 'seen0420',
        slotSectionId: 'public/apr-20',
        timestamp: Date.UTC(2026, 11, 6, 21, 30),
      },
    ],
  },
  kind: 'slot',
  facts: [],
  import: {
    inspectOnly: true,
    events: [],
  },
}

function CompanionSheetDemo({
  lang,
  hints = false,
  initialTab = 'plan',
  achievements = false,
  previewOrb,
  initialTarget = '',
  initialOrbs = 6,
  initialProgress = ['Master'],
  saveError = null,
  saveReport = null,
  minHeight = 820,
}: {
  lang: Lang
  hints?: boolean
  initialTab?: CompanionTab
  achievements?: boolean
  previewOrb?: string
  initialTarget?: string
  initialOrbs?: number
  initialProgress?: string[]
  saveError?: SaveImportError | null
  saveReport?: LoadedSaveReport | null
  minHeight?: number
}) {
  const { value: nodeIndex } = useAsyncResource(loadNodeIndex, lang)
  const { value: domain } = useAsyncResource(loadPlannerDomain, 'planner')
  const [tab, setTab] = useState<CompanionTab>(initialTab)
  const [target, setTarget] = useState(initialTarget)
  const [progress, setProgress] = useState<string[]>(() => setOrbCount(initialProgress, initialOrbs))
  const [history, setHistory] = useState<RunHistory>({})
  const [overlay, setOverlay] = useState(true)
  const [replayTarget, setReplayTarget] = useState('')
  const [checked, setChecked] = useState<string[]>([])
  const replay = replayTarget === target
  const plan = useMemo(
    () => (target && domain ? domain.buildActivePlan(target, progress, history, replay) : undefined),
    [domain, target, progress, history, replay],
  )
  const companion = useMemo(() => (domain ? { PlannerTab, domain } : undefined), [domain])

  return (
    <div style={{ position: 'relative', minHeight, background: 'var(--bg-page)' }}>
      <SideSheet
        scrollable={false}
        label={m.ui_companion_title({}, { locale: lang })}
        closeLabel={m.ui_companion_close({}, { locale: lang })}
        onClose={() => {}}
      >
        <CompanionTabs
          lang={lang}
          tab={tab}
          initialGroup={achievements ? 'achievement' : undefined}
          initialPreview={previewOrb ? { id: previewOrb, query: '', filter: 'all' } : undefined}
          onTabChange={setTab}
          companion={companion}
          tracking={{ progress, update: setProgress }}
          planner={{
            savePoints:
              hints && nodeIndex && domain
                ? domain.savePointsForGuide(
                    new Set(progress),
                    nodeIndex,
                    lang,
                    plan
                      ? { plan, full: !history.start, replay, current: history.current }
                      : { school: history.school },
                  )
                : undefined,
            nodeIndex,
            focus: '',
            target,
            onTarget: setTarget,
            plan,
            history,
            onHistory: setHistory,
            onJumpStep: () => {},
            sectionId: 'public/apr-18',
            readingNode: 'apr18_0290',
            onViewChart: () => {},
            overlay,
            onOverlay: setOverlay,
            replayTarget,
            setReplayTarget,
            checked,
            setChecked,
          }}
          save={{
            lastSync: null,
            saveBusy: false,
            saveError,
            saveReport,
            review:
              saveReport && !saveReport.import.inspectOnly && !saveReport.sync
                ? {
                    report: saveReport,
                    school: history.school,
                    changes: saveChanges(progress, history.school, saveReport.import),
                  }
                : null,
            onApply: () => {},
            onFindScene: () => {},
            onImportSave: () => {},
            onResetProgress: () => {
              setProgress([])
              setHistory({})
              setReplayTarget('')
              setChecked([])
            },
          }}
        />
      </SideSheet>
    </div>
  )
}

const meta = {
  title: 'Guide/CompanionPanel',
  decorators: [
    (Story) => (
      <RouterContextProvider router={storyRouter}>
        <Story />
      </RouterContextProvider>
    ),
  ],
  parameters: {
    layout: 'fullscreen',
  },
} satisfies Meta

export default meta
type Story = StoryObj<typeof meta>

export const RoutePlanIdle: Story = {
  render: (_args, { globals }) => <CompanionSheetDemo lang={storyLocale(globals)} initialTab="plan" />,
}

export const NewGuide: Story = {
  render: (_args, { globals }) => (
    <CompanionSheetDemo lang={storyLocale(globals)} initialOrbs={0} initialProgress={[]} />
  ),
}

export const RoutePlanActive: Story = {
  render: (_args, { globals }) => (
    <CompanionSheetDemo lang={storyLocale(globals)} initialTab="plan" initialTarget="kotomi_0950" />
  ),
}

export const CrossRoutePreview: Story = {
  render: (_, { globals }) => (
    <CompanionSheetDemo lang={storyLocale(globals)} initialTarget="kotomi_0950" previewOrb="tomoyo_0930" />
  ),
}

export const GlobalSaveImported: Story = {
  render: (_args, { globals }) => (
    <CompanionSheetDemo
      lang={storyLocale(globals)}
      initialTab="progress"
      initialOrbs={13}
      initialProgress={['Master', '64HIT', ...AFTER_STORY_CLEAR_FLAGS.map(plannerClearKey)]}
      saveReport={GLOBAL_REPORT}
      minHeight={900}
    />
  ),
}

export const ReviewLocalConflict: Story = {
  render: (_args, { globals }) => (
    <CompanionSheetDemo
      lang={storyLocale(globals)}
      initialTab="progress"
      initialOrbs={8}
      saveReport={{
        fileName: 'global.sav',
        folder: { name: 'savedata_zh', count: 1, slots: [], hasReadSav: false },
        kind: 'global',
        facts: [
          { key: 'orbs', value: '5' },
          { key: 'master', value: 'false' },
        ],
        import: { inspectOnly: false, orbs: 5, events: [], eventStates: [{ key: 'Master', unlocked: false }] },
      }}
    />
  ),
}

export const BlankGlobalSave: Story = {
  render: (_args, { globals }) => (
    <CompanionSheetDemo
      lang={storyLocale(globals)}
      initialTab="progress"
      initialOrbs={0}
      initialProgress={[]}
      saveReport={BLANK_GLOBAL_REPORT}
      minHeight={860}
    />
  ),
}

export const SlotSaveInspected: Story = {
  render: (_args, { globals }) => (
    <CompanionSheetDemo
      lang={storyLocale(globals)}
      initialTab="progress"
      initialOrbs={4}
      initialProgress={[]}
      saveReport={SLOT_REPORT}
      minHeight={840}
    />
  ),
}

export const InvalidSaveError: Story = {
  render: (_args, { globals }) => (
    <CompanionSheetDemo
      lang={storyLocale(globals)}
      initialTab="progress"
      initialOrbs={2}
      initialProgress={[]}
      saveError="unreadable"
    />
  ),
}

export const SteamAchievements: Story = {
  render: (_, { globals }) => (
    <CompanionSheetDemo lang={storyLocale(globals)} achievements initialProgress={['clear:2']} />
  ),
}

export const JetSaito: Story = {
  render: (_, { globals }) => <CompanionSheetDemo lang={storyLocale(globals)} initialTarget="ACH_JET_SAITOU" />,
}

export const AllAchievements: Story = {
  render: (_, { globals }) => <CompanionSheetDemo lang={storyLocale(globals)} initialTarget="ACH_SCENARIO_CLEAR" />,
}

export const April28Save: Story = {
  render: (_, { globals }) => <CompanionSheetDemo lang={storyLocale(globals)} initialTarget="fujibayashi_0680" hints />,
}

export const April28Return: Story = {
  render: (_, { globals }) => (
    <CompanionSheetDemo
      lang={storyLocale(globals)}
      initialTarget="fujibayashi_0680"
      initialProgress={['fujibayashi_0490']}
      hints
    />
  ),
}
