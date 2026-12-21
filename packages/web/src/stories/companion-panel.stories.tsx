import { useMemo, useState } from 'react'
import type { Meta, StoryObj } from '@storybook/react-vite'
import { SideSheet } from '@/components/ui/sheet'
import * as companion from '@/companion-panel'
import { loadNodeIndex } from '@/data'
import { useAsyncResource } from '@/use-async-resource'
import { CompanionTabs } from '@/companion-tabs'
import { buildActivePlan, savePointsForGuide } from '@/planner-domain'
import type { LoadedSaveReport, SaveImportError } from '@/save-actions'
import { m, type Lang } from '@/i18n'
import type { RunHistory } from '@clannad/core/path-planner'
import { AFTER_STORY_CLEAR_FLAGS, PLANNER_CLEAR_FLAGS, plannerClearKey, setOrbCount } from '@clannad/core/save'
import type { CompanionTab } from '@/state'
import { storyLocale } from './story-locale'

const GLOBAL_REPORT: LoadedSaveReport = {
  fileName: 'global.sav',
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
  kind: 'slot',
  facts: [
    { key: 'savedAt', value: '2026-12-06 21:30' },
    { key: 'title', value: '4月20日' },
    { key: 'scene', value: 'seen0420' },
  ],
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
  shield = true,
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
  shield?: boolean
  initialTarget?: string
  initialOrbs?: number
  initialProgress?: string[]
  saveError?: SaveImportError | null
  saveReport?: LoadedSaveReport | null
  minHeight?: number
}) {
  const { value: nodeIndex } = useAsyncResource(loadNodeIndex, lang)
  const [tab, setTab] = useState<CompanionTab>(initialTab)
  const [target, setTarget] = useState(initialTarget)
  const [progress, setProgress] = useState<string[]>(() => setOrbCount(initialProgress, initialOrbs))
  const [history, setHistory] = useState<RunHistory>({})
  const [overlay, setOverlay] = useState(true)
  const [replayTarget, setReplayTarget] = useState('')
  const [checked, setChecked] = useState<string[]>([])
  const replay = replayTarget === target
  const plan = useMemo(
    () => (target ? buildActivePlan(target, progress, history, replay) : undefined),
    [target, progress, history, replay],
  )

  return (
    <div style={{ position: 'relative', minHeight, background: 'var(--bg-page)' }}>
      <SideSheet
        className="guide-desktop:max-w-[340px]"
        flush
        label={m.ui_companion_title({}, { locale: lang })}
        closeLabel={m.ui_close({}, { locale: lang })}
        onClose={() => {}}
      >
        <CompanionTabs
          lang={lang}
          tab={tab}
          initialGroup={achievements ? 'achievement' : 'ending'}
          onTabChange={setTab}
          companion={companion}
          tracking={{ progress, update: setProgress }}
          planner={{
            savePoints:
              hints && nodeIndex
                ? savePointsForGuide(
                    new Set(progress),
                    nodeIndex,
                    lang,
                    shield,
                    target ? { plan, full: !history.start } : { school: history.school },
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
            overlay,
            onOverlay: setOverlay,
            spoilerShield: shield,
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
    <CompanionSheetDemo lang={storyLocale(globals)} initialTab="plan" initialTarget="misae_0140" />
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
  render: (_, { globals }) => (
    <CompanionSheetDemo lang={storyLocale(globals)} initialTarget="ACH_JET_SAITOU" shield={false} />
  ),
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
