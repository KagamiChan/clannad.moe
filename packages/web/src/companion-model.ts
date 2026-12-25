import type { NodeIndexEntry } from '@clannad/core/types'
import type { ActiveSavePoints } from './save-points'
import type { Lang } from './i18n'
import type { RunHistory } from '@clannad/core/path-planner'
import type { PlannerDomain, TargetGroup } from './planner-domain'
import type { LoadedSaveReport, SaveImportError, SaveReview } from './save-actions'
import type { SaveSource } from './save-files'
import type { SteamMenus } from './data'
import type { CompanionTab, SaveSync } from './state'

export type SaveControls = {
  lastSync: SaveSync | null
  onResetProgress: () => void
  saveBusy: boolean
  saveError: SaveImportError | null
  saveReport: LoadedSaveReport | null
  review: SaveReview | null
  onApply: (review: SaveReview, accepted: ReadonlySet<string>) => void
  onFindScene: () => void
  onImportSave: (source: SaveSource) => void | Promise<void>
}

export type PlannerControls = {
  savePoints?: ActiveSavePoints
  focus: string
  sectionId: string
  readingNode?: string
  target: string
  onTarget: (id: string) => void
  plan?: ReturnType<PlannerDomain['buildActivePlan']>
  history: RunHistory
  onHistory: (next: RunHistory) => void
  onJumpStep: (section: string, id: string) => void
  onViewChart: () => void
  overlay: boolean
  onOverlay: (show: boolean) => void
  nodeIndex: ReadonlyMap<string, NodeIndexEntry> | undefined
  steamMenus?: SteamMenus
  replayTarget: string
  setReplayTarget: (id: string) => void
  checked: string[]
  setChecked: (ids: string[]) => void
}

export type ProgressControls = {
  progress: string[]
  update: (change: (old: string[]) => string[]) => void
}

export type CompanionModel = {
  lang: Lang
  domain?: PlannerDomain
  progress: string[]
  orbCount: number
  schoolClearsCount: number
  nodeIndex: PlannerControls['nodeIndex']
  displayTitle: (id: string) => string
  chapterTitle: (section: string) => string
  schoolLabel: (id: string) => string
  browse: (group?: TargetGroup | 'next') => void
  choose: (id: string, from?: 'entry' | 'focus') => void
  onToggle: (key: string) => void
  markSchool: (marked: boolean) => void
  onOrbCountChange: (next: number) => void
  onJumpStep: PlannerControls['onJumpStep']
}

export type OrbPreview = { id: string; query: string; filter: PickerState['filter'] }

export type PickerState = {
  home: boolean
  preview?: string
  setPreview: (id: string | undefined) => void
  group: TargetGroup
  query: string
  setQuery: (value: string) => void
  filter: 'all' | 'good' | 'bad' | 'incomplete'
  setFilter: (value: PickerState['filter']) => void
}

export type PlannerTabProps = {
  model: CompanionModel
  planner: PlannerControls
  picker: PickerState | undefined
  onTabChange: (next: CompanionTab) => void
}

export const linkClass =
  'rounded text-left font-medium text-[var(--accent-sky-deep)] underline decoration-[var(--accent-sky-border)] underline-offset-2 wrap-anywhere hover:decoration-current'

export const pivotClass =
  'inline-flex shrink-0 items-center rounded-full bg-[var(--accent-sky-soft)] px-2.5 py-0.5 text-xs font-medium text-[var(--accent-sky-deep)] transition-colors hover:bg-[var(--accent-sky-border)]'
