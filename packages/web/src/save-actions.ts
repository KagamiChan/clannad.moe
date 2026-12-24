import { atom } from 'jotai'
import { MultipleSaveEditionsError, readSaves, type SaveSource } from './save-files'
import {
  applySaveImport,
  applySchoolHistoryImport,
  reviewedSaveImport,
  saveChanges,
  summarizeSaveSync,
  type SaveChange,
  type SaveReport,
  type SaveSyncSummary,
} from '@clannad/core/save'
import {
  lastSaveSyncAtom,
  latestPlannerHistory,
  latestProgress,
  plannerChecklistAtom,
  plannerHistoryAtom,
  plannerReplayAtom,
  progressAtom,
} from './state'

export type LoadedSaveReport = SaveReport & {
  fileName: string
  folder?: Awaited<ReturnType<typeof readSaves>>['folder']
  sync?: SaveSyncSummary
  kept?: SaveChange[]
}

const saveRequestSeqAtom = atom(0)
export const saveReportAtom = atom<LoadedSaveReport | null>(null)
export type SaveImportError = 'multipleEditions' | 'unreadable' | 'changed'
export const saveErrorAtom = atom<SaveImportError | null>(null)
export const saveBusyAtom = atom(false)

export const resetProgressAtom = atom(null, (get, set) => {
  set(saveRequestSeqAtom, get(saveRequestSeqAtom) + 1)
  set(saveBusyAtom, false)
  set(lastSaveSyncAtom, null)
  set(plannerReplayAtom, '')
  set(progressAtom, [])
  set(plannerHistoryAtom, {})
  set(plannerChecklistAtom, [])
  set(saveReportAtom, null)
  set(saveErrorAtom, null)
})

export const importSaveAtom = atom(null, async (get, set, source: SaveSource) => {
  const seq = get(saveRequestSeqAtom) + 1
  set(saveRequestSeqAtom, seq)
  set(saveErrorAtom, null)
  set(saveBusyAtom, true)
  try {
    const { report, fileName, folder } = await readSaves(source)
    if (get(saveRequestSeqAtom) !== seq) return
    set(saveReportAtom, { ...report, fileName, folder })
  } catch (error) {
    if (get(saveRequestSeqAtom) !== seq || (error instanceof DOMException && error.name === 'AbortError')) return
    set(saveReportAtom, null)
    set(saveErrorAtom, error instanceof MultipleSaveEditionsError ? 'multipleEditions' : 'unreadable')
  } finally {
    if (get(saveRequestSeqAtom) === seq) set(saveBusyAtom, false)
  }
})

export type SaveReview = { report: LoadedSaveReport; changes: SaveChange[] }

export const saveReviewAtom = atom((get): SaveReview | null => {
  const report = get(saveReportAtom)
  if (!report || report.import.inspectOnly || report.sync) return null
  return { report, changes: saveChanges(get(progressAtom), get(plannerHistoryAtom).school, report.import) }
})

export const applyReviewedSaveAtom = atom(null, (get, set, review: SaveReview, accepted: ReadonlySet<string>) => {
  const { report, changes } = review
  if (get(saveBusyAtom) || get(saveReportAtom) !== report || report.sync || report.import.inspectOnly) return
  const current = latestProgress(get(progressAtom))
  const history = latestPlannerHistory(get(plannerHistoryAtom))
  // A storage event from a second tab may still be queued. Never accept
  // a newly discovered removal on the strength of an older preview.
  if (JSON.stringify(saveChanges(current, history.school, report.import)) !== JSON.stringify(changes)) {
    set(saveErrorAtom, 'changed')
    return
  }
  const kept = changes.filter((change) => change.conflict && !accepted.has(change.key))
  if (kept.length === changes.length) return
  const selected = reviewedSaveImport(report.import, new Set(kept.map((change) => change.key)))
  const next = applySaveImport(current, selected)
  const school = applySchoolHistoryImport(history.school, selected)
  const sync = summarizeSaveSync(current, next, report.import, history.school, school)
  set(saveErrorAtom, null)
  set(plannerReplayAtom, '')
  if (school !== history.school) {
    if (school) set(plannerHistoryAtom, { ...history, school })
    else {
      const { school: _school, ...rest } = history
      set(plannerHistoryAtom, rest)
    }
  }
  set(progressAtom, next)
  if (sync.orbsAfter !== undefined && sync.schoolClearsCount !== undefined && sync.clearedTotal !== undefined) {
    set(lastSaveSyncAtom, {
      fileName: report.fileName,
      syncedAt: Date.now(),
      orbs: sync.orbsAfter,
      schoolClears: sync.schoolClearsCount,
    })
  }
  set(saveReportAtom, { ...report, import: selected, sync, kept })
})
