import { atom } from 'jotai'
import { MultipleSaveEditionsError, readSaves, type SaveSource } from './save-files'
import {
  applySaveImport,
  applySchoolHistoryImport,
  summarizeSaveSync,
  type SaveReport,
  type SaveSyncSummary,
} from '@clannad/core/save'
import {
  lastSaveSyncAtom,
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
}

const saveRequestSeqAtom = atom(0)
export const saveReportAtom = atom<LoadedSaveReport | null>(null)
export type SaveImportError = 'multipleEditions' | 'unreadable'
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
    if (report.import.inspectOnly) {
      set(saveReportAtom, { ...report, fileName, folder })
      return
    }

    const current = latestProgress(get(progressAtom))
    const history = get(plannerHistoryAtom)
    const next = applySaveImport(current, report.import)
    const sync = summarizeSaveSync(current, next, report.import, history.school)
    const school = applySchoolHistoryImport(history.school, report.import)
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
        fileName,
        syncedAt: Date.now(),
        orbs: sync.orbsAfter,
        schoolClears: sync.schoolClearsCount,
      })
    }
    set(saveReportAtom, { ...report, fileName, folder, sync })
  } catch (error) {
    if (get(saveRequestSeqAtom) !== seq || (error instanceof DOMException && error.name === 'AbortError')) return
    set(saveReportAtom, null)
    set(saveErrorAtom, error instanceof MultipleSaveEditionsError ? 'multipleEditions' : 'unreadable')
  } finally {
    if (get(saveRequestSeqAtom) === seq) set(saveBusyAtom, false)
  }
})
