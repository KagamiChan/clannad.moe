import { Alert } from '@/components/ui/alert'
import { useAnnounce } from '@/components/ui/live-announcer'
import { Card, CardContent, CardDescription, CardHeader, CardTitle } from '@/components/ui/card'
import { Input } from '@/components/ui/input'
import { Separator } from '@/components/ui/separator'
import { useHydrated } from '@tanstack/react-router'
import { useEffect, useId, useRef, useState } from 'react'
import {
  AlertCircle,
  ArrowRight,
  CheckCircle2,
  FolderOpen,
  LockKeyhole,
  Minus,
  Plus,
  RotateCcw,
  Target,
  Trash2,
} from 'lucide-react'
import { DisclosureCard } from '@/components/ui/disclosure'
import { Badge } from '@/components/ui/badge'
import { Button } from '@/components/ui/button'
import { cn, isImeKey } from '@/lib/utils'
import { coreValue, LANG_KEY, localeParens, localeSeparator, m, type Lang } from './i18n'
import { EventIcon } from './icons'
import { linkClass, pivotClass, type CompanionModel, type SaveControls } from './companion-model'
import { manifest } from './manifest'
import { inputFolder, pickFolder } from './save-files'
import {
  orbKeys,
  derivedOrbCount,
  plannerClearKey,
  spend,
  tapeCounter,
  isFreshSave,
  type SaveChange,
  type SaveFactKey,
} from '@clannad/core/save'
import type { LoadedSaveReport, SaveImportError, SaveReview } from './save-actions'
import { achievementKey, STEAM_ACHIEVEMENTS, steamAchievementTitle } from './steam-achievements'

import saveIndex from './generated/save-index.json'

const slotChapters: Record<string, string> = saveIndex.chapters
const clearLabels: Record<number, string[]> = saveIndex.clears

function saveTitle(lang: Lang, id: string) {
  const labels: Record<string, string> = saveIndex.labels[LANG_KEY[lang]]
  return labels[id]
}

function changeLabel(change: SaveChange, lang: Lang) {
  switch (change.kind) {
    case 'orbs':
      return m.ui_save_fact_orbs({}, { locale: lang })
    case 'event':
      return coreValue(lang, 'event.' + change.key + '.label')
    case 'target':
      return saveTitle(lang, change.key)
    case 'achievement':
      return steamAchievementTitle(
        STEAM_ACHIEVEMENTS.find((a) => achievementKey(a.id) === change.key)!,
        lang,
      )
    case 'clear':
      return new Intl.ListFormat(lang, { type: 'disjunction' }).format(
        clearLabels[change.flag].map((id) => saveTitle(lang, id)),
      )
  }
}

const marks = manifest.assets?.eventMarks ?? []

function saveFactLabel(lang: Lang, key: SaveFactKey): string {
  if (key === 'orbs') return m.ui_save_fact_orbs({}, { locale: lang })
  if (key === 'master') return m.ui_save_fact_master({}, { locale: lang })
  if (key === 'hit64') return m.ui_save_fact_hit64({}, { locale: lang })
  if (key === 'savedAt') return m.ui_save_fact_saved_at({}, { locale: lang })
  if (key === 'title') return m.ui_save_fact_title({}, { locale: lang })
  return m.ui_save_fact_scene({}, { locale: lang })
}

function saveFactValue(lang: Lang, key: SaveFactKey, value: string): string {
  if ((key === 'master' || key === 'hit64') && (value === 'true' || value === 'false')) {
    return value === 'true' ? m.ui_save_yes({}, { locale: lang }) : m.ui_save_no({}, { locale: lang })
  }
  return value
}

type ProgressProps = {
  model: CompanionModel
  save: SaveControls
  dragging: boolean
}

export function ProgressTab({ model, save, dragging }: ProgressProps) {
  return (
    <>
      {model.domain && model.nodeIndex && <OrbSources model={model} domain={model.domain} />}
      <SaveImportCard model={model} save={save} dragging={dragging} />
      <details
        onToggle={(e) => {
          if (e.currentTarget.open) e.currentTarget.scrollIntoView({ block: 'start' })
        }}
        data-manual-progress
        className="border-t border-border pt-2"
      >
        <summary className="cursor-pointer py-2 text-sm font-medium text-[var(--accent-sky-deep)]">
          {m.ui_guide_edit_progress({}, { locale: model.lang })}
        </summary>
        <div className="grid gap-4 pt-2">
          <LightOrbTracker model={model} />
          {model.domain && model.nodeIndex && <OrbSources editing model={model} domain={model.domain} />}
          {model.domain && model.nodeIndex && <Milestones model={model} domain={model.domain} />}
          {model.domain && model.nodeIndex && <SpecialEventsList model={model} domain={model.domain} />}
          <Separator />
          <ResetProgressControl lang={model.lang} save={save} />
        </div>
      </details>
    </>
  )
}

export function saveImportNote({ lang }: CompanionModel) {
  return m.ui_save_import_merge_note({}, { locale: lang })
}

function saveErrorText(error: SaveImportError, lang: Lang) {
  const locale = { locale: lang }
  if (error === 'changed') return m.ui_save_changed_elsewhere({}, locale)
  return (error === 'multipleEditions' ? m.ui_save_multiple_editions : m.ui_save_import_error)({}, locale)
}

function SaveImportCard({ model, save, dragging }: ProgressProps) {
  const { lang } = model
  const locale = { locale: lang }
  const { lastSync, saveReport, saveBusy, saveError, onImportSave } = save
  const hydrated = useHydrated()
  const canPickFolder =
    hydrated && (typeof window.showDirectoryPicker === 'function' || 'webkitdirectory' in HTMLInputElement.prototype)
  const folderInput = useRef<HTMLInputElement>(null)
  const announce = useAnnounce()
  const resultRef = useRef<HTMLDivElement>(null)
  const prevBusyRef = useRef(false)
  const prevErrorRef = useRef(saveError)
  const prevReportRef = useRef(saveReport)

  useEffect(() => {
    if (saveBusy && !prevBusyRef.current) {
      announce(m.ui_save_import_reading({}, { locale: lang }))
    }
    prevBusyRef.current = saveBusy
  }, [announce, lang, saveBusy])

  useEffect(() => {
    if (saveError && saveError !== prevErrorRef.current) {
      announce(saveErrorText(saveError, lang), { politeness: 'assertive' })
    }
    prevErrorRef.current = saveError
  }, [announce, lang, saveError])

  useEffect(() => {
    if (saveReport && saveReport !== prevReportRef.current) {
      const loc = { locale: lang }
      const { sync } = saveReport
      const summary = !sync
        ? m.ui_save_loaded({}, loc)
        : isFreshSave(saveReport)
          ? m.ui_companion_save_blank({}, loc)
          : sync?.orbsAfter !== undefined && sync.schoolClearsCount !== undefined && sync.clearedTotal !== undefined
            ? m.ui_companion_save_summary({ orbs: sync.orbsAfter, school: sync.schoolClearsCount }, loc)
            : m.ui_save_partial({}, loc)
      announce(summary)
      resultRef.current?.focus({ preventScroll: true })
      resultRef.current?.scrollIntoView({ block: 'start' })
    }
    prevReportRef.current = saveReport
  }, [announce, lang, saveReport])

  return (
    <Card variant={dragging ? 'warm' : 'muted'} className="save-import transition-colors">
      <CardHeader className="pb-1">
        <CardTitle tabIndex={-1} data-save-heading>
          {m.ui_save_import_title({}, locale)}
        </CardTitle>
      </CardHeader>
      <CardContent>
        <CardDescription className="mb-2" data-save-warning>
          {saveImportNote(model)}
        </CardDescription>
        <details className="mb-2 text-xs">
          <summary className="flex cursor-pointer items-center gap-1 text-muted-foreground">
            <LockKeyhole size={11} className="shrink-0" aria-hidden="true" />
            {m.ui_companion_save_privacy({}, locale)}
            <span className="ml-auto font-semibold text-[var(--accent-sky-deep)] underline">
              {m.ui_save_location({}, locale)}
            </span>
          </summary>
          <CardDescription className="mt-1.5">{m.ui_save_import_hint({}, locale)}</CardDescription>
          <code className="block py-1 wrap-anywhere">
            {m.ui_save_en({}, locale)} · steamapps/common/CLANNAD/SAVEDATA/save999.sav
          </code>
          <code className="block pb-1 wrap-anywhere">
            {m.ui_save_zh({}, locale)} · steamapps/common/CLANNAD/savedata_zh/global.sav
          </code>
          <code className="block pb-1 wrap-anywhere">
            {m.ui_save_japanese_pc({}, locale)} · SAVEDATA/save999.sav · SAVEDATA/global.sav
          </code>
          {m.ui_save_deck({}, locale)}
        </details>
        {lastSync && !saveReport && (
          <Alert variant="success" className="mb-2" data-last-sync>
            {m.ui_save_last(
              {
                file: lastSync.fileName,
                date: new Date(lastSync.syncedAt).toLocaleString(lang),
              },
              locale,
            )}
            <br />
            {m.ui_companion_save_summary({ orbs: lastSync.orbs, school: lastSync.schoolClears }, locale)}
          </Alert>
        )}
        {canPickFolder ? (
          <>
            <Button
              type="button"
              variant="default"
              className="w-full gap-1.5"
              disabled={saveBusy}
              onClick={() => {
                if (typeof window.showDirectoryPicker === 'function') void onImportSave(pickFolder())
                else folderInput.current?.click()
              }}
            >
              <FolderOpen size={16} aria-hidden="true" />
              {m.ui_save_folder({}, locale)}
            </Button>
            <input
              ref={folderInput}
              className="sr-only"
              tabIndex={-1}
              aria-hidden="true"
              type="file"
              multiple
              {...{ webkitdirectory: '' }}
              onChange={(event) => {
                const files = Array.from(event.target.files ?? [])
                event.target.value = ''
                if (files.length) void onImportSave(inputFolder(files))
              }}
            />
          </>
        ) : (
          hydrated && <p className="text-sm">{m.ui_save_folder_unavailable({}, locale)}</p>
        )}

        {saveBusy && (
          <Alert variant="info" className="mt-2">
            {m.ui_save_import_reading({}, locale)}
          </Alert>
        )}
        {saveError && (
          <Alert variant="destructive" className="save-error mt-2.5 flex items-start gap-1.5">
            <AlertCircle size={14} strokeWidth={2} className="mt-0.5 shrink-0" aria-hidden="true" />
            <span>{saveErrorText(saveError, lang)}</span>
          </Alert>
        )}
        {saveReport && !saveBusy && (
          <SaveReportView model={model} saveReport={saveReport} save={save} resultRef={resultRef} />
        )}
      </CardContent>
    </Card>
  )
}

function SlotJump({ model, section, find }: { model: CompanionModel; section?: string; find: () => void }) {
  const entry = section && slotChapters[section]
  if (!section || !entry)
    return (
      <button type="button" data-find-scene className={linkClass} onClick={find}>
        {m.ui_search_label({}, { locale: model.lang })}
      </button>
    )
  return (
    <button type="button" className={linkClass} onClick={() => model.onJumpStep(section, entry)}>
      {m.ui_save_jump({ day: model.chapterTitle(section) }, { locale: model.lang })} →
    </button>
  )
}

type ReportProps = { model: CompanionModel; saveReport: LoadedSaveReport }

function SaveOrbSources({ report, lang }: { report: LoadedSaveReport; lang: Lang }) {
  const flags = report.import.clears?.filter(({ flag }) => orbKeys.has(plannerClearKey(flag)))
  if (!flags?.length) return null
  const names = (obtained: boolean) =>
    flags
      .filter(({ cleared }) => cleared === obtained)
      .flatMap(({ flag }) => clearLabels[flag].map((id) => saveTitle(lang, id)))
  const obtained = names(true)
  const missing = names(false)
  return (
    <section className="mt-3 space-y-1.5 text-sm" data-save-orb-sources>
      <h5 className="font-semibold">{m.ui_orbs_obtained({ count: obtained.length }, { locale: lang })}</h5>
      {obtained.length > 0 && <p className="text-[var(--accent-leaf)]">{obtained.join(localeSeparator(lang))}</p>}
      {missing.length > 0 && (
        <DisclosureCard className="p-2" summary={m.ui_orbs_missing({ count: missing.length }, { locale: lang })}>
          <p className="mt-2">{missing.join(localeSeparator(lang))}</p>
        </DisclosureCard>
      )}
    </section>
  )
}

function SaveReportView({
  model,
  saveReport,
  save,
  resultRef,
}: ReportProps & { save: SaveControls; resultRef: React.Ref<HTMLDivElement> }) {
  const { lang } = model
  const { folder } = saveReport
  const locale = { locale: lang }
  const colon = lang === 'en' ? ': ' : '：'
  const facts = (
    <dl className="save-facts empty:hidden my-2.5 grid grid-cols-2 gap-x-2.5 gap-y-1.5 rounded-lg border border-[var(--border-soft)] bg-[var(--bg-sidebar)] px-2.5 py-2 text-xs">
      {saveReport.facts.map((fact) => (
        <div key={fact.key} data-fact={fact.key} data-value={fact.value} className="flex flex-col gap-0.5">
          <dt className="text-[0.7rem] font-medium text-muted-foreground">{saveFactLabel(lang, fact.key)}</dt>
          <dd className="m-0 wrap-break-word font-semibold text-foreground">
            {saveFactValue(lang, fact.key, fact.value)}
          </dd>
        </div>
      ))}
    </dl>
  )
  return (
    <div
      className="save-result mt-3 rounded-lg border border-[var(--border-soft)] bg-white p-3 shadow-xs"
      ref={resultRef}
      tabIndex={-1}
      data-kind={saveReport.kind}
      data-file={saveReport.fileName}
    >
      <div className="flex items-center justify-between gap-2">
        <h4 className="m-0 text-[0.84rem] font-semibold text-foreground">{m.ui_save_import_result({}, locale)}</h4>
        <Badge variant={saveReport.kind === 'global' ? 'leaf' : 'sky'}>
          {saveReport.kind === 'global'
            ? m.ui_save_import_kind_global({}, locale)
            : m.ui_save_import_kind_slot({}, locale)}
        </Badge>
      </div>
      <p className="mt-1.5 mb-0 wrap-break-word text-xs text-muted-foreground">
        {m.ui_save_scanned({ count: folder.count }, locale)}
        {colon}
        <code className="rounded bg-muted px-1.5 py-px text-[0.74rem] text-foreground">
          {folder.name || m.ui_save_selection({}, locale)}
        </code>
      </p>
      {save.review && <SaveOrbSources report={saveReport} lang={lang} />}
      {folder.slots.length > 0 && (
        <section className="mt-3 max-h-64 overflow-y-auto text-xs">
          <h5 className="mb-1 font-semibold">{m.ui_save_recent({}, locale)}</h5>
          {folder.slots.map((slot) => (
            <div
              key={slot.fileName + ':' + slot.timestamp}
              data-save-slot={slot.fileName}
              className="border-t border-border py-2 wrap-anywhere"
            >
              <div className="flex flex-wrap justify-between gap-1 font-medium tabular-nums">
                <span>
                  {slot.savedAt}
                  {localeSeparator(lang)}
                  {slot.fileName}
                </span>
                <SlotJump model={model} section={slot.slotSectionId} find={save.onFindScene} />
              </div>
              <div className="mt-1 text-muted-foreground">
                {[slot.title, slot.scene].filter(Boolean).join(localeSeparator(lang))}
              </div>
            </div>
          ))}
        </section>
      )}
      {folder.hasReadSav && <p className="mt-1 mb-0 text-xs text-muted-foreground">{m.ui_save_read({}, locale)}</p>}
      {saveReport.kind === 'global' && (
        <details className="mt-2 text-xs">
          <summary className="cursor-pointer font-medium text-[var(--ink-secondary)]">
            {m.ui_save_file_values({}, locale)}
            {localeSeparator(lang) + saveReport.fileName}
          </summary>
          {facts}
        </details>
      )}
      {!saveReport.import.inspectOnly && (
        <div className="mt-2">
          {save.review ? (
            <SaveChanges
              key={JSON.stringify([saveReport.fileName, save.review.changes])}
              model={model}
              review={save.review}
              onApply={save.onApply}
            />
          ) : (
            <>
              <h5 className="mb-1.5 text-xs font-semibold">{m.ui_save_import_applied({}, locale)}</h5>
              <SaveSyncResult model={model} saveReport={saveReport} />
            </>
          )}
        </div>
      )}
    </div>
  )
}

function SaveChanges({
  model,
  review,
  onApply,
}: {
  model: CompanionModel
  review: SaveReview
  onApply: SaveControls['onApply']
}) {
  const { lang } = model
  const locale = { locale: lang }
  const { changes, report } = review
  const [accepted, setAccepted] = useState<ReadonlySet<string>>()
  const trigger = useRef<HTMLButtonElement>(null)
  const count = changes.filter((change) => !change.conflict || accepted?.has(change.key)).length
  const answer = (id: string | null | undefined) =>
    id === undefined
      ? m.ui_save_unmarked({}, locale)
      : id === null
        ? m.ui_plan_history_skip({}, locale)
        : (saveTitle(lang, id) ?? m.ui_save_unmarked({}, locale))
  const rows = [...changes].sort((a, b) => Number(b.conflict) - Number(a.conflict))
  if (!changes.length) {
    return (
      <div className="space-y-2">
        {isFreshSave(report) && (
          <Alert variant="info" data-save-blank="true">
            {m.ui_companion_save_blank({}, locale)}
          </Alert>
        )}
        <p data-save-unchanged className="m-0 text-xs">
          {m.ui_save_unchanged({}, locale)}
        </p>
      </div>
    )
  }
  function cancel() {
    setAccepted(undefined)
    trigger.current?.focus()
  }
  return (
    <div className="space-y-2 text-xs">
      <Button
        type="button"
        ref={trigger}
        size="sm"
        variant="outline"
        className="w-full text-xs"
        data-review-save
        aria-expanded={!!accepted}
        onClick={() => (accepted ? cancel() : setAccepted(new Set()))}
      >
        {m.ui_save_review({}, locale)}
      </Button>
      {accepted && (
        <>
          <ul className="divide-y divide-border">
            {rows.map((change) => {
              const title = changeLabel(change, lang)
              const keep = change.conflict && !accepted.has(change.key)
              return (
                <li key={change.key} data-save-change={change.key} className="space-y-1 py-2 wrap-anywhere">
                  <div className="flex flex-wrap items-baseline justify-between gap-1">
                    <strong>{title}</strong>
                    <span
                      className={cn(
                        'font-medium tabular-nums',
                        change.conflict || (change.kind === 'orbs' && change.after < change.before)
                          ? 'text-[#854111]'
                          : 'text-[var(--accent-leaf)]',
                      )}
                    >
                      {change.kind === 'orbs'
                        ? change.before + ' → ' + change.after
                        : change.kind === 'clear' && change.before === change.after
                          ? m.ui_save_changed_answers({}, locale)
                          : (change.after ? m.ui_save_add : keep ? m.ui_save_local_only : m.ui_save_remove)({}, locale)}
                    </span>
                  </div>
                  {change.kind === 'clear' && change.endings.length > 0 && (
                    <p className="m-0">
                      {m.ui_save_linked(
                        { endings: change.endings.map((id) => saveTitle(lang, id)).join(localeSeparator(lang)) },
                        locale,
                      )}
                    </p>
                  )}
                  {change.kind === 'clear' && change.answers.length > 0 && (
                    <details data-review-school>
                      <summary className="cursor-pointer text-[var(--accent-sky-deep)]">
                        {m.ui_save_carryover({}, locale)}
                      </summary>
                      <ul className="space-y-1 py-1">
                        {change.answers.map((a) => (
                          <li key={a.question}>
                            <div className="text-muted-foreground">{answer(a.question)}</div>
                            <span>
                              {a.before === a.question ? m.ui_save_yes({}, locale) : answer(a.before)} →{' '}
                              {a.after === a.question ? m.ui_save_yes({}, locale) : answer(a.after)}
                            </span>
                          </li>
                        ))}
                      </ul>
                    </details>
                  )}
                  {change.conflict && (
                    <label className="flex cursor-pointer items-center gap-1.5 rounded bg-[var(--bg-sidebar)] px-2 py-1.5">
                      <input
                        type="checkbox"
                        checked={keep}
                        data-keep-local={change.key}
                        className="size-4 shrink-0 accent-[var(--accent-sky)]"
                        onChange={() => {
                          const next = new Set(accepted)
                          if (keep) next.add(change.key)
                          else next.delete(change.key)
                          setAccepted(next)
                        }}
                      />
                      <span>
                        {m.ui_save_keep({}, locale)}
                        <span className="sr-only">{localeSeparator(lang) + title}</span>
                      </span>
                    </label>
                  )}
                </li>
              )
            })}
          </ul>
          <div className="flex flex-wrap items-center gap-2">
            <Button type="button" size="sm" variant="outline" data-cancel-sync onClick={cancel}>
              {m.ui_companion_reset_cancel({}, locale)}
            </Button>
            <Button
              type="button"
              size="sm"
              className="flex-1"
              variant="default"
              data-apply-sync={count}
              disabled={!count}
              onClick={() => onApply(review, accepted)}
            >
              {count ? m.ui_save_apply({ count }, locale) : m.ui_save_no_changes({}, locale)}
            </Button>
          </div>
        </>
      )}
    </div>
  )
}

function SaveSyncResult({ model, saveReport }: ReportProps) {
  const { lang, browse, domain } = model
  const locale = { locale: lang }
  const { sync } = saveReport
  return (
    <>
      {isFreshSave(saveReport) ? (
        <Alert variant="info" data-save-blank="true">
          {m.ui_companion_save_blank({}, locale)}
        </Alert>
      ) : (
        <>
          {sync?.orbsAfter === undefined || sync.schoolClearsCount === undefined || sync.clearedTotal === undefined ? (
            <Alert variant="warm" className="mb-2">
              {m.ui_save_partial({}, locale)}
            </Alert>
          ) : (
            <Alert variant="success" className="mb-2 flex items-start gap-1.5 font-medium">
              <CheckCircle2 size={14} className="mt-0.5 shrink-0" aria-hidden="true" />
              <span>
                {m.ui_companion_save_summary(
                  {
                    orbs: sync.orbsAfter,
                    school: sync.schoolClearsCount,
                  },
                  locale,
                )}
              </span>
            </Alert>
          )}
          <div className="flex flex-wrap gap-1.5">
            {sync?.schoolClearsCount === undefined && saveReport.import.orbs !== undefined && (
              <Badge icon="leading" variant="leaf" className="rounded-md py-1 text-left whitespace-normal">
                <CheckCircle2 size={12} strokeWidth={2.2} aria-hidden="true" />
                <span>{m.ui_save_import_applied_orbs({ count: saveReport.import.orbs }, locale)}</span>
              </Badge>
            )}
            {saveReport.import.events.map((event) => (
              <Badge icon="leading" variant="leaf" key={event} className="rounded-md py-1 text-left whitespace-normal">
                <CheckCircle2 size={12} strokeWidth={2.2} aria-hidden="true" />
                <span>
                  {m.ui_save_import_applied_event(
                    { event: coreValue(lang, 'event.' + event + '.label', event) },
                    locale,
                  )}
                </span>
              </Badge>
            ))}
          </div>
          {sync?.clearsChanged && (
            <p className="mt-2 mb-0 text-xs text-muted-foreground">{m.ui_plan_save_clears({}, locale)}</p>
          )}
        </>
      )}
      {!!saveReport.kept?.length && (
        <p className="mt-1 text-xs" data-save-kept>
          {m.ui_save_kept({ count: saveReport.kept.length }, locale)}
          <span className="block font-medium">
            {saveReport.kept.map((change) => changeLabel(change, lang)).join(localeSeparator(lang))}
          </span>
        </p>
      )}
      {sync && sync.clearedTargetIds.length > 0 && (
        <div className="mt-2 text-xs leading-relaxed">
          {m.ui_save_targets({ count: sync.clearedTargetIds.length }, locale)}
          <div className="mt-1 flex flex-wrap gap-1">
            {sync.clearedTargetIds.map((id) => (
              <Badge key={id} variant="leaf" className="whitespace-normal" data-save-target={id}>
                {saveTitle(lang, id)}
              </Badge>
            ))}
          </div>
        </div>
      )}
      {saveReport.import.schoolHistory && (
        <Alert variant="success" data-save-school className="mt-2">
          {m.ui_save_school({}, locale)}
        </Alert>
      )}
      {domain && (
        <Button
          type="button"
          size="sm"
          variant="outline"
          className="mt-2.5 w-full justify-center gap-1.5 text-xs"
          onClick={() => browse('next')}
        >
          <Target size={13} aria-hidden="true" />
          <span>{m.ui_companion_save_cta_next({}, locale)}</span>
          <ArrowRight size={13} aria-hidden="true" />
        </Button>
      )}
    </>
  )
}

function LightOrbTracker({ model }: { model: CompanionModel }) {
  const { lang, orbCount, onOrbCountChange, domain } = model
  const locale = { locale: lang }
  const [draft, setDraft] = useState<string>()
  const [badInput, setBadInput] = useState(false)
  const [prevOrbCount, setPrevOrbCount] = useState(orbCount)
  if (orbCount !== prevOrbCount) {
    setPrevOrbCount(orbCount)
    setDraft(undefined)
    setBadInput(false)
  }
  const orbInputId = useId()
  const orbErrorId = useId()
  const isInvalid = badInput || (draft !== undefined && draft !== '')
  return (
    <section>
      <div className="orb-count flex items-center justify-between gap-2.5 rounded-xl border border-border bg-[var(--accent-gold-soft)]/40 px-3 py-2 text-[0.82rem] text-foreground">
        <label htmlFor={orbInputId}>{m.ui_light_orbs_count_label({}, locale)}</label>
        <span className="inline-flex items-center gap-1.5">
          <Button
            type="button"
            variant="outline"
            size="icon"
            className="h-7 w-7 rounded-md p-0"
            disabled={orbCount <= 0}
            aria-label={m.ui_light_orbs_dec({}, locale)}
            onClick={() => {
              setBadInput(false)
              setDraft(undefined)
              onOrbCountChange(Math.max(0, orbCount - 1))
            }}
          >
            <Minus size={13} strokeWidth={2.2} aria-hidden="true" />
          </Button>
          <Input
            id={orbInputId}
            type="number"
            inputMode="numeric"
            min={0}
            max={13}
            step={1}
            value={draft ?? String(orbCount)}
            onBlur={() => {
              if (draft === '' && !badInput) setDraft(undefined)
            }}
            className="h-7 w-14 rounded-md px-1.5 text-center font-semibold tabular-nums text-foreground [appearance:textfield] [&::-webkit-inner-spin-button]:appearance-none [&::-webkit-outer-spin-button]:appearance-none"
            aria-label={m.ui_light_orbs_count_label({}, locale)}
            aria-invalid={isInvalid || undefined}
            aria-describedby={isInvalid ? `${orbErrorId} orb-count-hint` : 'orb-count-hint'}
            onChange={(event) => {
              const value = event.currentTarget.value
              const isBadInput = event.currentTarget.validity.badInput
              const next = Number(value)
              if (value && !isBadInput && Number.isInteger(next) && next >= 0 && next <= 13) {
                setBadInput(false)
                setDraft(undefined)
                onOrbCountChange(next)
              } else {
                setBadInput(isBadInput)
                setDraft(value)
              }
            }}
          />
          <Button
            type="button"
            variant="outline"
            size="icon"
            className="h-7 w-7 rounded-md p-0"
            disabled={orbCount >= 13}
            aria-label={m.ui_light_orbs_inc({}, locale)}
            onClick={() => {
              setBadInput(false)
              setDraft(undefined)
              onOrbCountChange(Math.min(13, orbCount + 1))
            }}
          >
            <Plus size={13} strokeWidth={2.2} aria-hidden="true" />
          </Button>
        </span>
      </div>
      {isInvalid && (
        <Alert id={orbErrorId} variant="destructive" live="assertive" className="mt-2">
          {m.ui_light_orbs_count_error({}, locale)}
        </Alert>
      )}
      <p className="mt-2 text-[0.74rem] leading-relaxed text-muted-foreground" id="orb-count-hint">
        {m.ui_light_orbs_count_hint({}, locale)}
      </p>
      {domain && <OrbAdjustments model={model} domain={domain} />}
    </section>
  )
}

type PlannerProgressProps = {
  model: CompanionModel
  domain: NonNullable<CompanionModel['domain']>
}

function OrbAdjustments({ model, domain }: PlannerProgressProps) {
  const { lang, orbCount, progress, schoolClearsCount, markSchool, onOrbCountChange, onToggle } = model
  const { schoolOrder, orbKeys } = domain
  const locale = { locale: lang }
  const derivedCount = derivedOrbCount(progress, orbKeys)
  return (
    <>
      {orbCount >= 9 && schoolClearsCount < schoolOrder.length && (
        <div className="mt-2 text-xs text-[var(--ink-secondary)]">
          {m.ui_plan_school_tip({}, locale)}{' '}
          <button type="button" className={linkClass} onClick={() => markSchool(true)}>
            {m.ui_plan_sync_school({}, locale)}
          </button>
        </div>
      )}
      {orbCount !== derivedCount && (
        <div className="mt-1 flex flex-wrap items-baseline gap-x-2 text-xs text-[var(--ink-secondary)]">
          <span>{m.ui_plan_manual({ derived: derivedCount }, locale)}</span>
          <button
            type="button"
            className={cn(linkClass, 'mt-1 text-xs')}
            onClick={() => onOrbCountChange(derivedCount)}
          >
            {m.ui_plan_sync_orbs({ count: derivedCount }, locale)}
          </button>
        </div>
      )}
      <label className="mt-2 flex cursor-pointer items-center gap-2 text-xs">
        <input
          type="checkbox"
          data-plan-clear={spend.flag}
          checked={progress.includes(plannerClearKey(spend.flag))}
          onChange={() => onToggle(plannerClearKey(spend.flag))}
        />
        {m.ui_plan_spent({}, locale)}
      </label>
    </>
  )
}

function OrbSources({ model, domain, editing = false }: PlannerProgressProps & { editing?: boolean }) {
  const { lang, progress, displayTitle, chapterTitle, onToggle, choose } = model
  const { orbTargets, pathPlanner } = domain
  const locale = { locale: lang }
  const obtained = orbTargets.filter((item) => item.flag !== undefined && progress.includes(plannerClearKey(item.flag)))
  return (
    <DisclosureCard
      data-orb-list={editing ? 'edit' : 'view'}
      summary={
        editing ? (
          m.ui_edit_orb_sources({}, locale)
        ) : (
          <>
            <span>
              {m.ui_orbs_obtained({ count: obtained.length }, locale)}
              {localeSeparator(lang)}
              {m.ui_companion_orb_list_toggle({}, locale)}
            </span>
            {progress.includes(plannerClearKey(spend.flag)) && (
              <span className="block font-normal text-muted-foreground">{m.ui_orb_wish_spent({}, locale)}</span>
            )}
            {model.orbCount !== derivedOrbCount(progress, domain.orbKeys) && (
              <span className="block font-normal text-muted-foreground">{m.ui_orb_count_independent({}, locale)}</span>
            )}
            {obtained.length > 0 && (
              <span className="mt-1 line-clamp-2 font-normal text-[var(--accent-leaf)] group-open:hidden">
                {obtained.map((item) => displayTitle(item.id)).join(localeSeparator(lang))}
              </span>
            )}
          </>
        )
      }
    >
      {[false, true].map((after) => {
        const sources = orbTargets.filter((item) => (pathPlanner.sectionOf(item.id) === 'after-story') === after)
        return (
          <div key={String(after)} className="mt-3 text-xs">
            <h4 className="font-semibold text-[var(--accent-sky-deep)]">
              {after ? 'AFTER STORY' : m.ui_route_era_school({}, locale)}
              {localeParens(lang, String(sources.length))}
            </h4>
            <ul className="divide-y divide-border">
              {sources.map((item) => {
                const key = item.flag !== undefined ? plannerClearKey(item.flag) : ''
                const obtained = Boolean(key && progress.includes(key))
                return (
                  <li key={item.id} className="flex items-center justify-between gap-2 py-1.5">
                    <label className={cn('flex min-w-0 flex-1 items-center gap-2', editing && 'cursor-pointer')}>
                      {editing && key && (
                        <input
                          type="checkbox"
                          data-orb-source={item.flag}
                          checked={obtained}
                          className="size-3.5 shrink-0 accent-[var(--accent-sky)]"
                          onChange={() => onToggle(key)}
                        />
                      )}
                      <span className={cn('min-w-0 wrap-anywhere', obtained && 'text-[var(--accent-leaf)]')}>
                        {displayTitle(item.id)}
                        <small className="mt-0.5 block text-[11px] text-muted-foreground">
                          {chapterTitle(pathPlanner.sectionOf(item.id))}
                        </small>
                      </span>
                    </label>
                    {!editing && obtained && (
                      <CheckCircle2
                        size={16}
                        role="img"
                        aria-label={m.ui_plan_collected({}, locale)}
                        className="text-[var(--accent-leaf)]"
                      />
                    )}
                    {!editing && !obtained && (
                      <button type="button" className={pivotClass} onClick={() => choose(item.id)}>
                        {m.ui_companion_get_orb({}, locale)}
                        <span className="sr-only">
                          {m.ui_companion_get_orb_target({ target: displayTitle(item.id) }, locale)}
                        </span>
                        <span aria-hidden="true" className="ml-1">
                          →
                        </span>
                      </button>
                    )}
                  </li>
                )
              })}
            </ul>
          </div>
        )
      })}
    </DisclosureCard>
  )
}

function Milestones({ model, domain }: PlannerProgressProps) {
  const { lang, progress, schoolClearsCount, markSchool, onToggle, displayTitle, schoolLabel } = model
  const { schoolOrder, milestones, plannerClears, AFTER_STORY_CLEAR_SET } = domain
  const locale = { locale: lang }

  function clearCheckbox(flag: number) {
    const id = plannerClears[flag]
    const key = plannerClearKey(flag)
    const active = progress.includes(key)
    return (
      <label
        key={flag}
        className={cn(
          'flex cursor-pointer items-center gap-2 rounded-lg border px-2 py-1.5 transition-colors',
          active
            ? 'border-[var(--accent-leaf)]/40 bg-[var(--accent-leaf-soft)]/70 text-[#1b4f34]'
            : 'border-transparent bg-white hover:border-[var(--border-soft)]',
        )}
      >
        <input
          type="checkbox"
          checked={active}
          data-plan-clear={flag}
          className="size-3.5 shrink-0 accent-[var(--accent-sky)]"
          onChange={() => onToggle(key)}
        />
        <span className="min-w-0 wrap-anywhere">
          {AFTER_STORY_CLEAR_SET.has(flag) ? schoolLabel(id) : displayTitle(id)}
        </span>
      </label>
    )
  }

  return (
    <section className="space-y-3">
      <DisclosureCard summary={m.ui_companion_school_clears_title({ count: schoolClearsCount }, locale)}>
        <div className="mt-2 grid gap-1 text-xs">
          <button
            type="button"
            className={cn(linkClass, 'justify-self-start py-1')}
            onClick={() => markSchool(schoolClearsCount < schoolOrder.length)}
          >
            {(schoolClearsCount < schoolOrder.length ? m.ui_plan_mark_school : m.ui_plan_clear_school)({}, locale)}
          </button>
          {schoolOrder.map(clearCheckbox)}
        </div>
      </DisclosureCard>

      <DisclosureCard summary={m.ui_plan_prior({}, locale)}>
        <div className="mt-2 text-xs">{clearCheckbox(tapeCounter.flag)}</div>
      </DisclosureCard>

      <DisclosureCard summary={m.ui_companion_after_clears_title({}, locale)}>
        <div className="mt-2 grid gap-1 text-xs">{milestones.map(clearCheckbox)}</div>
      </DisclosureCard>
    </section>
  )
}

function SpecialEventsList({ model, domain }: PlannerProgressProps) {
  const { lang, progress, onToggle, displayTitle, nodeIndex } = model
  const { eventTargets, completionKeys, isCompleted } = domain
  // Legacy icon marks may cover multiple scenes. Never infer a specific completion from them.
  const [previousMarks] = useState(() => marks.filter((mark) => progress.includes(mark)))
  const legacy = marks.filter(
    (mark) =>
      (previousMarks.includes(mark) || progress.includes(mark)) &&
      !eventTargets.some((item) => completionKeys(item).includes(mark)),
  )
  const locale = { locale: lang }
  return (
    <section>
      <div className="mb-2 flex items-center justify-between gap-2">
        <h3 className="m-0 text-[0.84rem] font-semibold text-[var(--ink-primary)]">
          {m.ui_special_events({}, locale)}
        </h3>
        <span className="text-xs font-semibold tabular-nums text-muted-foreground" aria-hidden="true">
          {eventTargets.filter((item) => isCompleted(item, progress)).length} / {eventTargets.length}
        </span>
      </div>
      <div className="grid grid-cols-1 gap-1.5">
        {eventTargets.map((item) => {
          const active = isCompleted(item, progress)
          const [key] = completionKeys(item)
          const tag = nodeIndex?.get(item.id)?.endingMeta?.safeTag
          return (
            <label
              key={item.id}
              className={cn(
                'check m-0 flex cursor-pointer items-center gap-2 rounded-lg border px-2.5 py-2 text-[0.82rem] transition-colors',
                active
                  ? 'border-[var(--accent-leaf)]/40 bg-[var(--accent-leaf-soft)]/70 font-medium text-[#1b4f34]'
                  : 'border-[var(--border-soft)] bg-white hover:border-[var(--accent-sky-border)] hover:bg-[var(--bg-sidebar)]',
              )}
            >
              <input
                type="checkbox"
                className="h-[15px] w-[15px] shrink-0 accent-[var(--accent-sky)]"
                checked={active}
                data-event-target={item.id}
                onChange={() => onToggle(key)}
              />
              {item.eventMark && <EventIcon mark={item.eventMark} active={active} size={19} />}
              <span className="min-w-0 flex-1">
                {displayTitle(item.id)}
                {tag && <small className="block text-muted-foreground">{tag}</small>}
              </span>
            </label>
          )
        })}
      </div>
      {legacy.length > 0 && (
        <div className="mt-3 space-y-2 text-xs text-muted-foreground">
          <p>{m.ui_legacy_events({}, locale)}</p>
          {legacy.map((mark) => (
            <label key={mark} className="flex items-center gap-2">
              <input type="checkbox" checked={progress.includes(mark)} onChange={() => onToggle(mark)} />
              {coreValue(lang, 'event.' + mark + '.label')}
            </label>
          ))}
        </div>
      )}
    </section>
  )
}

function ResetProgressControl({ lang, save }: { lang: Lang; save: SaveControls }) {
  const { saveBusy, onResetProgress } = save
  const locale = { locale: lang }
  const [confirmReset, setConfirmReset] = useState(false)
  const announce = useAnnounce()
  const prompt = m.ui_companion_reset_confirm_msg({}, locale)
  useEffect(() => {
    if (confirmReset) return announce(prompt)
  }, [announce, confirmReset, prompt])

  const triggerRef = useRef<HTMLButtonElement>(null)
  const cancelRef = useRef<HTMLButtonElement>(null)
  const wasConfirmingRef = useRef(false)

  useEffect(() => {
    setConfirmReset(false)
  }, [saveBusy])

  useEffect(() => {
    if (confirmReset) {
      wasConfirmingRef.current = true
      cancelRef.current?.focus()
    } else if (wasConfirmingRef.current) {
      wasConfirmingRef.current = false
      triggerRef.current?.focus()
    }
  }, [confirmReset])

  useEffect(() => {
    if (!confirmReset) return
    const sheet = cancelRef.current?.closest('[role="dialog"]')
    if (!sheet) return
    function onKeyDown(event: KeyboardEvent) {
      if (event.key !== 'Escape' || isImeKey(event) || event.cancelBubble) return
      if (!(event.target instanceof Element) || event.target.closest('[role="dialog"]') !== sheet) return
      event.preventDefault()
      event.stopPropagation()
      setConfirmReset(false)
    }
    window.addEventListener('keydown', onKeyDown, { capture: true })
    return () => window.removeEventListener('keydown', onKeyDown, { capture: true })
  }, [confirmReset])

  return (
    <section className="space-y-2">
      <div className="flex flex-wrap items-center justify-between gap-2">
        {!confirmReset && (
          <Button
            ref={triggerRef}
            type="button"
            variant="ghost"
            size="sm"
            className="h-7 gap-1 px-2 text-xs text-muted-foreground hover:text-[#9c2a46]"
            onClick={() => setConfirmReset(true)}
          >
            <RotateCcw size={12} aria-hidden="true" />
            <span>{m.ui_companion_reset_progress({}, locale)}</span>
          </Button>
        )}
      </div>
      {confirmReset && (
        <Alert variant="destructive">
          <p className="mt-0 mb-2 font-medium">{prompt}</p>
          <div className="flex flex-wrap gap-2">
            <Button
              type="button"
              size="sm"
              variant="outline"
              className="h-7 border-[var(--accent-sakura)]/50 bg-white text-xs text-[#9c2a46] hover:bg-[var(--accent-sakura-soft)]"
              onClick={() => {
                onResetProgress()
                setConfirmReset(false)
                announce(m.ui_companion_reset_done({}, locale))
              }}
            >
              <Trash2 size={12} aria-hidden="true" />
              <span>{m.ui_companion_reset_confirm_btn({}, locale)}</span>
            </Button>
            <Button
              ref={cancelRef}
              type="button"
              size="sm"
              variant="ghost"
              className="h-7 text-xs"
              onClick={() => setConfirmReset(false)}
            >
              {m.ui_companion_reset_cancel({}, locale)}
            </Button>
          </div>
        </Alert>
      )}
    </section>
  )
}
