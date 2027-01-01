import { Alert } from '@/components/ui/alert'
import { useAnnounce } from '@/components/ui/live-announcer'
import { Card, CardContent, CardDescription, CardHeader, CardTitle } from '@/components/ui/card'
import { Separator } from '@/components/ui/separator'
import { useHydrated } from '@tanstack/react-router'
import { useEffect, useRef, useState } from 'react'
import { AlertCircle, ArrowRight, CheckCircle2, FolderOpen, LockKeyhole, RotateCcw, Target, Trash2 } from 'lucide-react'
import { DisclosureCard } from '@/components/ui/disclosure'
import { Badge } from '@/components/ui/badge'
import { Button } from '@/components/ui/button'
import { cn, isImeKey } from '@/lib/utils'
import { coreValue, LANG_KEY, localeParens, localeSeparator, m, type Lang } from './i18n'
import { linkClass, pivotClass, type CompanionModel, type SaveControls } from './companion-model'
import { inputFolder, pickFolder } from './save-files'
import { orbKeys, derivedOrbCount, plannerClearKey, spend, type SaveChange, type SaveFactKey } from '@clannad/core/save'
import type { LoadedSaveReport, SaveImportError, SaveReview } from './save-actions'
import {
  isFreshSave,
  achievementKey,
  projectSaveReview,
  STEAM_ACHIEVEMENTS,
  steamAchievementTitle,
} from './steam-achievements'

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
      <OrbSources model={model} />
      <SaveImportCard model={model} save={save} dragging={dragging} />
      <Separator />
      <ResetProgressControl lang={model.lang} save={save} />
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
  const projection = accepted && projectSaveReview(model.progress, review.school, report.import, changes, accepted)
  const count = changes.length - (projection?.kept.length ?? 0)
  const answer = (id: string | null | undefined, observation = false) =>
    id === undefined
      ? m.ui_save_unmarked({}, locale)
      : id === null
        ? (observation ? m.ui_save_no : m.ui_plan_history_skip)({}, locale)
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
              const inferred = projection?.inferred.has(change.key)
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
                          : inferred
                            ? m.ui_save_inferred({}, locale)
                            : (change.after ? m.ui_save_add : keep ? m.ui_save_local_only : m.ui_save_remove)(
                                {},
                                locale,
                              )}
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
                              {a.before === a.question ? m.ui_save_yes({}, locale) : answer(a.before, a.observation)} →{' '}
                              {a.after === a.question ? m.ui_save_yes({}, locale) : answer(a.after, a.observation)}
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
  const { sync, applied = saveReport.import } = saveReport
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
            {sync?.schoolClearsCount === undefined && applied.orbs !== undefined && (
              <Badge icon="leading" variant="leaf" className="rounded-md py-1 text-left whitespace-normal">
                <CheckCircle2 size={12} strokeWidth={2.2} aria-hidden="true" />
                <span>{m.ui_save_import_applied_orbs({ count: applied.orbs }, locale)}</span>
              </Badge>
            )}
            {applied.events.map((event) => (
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
      {applied.schoolHistory && (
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

function OrbSources({ model }: { model: CompanionModel }) {
  const { lang, progress, displayTitle, chapterTitle, choose } = model
  if (!model.domain || !model.nodeIndex) return null
  const { orbTargets, pathPlanner, isCompleted } = model.domain
  const locale = { locale: lang }
  const obtained = orbTargets.filter((item) => isCompleted(item, progress))
  return (
    <DisclosureCard
      data-orb-list
      summary={
        <>
          <span>
            {m.ui_orbs_obtained({ count: obtained.length }, locale)}
            {localeSeparator(lang)}
            {m.ui_companion_orb_list_toggle({}, locale)}
          </span>
          {progress.includes(plannerClearKey(spend.flag)) && (
            <span className="block font-normal text-muted-foreground">{m.ui_orb_wish_spent({}, locale)}</span>
          )}
          {model.orbCount !== derivedOrbCount(progress) && (
            <span className="block font-normal text-muted-foreground">{m.ui_orb_count_independent({}, locale)}</span>
          )}
          {obtained.length > 0 && (
            <span className="mt-1 line-clamp-2 font-normal text-[var(--accent-leaf)] group-open:hidden">
              {obtained.map((item) => displayTitle(item.id)).join(localeSeparator(lang))}
            </span>
          )}
        </>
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
                const obtained = isCompleted(item, progress)
                return (
                  <li key={item.id} className="flex items-center justify-between gap-2 py-1.5">
                    <span className={cn('min-w-0 flex-1 wrap-anywhere', obtained && 'text-[var(--accent-leaf)]')}>
                      {displayTitle(item.id)}
                      <small className="mt-0.5 block text-[11px] text-muted-foreground">
                        {chapterTitle(pathPlanner.sectionOf(item.id))}
                      </small>
                    </span>
                    {obtained ? (
                      <CheckCircle2
                        size={16}
                        role="img"
                        aria-label={m.ui_plan_collected({}, locale)}
                        className="text-[var(--accent-leaf)]"
                      />
                    ) : (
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
    const sheet = cancelRef.current?.closest('.companion-panel')
    if (!sheet) return
    function onKeyDown(event: KeyboardEvent) {
      if (event.key !== 'Escape' || isImeKey(event) || event.cancelBubble) return
      if (!(event.target instanceof Element) || event.target.closest('.companion-panel') !== sheet) return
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
