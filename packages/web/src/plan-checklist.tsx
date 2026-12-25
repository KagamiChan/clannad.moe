import type { ReactNode } from 'react'
import { NativeSelect } from '@/components/ui/native-select'
import { localeSeparator, localeSlash, m } from './i18n'
import { ReferenceLink } from './comment-body'
import { alternativeRecoveryForStep } from './save-points'
import type { Plan } from '@clannad/core/path-planner'
import { linkClass, type PlannerControls, type PlannerTabProps } from './companion-model'
import { answerLabel, historyTitle } from './planner-shared'

type PlanDetails = Pick<PlannerTabProps, 'model' | 'planner'> & { showReplay: boolean }

const selectClass = 'w-full min-w-0'

export function HistoryQuestions({
  model,
  planner,
  inputs,
}: Pick<PlanDetails, 'model' | 'planner'> & {
  inputs: ReturnType<NonNullable<PlannerControls['plan']>['recovery']>['questions']
}) {
  const domain = model.domain!
  const { pathPlanner } = domain
  const { lang, chapterTitle, displayTitle } = model
  const { history, onHistory } = planner
  const locale = { locale: lang }
  function historyInput({ key, scope, options, skip, required, accepts }: (typeof inputs)[number]) {
    const site = pathPlanner.activeSite(key, history.start ?? planner.target)
    const label = (id: string | null) => answerLabel(model, key, id, site)
    const needed = accepts.map(label)
    return (
      <label className="block space-y-1" key={scope + ':' + key}>
        <span className="block font-semibold wrap-anywhere">
          {historyTitle(domain, site, displayTitle, chapterTitle, lang)}
        </span>
        {required && needed.length > 0 && (
          <small className="block text-[var(--accent-leaf)]">
            {m.ui_plan_critical({}, locale)}
            {localeSeparator(lang)}
            {needed.join(localeSlash(lang))}
          </small>
        )}
        <NativeSelect
          className={selectClass}
          wrapperClassName={selectClass}
          value=""
          data-plan-history={key}
          onChange={(event) => {
            const current = { ...history[scope] }
            const selected = event.target.value
            if (selected) current[key] = selected === 'skip' ? null : selected
            else delete current[key]
            onHistory({ ...history, [scope]: current })
          }}
        >
          <option value="">{m.ui_plan_history_unknown({}, locale)}</option>
          {options.map((option) => (
            <option key={option} value={option}>
              {label(option)}
            </option>
          ))}
          {skip && <option value="skip">{label(null)}</option>}
        </NativeSelect>
      </label>
    )
  }

  return [false, true].map((school) => {
    const missing = inputs.filter((input) => (input.scope === 'school') === school)
    return (
      missing.length > 0 && (
        <section
          className="grid gap-2 rounded-xl border border-[var(--border-soft)] bg-[var(--bg-sidebar)] p-3"
          key={String(school)}
        >
          <h3 className="m-0 text-xs font-semibold text-[var(--ink-primary)]">
            {(school ? m.ui_plan_history_school : m.ui_plan_history_run)({}, locale)}
          </h3>
          {missing.map(historyInput)}
        </section>
      )
    )
  })
}

export function PlanChecklist({
  model,
  planner,
  decisions,
  showReplay,
  jump,
}: PlanDetails & {
  decisions: Plan['choices']
  jump: (id: string) => ReactNode
}) {
  const domain = model.domain!
  const { pathPlanner } = domain
  const { lang, chapterTitle, displayTitle } = model
  const { target, checked, setChecked } = planner
  const locale = { locale: lang }
  const tick = (id: string) => (showReplay ? 'replay:' : '') + target + ':' + id
  const groups = new Map<string, Plan['choices']>()
  for (const step of decisions) {
    const section = pathPlanner.sectionOf(step.menu) ?? ''
    const key = (step.date ?? '') + '|' + section
    const groupSteps = groups.get(key) ?? []
    groupSteps.push(step)
    groups.set(key, groupSteps)
  }
  const entries = planner.savePoints?.returns ?? []
  const check = (menu: string) => (
    <ReferenceLink lang={lang} reference={{ kind: 'node', sectionId: pathPlanner.sectionOf(menu), nodeId: menu }}>
      {m.ui_save_check({}, locale)}
    </ReferenceLink>
  )
  function entry(point: (typeof entries)[number]) {
    if (point.kind !== 'return') return null
    const { step } = point
    const destination = point.arms[0].destinations[0]
    return (
      <div key={step.visit} data-save-return={step.menu} className="grid min-w-0 gap-1 py-2">
        <strong>{historyTitle(domain, step.menu, displayTitle, chapterTitle, lang)}</strong>
        {step.conditional === true && <p>{m.ui_plan_if_shown({}, locale)}</p>}
        {step.variable && destination.prior.map((reason, i) => <p key={i}>{reason.label}</p>)}
        <p>{m.ui_save_if({ choice: answerLabel(model, step.menu, step.choice) }, locale)}</p>
        {destination.followUp && <p>{m.ui_save_follow_up({}, locale)}</p>}
        <div className="flex flex-wrap gap-2">
          <button
            type="button"
            className={linkClass}
            onClick={() => {
              const row = document.getElementById('plan-visit-' + step.visit)
              row?.focus()
              row?.scrollIntoView({ block: 'center' })
            }}
          >
            {m.ui_save_show({}, locale)}
          </button>
          {check(step.menu)}
        </div>
      </div>
    )
  }
  return (
    <>
      {entries.length > 0 && (
        <details className="min-w-0 rounded-lg border p-2 text-xs wrap-anywhere" data-save-returns>
          <summary className="cursor-pointer font-semibold">{m.ui_save_return({}, locale)}</summary>
          {entry(entries[0])}
          {entries.length > 1 && (
            <details>
              <summary className="cursor-pointer">{m.ui_save_more_entries({}, locale)}</summary>
              {entries.slice(1).map(entry)}
            </details>
          )}
        </details>
      )}
      {[...groups].map(([key, steps]) => {
        const [date, section] = key.split('|')
        const title = chapterTitle(section)
        return (
          <section className="min-w-0" key={key}>
            <h3 className="mb-1.5 border-b border-[var(--border-soft)] pb-1 text-xs font-semibold text-muted-foreground">
              {date && displayTitle(date) !== title ? title + localeSeparator(lang) + displayTitle(date) : title}
            </h3>
            <ul className="divide-y divide-border">
              {steps.map((step) => {
                const alternatives = alternativeRecoveryForStep(planner.savePoints, step)
                return (
                  <li
                    className="flex min-w-0 items-start gap-2 py-2"
                    key={step.visit}
                    id={'plan-visit-' + step.visit}
                    tabIndex={-1}
                    data-plan-step={step.kind}
                  >
                    <input
                      type="checkbox"
                      aria-label={m.ui_plan_complete({}, locale) + localeSeparator(lang) + displayTitle(step.menu)}
                      checked={checked.includes(tick(step.choice))}
                      className="mt-0.5 size-4 shrink-0 accent-[var(--accent-sky)]"
                      onChange={(event) =>
                        setChecked(
                          event.target.checked
                            ? [...checked, tick(step.choice)]
                            : checked.filter((id) => id !== tick(step.choice)),
                        )
                      }
                    />
                    <div className="min-w-0 flex-1 space-y-1">
                      <p className="m-0 text-xs font-medium text-muted-foreground">
                        {step.menu === step.choice ? jump(step.menu) : displayTitle(step.menu)}
                      </p>
                      {step.conditional === true && (
                        <p data-plan-conditional className="m-0 text-xs text-[var(--accent-sky-deep)]">
                          {m.ui_plan_if_shown({}, locale)}
                        </p>
                      )}
                      {alternatives.length > 0 && !checked.includes(tick(step.choice)) && (
                        <p data-save-here={step.menu} className="text-xs text-amber-900">
                          {m.ui_save_here({}, locale)}
                        </p>
                      )}
                      {step.menu === step.choice ? answerLabel(model, step.menu, step.choice) : jump(step.choice)}
                      {alternatives.length > 0 && (
                        <details className="text-xs text-amber-900" data-save-other>
                          <summary className="cursor-pointer">{m.ui_save_other({}, locale)}</summary>
                          {alternatives.map((arm) => (
                            <div key={arm.choice} className="space-y-1 py-1">
                              {arm.destinations.map((dest) => (
                                <div key={dest.id}>
                                  <p>{m.ui_save_reload({ choice: arm.label, goals: dest.label }, locale)}</p>
                                  {dest.prior.map((reason, i) => (
                                    <p key={i}>{reason.label}</p>
                                  ))}
                                </div>
                              ))}
                              {arm.destinations.some((d) => d.followUp) && <p>{m.ui_save_follow_up({}, locale)}</p>}
                            </div>
                          ))}
                          {step.variable && <p>{m.ui_save_absent({}, locale)}</p>}
                          {check(step.menu)}
                        </details>
                      )}
                    </div>
                  </li>
                )
              })}
            </ul>
          </section>
        )
      })}
    </>
  )
}
