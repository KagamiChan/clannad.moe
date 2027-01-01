import { useEffect } from 'react'
import { useAnnounce } from '@/components/ui/live-announcer'
import { Alert, AlertTitle } from '@/components/ui/alert'
import { EndingSafeTagBadge } from '@/components/ui/badge'
import { Button } from '@/components/ui/button'
import { Card } from '@/components/ui/card'
import { DisclosureCard } from '@/components/ui/disclosure'
import { Toggle } from '@/components/ui/toggle'
import { Link } from '@tanstack/react-router'
import { ArrowRight, CheckCircle2, ChevronRight, Eye, EyeOff, ListChecks, LockKeyhole, Search } from 'lucide-react'
import { cn } from '@/lib/utils'
import { coreValue, localeSeparator, localeSlash, m, sectionTitle } from './i18n'
import { CommentSegments, ReferenceToken } from './comment-body'
import { qualifyCommentLinks } from './comment-template'
import { sectionLink } from './manifest'
import { isKeyChoice, type Plan } from '@clannad/core/path-planner'
import type { PersistentGate, PlannerTarget } from '@clannad/core/planner-types'
import { MAX_ORBS, plannerClearKey } from '@clannad/core/save'
import { linkClass, pivotClass, type PlannerControls, type PlannerTabProps } from './companion-model'
import { AFTER_STORY_CLEAR_SET, requirementKey, resolveTargetId, routeNotes } from './planner-domain'
import { getSteamAchievement, isAchievementUnlocked } from './steam-achievements'
import { AchievementOverviewView, AchievementSummary } from './achievement-panel'
import { ChapterGoals, OrbRoute, SmartRecommendations, TargetPicker } from './target-picker'
import { HistoryQuestions, PlanChecklist } from './plan-checklist'
import { EndingNote, TargetBadge, answerLabel, historyTitle } from './planner-shared'

export function PlannerTab({ model, planner, picker }: PlannerTabProps) {
  if (picker?.home) {
    const { lang, orbCount, progress } = model
    const domain = model.domain!
    const locale = { locale: lang }
    return (
      <>
        {orbCount < MAX_ORBS && domain.orbTargets.every((item) => domain.isCompleted(item, progress)) && (
          <Alert variant="warm" data-orb-mismatch>
            {m.ui_plan_mismatch({}, locale)}
          </Alert>
        )}
        <SmartRecommendations model={model} school={planner.history.school} />
        <ChapterGoals model={model} focus={planner.focus} />
        <Button
          data-open-catalog
          className="h-auto w-full justify-start py-2 text-left whitespace-normal"
          onClick={() => model.browse('ending')}
        >
          <Search size={15} aria-hidden="true" />
          <span>
            {m.ui_plan_pick({}, locale)}
            <span className="mt-0.5 block text-xs font-normal text-muted-foreground">
              {[m.ui_detail_ending, m.ui_light_orbs, m.ui_plan_event, m.ui_steam]
                .map((label) => label({}, locale))
                .join(localeSeparator(lang))}
            </span>
          </span>
        </Button>
      </>
    )
  }
  if (picker)
    return <TargetPicker focus={planner.focus} model={model} picker={picker} school={planner.history.school} />
  const domain = model.domain!
  const achievement = getSteamAchievement(planner.target)
  if (achievement && achievement.kind !== 'target') {
    return <AchievementOverviewView model={model} item={achievement} school={planner.history.school} />
  }
  const resolvedTargetId = resolveTargetId(planner.target)
  const chosen = domain.plannerTargets.find((item) => item.id === resolvedTargetId)
  if (!chosen || !planner.plan) return null
  return <ActivePlanView model={model} planner={planner} chosen={chosen} activePlan={planner.plan} />
}

type ActiveProps = Pick<PlannerTabProps, 'model' | 'planner'> & {
  chosen: PlannerTarget
  activePlan: NonNullable<PlannerControls['plan']>
}

function ActivePlanView({ model, planner, chosen, activePlan }: ActiveProps) {
  const domain = model.domain!
  const {
    pathPlanner,
    plannerData,
    plannerClears,
    clearRequirementLabel,
    plannerTargets,
    isCompleted,
    canContinue,
    completionKeys,
    schoolOrder,
  } = domain
  const { lang, progress, choose, displayTitle, chapterTitle, schoolLabel, schoolClearsCount, onToggle } = model
  const { focus, target, history, onHistory, overlay, onOverlay, replayTarget, setReplayTarget } = planner
  const locale = { locale: lang }
  const colon = lang === 'en' ? ': ' : '：'
  const { canReplay } = activePlan
  const { questions, conflict, nextOrb } = activePlan.recovery()
  const conflictSite = conflict && pathPlanner.activeSite(conflict.key, history.start ?? chosen.id)
  const announce = useAnnounce()
  const recorded = conflict && history[conflict.school ? 'school' : 'current']?.[conflict.key]
  const rewindSummary =
    conflict && conflictSite
      ? [
          m.ui_plan_rewind({}, locale),
          ...(conflict.before
            ? [conflict.before.map(displayTitle).join(localeSlash(lang)), m.ui_plan_rewind_then({}, locale)]
            : []),
          conflict.accepts.map((id) => answerLabel(model, conflict.key, id, conflictSite)).join(localeSlash(lang)),
        ].join(localeSeparator(lang))
      : null
  useEffect(() => {
    if (rewindSummary) return announce(rewindSummary, { politeness: 'polite' })
  }, [announce, conflictSite, rewindSummary])
  const achievement = getSteamAchievement(target)
  const showReplay = canReplay && replayTarget === target
  const jump = (id: string, dated = false) => {
    const section = pathPlanner.sectionOf(id)
    if (!section) return null
    return (
      <ReferenceToken
        reference={{ nodeId: id }}
        render={(props) => (
          <Link
            {...props}
            {...sectionLink(section, lang)}
            search={{ node: id }}
            state={{ guideStep: id }}
            resetScroll={false}
            data-plan-node={id}
          />
        )}
      >
        {dated && plannerData.saveDates[id] && displayTitle(plannerData.saveDates[id]) + ' '}
        {displayTitle(id)}
      </ReferenceToken>
    )
  }

  const pivot = (id: string, isOrb = false) => (
    <button type="button" className={pivotClass} onClick={() => choose(id)} data-plan-pivot={id}>
      {(isOrb ? m.ui_companion_get_orb : m.ui_plan_action)({}, locale)}
      <span className="sr-only">{m.ui_companion_get_orb_target({ target: displayTitle(id) }, locale)}</span>
      <span aria-hidden="true" className="ml-1">
        →
      </span>
    </button>
  )

  function missingRequirement(gate: PersistentGate) {
    if (gate.kind === 'clear') {
      const pivotId = plannerClears[gate.flag]
      const label = clearRequirementLabel(gate.flag, lang, displayTitle, chosen)
      const targetItem = plannerTargets.find((item) => item.id === pivotId)
      return (
        <>
          <span className="min-w-0 wrap-anywhere">
            {chosen.kind === 'orb' && gate.matches && m.ui_goal_prior({}, locale) + localeSeparator(lang)}
            {gate.matches ? label : m.ui_plan_clear_absent({ target: label }, locale)}
          </span>
          {gate.matches && pivotId !== chosen.id && targetItem && pivot(pivotId, targetItem.kind === 'orb')}
        </>
      )
    }
    const req = gate.requirement
    if (req.kind === 'event') {
      const event = plannerTargets.find((item) => item.eventKey === req.key)
      return (
        <div className="flex w-full items-center justify-between gap-2">
          <span>
            {m.ui_plan_event_need({ event: coreValue(lang, 'event.' + req.key + '.label', req.key) }, locale)}
          </span>
          {event && event.id !== chosen.id && pivot(event.id)}
        </div>
      )
    }
    const count = 'minimum' in req ? req.minimum : 'maximum' in req ? req.maximum : req.exact
    const held = model.orbCount
    const suggestion = count <= held ? undefined : nextOrb
    return (
      <>
        <span>
          {('maximum' in req
            ? m.ui_plan_need_orbs_max
            : 'minimum' in req && count < MAX_ORBS
              ? m.ui_plan_orbs_min
              : m.ui_plan_orbs_exact)({ count, held }, locale)}
        </span>
        {suggestion?.kind === 'event' && <span>{m.ui_plan_wish({}, locale)}</span>}
        {suggestion && pivot(suggestion.id, suggestion.kind === 'orb')}
      </>
    )
  }

  const decisions = activePlan.choices.filter(isKeyChoice)
  const isAfterTarget = pathPlanner.sectionOf(chosen.id) === 'after-story'
  const achieved = achievement
    ? isAchievementUnlocked(achievement, progress)
    : activePlan.status === 'collected' || isCompleted(chosen, progress)
  const effectiveAchieved = achieved && !showReplay
  const ready = activePlan.status === 'reachable'
  const conditional = activePlan.status === 'conditional'
  const confirming =
    activePlan.status === 'blocked' &&
    activePlan.missing.length > 0 &&
    activePlan.missing.every((gate) => gate.kind === 'history' && !gate.school)
  const StatusIcon = effectiveAchieved ? CheckCircle2 : ready || conditional || confirming ? ListChecks : LockKeyhole
  const count = decisions.length
  const statusText = effectiveAchieved
    ? m.ui_plan_collected({}, locale)
    : conditional
      ? count === 0
        ? m.ui_plan_conditional_none({}, locale)
        : m.ui_plan_conditional({ count }, locale)
      : !ready
        ? activePlan.status === 'unavailable'
          ? (conflict?.school ? m.ui_plan_school_conflict : m.ui_plan_restart)({}, locale)
          : (confirming ? m.ui_plan_confirm : m.ui_plan_blocked)({}, locale)
        : count === 0
          ? m.ui_plan_none({}, locale)
          : m.ui_plan_ready({ count }, locale)

  const persistent = activePlan.missing.filter((g) => g.kind !== 'history')
  const otherRequirements = isAfterTarget
    ? persistent.filter((g) => g.kind !== 'clear' || !g.matches || !AFTER_STORY_CLEAR_SET.has(g.flag))
    : persistent
  const unlock = otherRequirements.length < persistent.length
  const notes = activePlan.conditions
  const { prior, automatic } = routeNotes(activePlan)
  const continueHere = canContinue(focus, chosen.id, history, activePlan)
  const scopes: ('current' | 'school')[] = isAfterTarget ? ['current', 'school'] : ['current']
  const answers = scopes.flatMap((scope) =>
    Object.entries(history[scope] ?? {}).map(([key, answer]) => ({
      scope,
      key,
      answer,
      site: pathPlanner.activeSite(key, history.start ?? chosen.id),
    })),
  )
  const targetMeta = achievement ? undefined : model.nodeIndex?.get(chosen.id)?.endingMeta
  const note = targetMeta?.guideNote
  const noteSegments = targetMeta?.guideNoteSegments
  const { readingNode } = planner
  const section = readingNode && pathPlanner.sectionOf(readingNode)
  const first = activePlan.path[0]
  const outsideRoute = first && !activePlan.path.some((id) => pathPlanner.sectionOf(id) === planner.sectionId)
  const activeReadingSection = !outsideRoute && section === planner.sectionId ? section : undefined
  const position = activeReadingSection && readingNode ? activePlan.path.indexOf(readingNode) : -1
  const nearby =
    position < 0
      ? []
      : activePlan.choices
          .filter(
            (step) =>
              (step.visit >= position || step.choice === readingNode) &&
              pathPlanner.sectionOf(step.menu) === activeReadingSection,
          )
          .slice(0, 3)
  function nearbyAnswer(step: Plan['choices'][number]) {
    if (step.choice === step.menu) return m.ui_plan_menu_exit({}, locale)
    if (step.kind !== 'free') return displayTitle(step.choice)
    const choices = [step.choice, ...step.free]
    const order = plannerData.questions[step.menu]
    if (order) choices.sort((a, b) => order.indexOf(a) - order.indexOf(b))
    return m.ui_plan_free_choice({}, locale) + localeSeparator(lang) + choices.map(displayTitle).join(localeSlash(lang))
  }
  const startLabel = history.start
    ? displayTitle(history.start)
    : isAfterTarget
      ? m.ui_companion_start_after({}, locale)
      : m.ui_companion_start_school({}, locale)

  return (
    <>
      {/* Target summary strip */}
      <Card variant="muted" className="p-2.5 guide-mobile:py-1.5">
        {achievement ? (
          <AchievementSummary item={achievement} model={model} />
        ) : (
          <>
            <div className="flex items-start justify-between gap-2">
              <div className="min-w-0 flex-1">
                <div className="flex flex-wrap items-center gap-1.5">
                  <TargetBadge target={chosen} lang={lang} />
                  <strong className="text-[0.88rem] text-[var(--ink-primary)] wrap-anywhere">
                    {displayTitle(chosen.id)}
                  </strong>
                </div>
                <EndingNote item={chosen} model={model} />
                {targetMeta?.safeTag && (
                  <p className="mt-1 mb-0">
                    <EndingSafeTagBadge data-ending-safe-tag>{targetMeta.safeTag}</EndingSafeTagBadge>
                  </p>
                )}
              </div>
              <Button
                data-change-target
                type="button"
                variant="ghost"
                size="sm"
                className="h-7 shrink-0 px-2 text-xs text-[var(--ink-secondary)]"
                onClick={() => model.browse()}
              >
                {m.ui_companion_change_target({}, locale)}
              </Button>
            </div>
            {completionKeys(chosen).length > 0 && (
              <button
                type="button"
                data-plan-completion
                aria-pressed={achieved}
                className={cn(linkClass, 'mt-2 text-xs')}
                onClick={() => onToggle(chosen.id)}
              >
                {(achieved ? m.ui_plan_undo_done : m.ui_plan_mark_done)({}, locale)}
              </button>
            )}
          </>
        )}
        {!effectiveAchieved && activePlan.overlay && (
          <div className="mt-2 flex flex-wrap gap-2">
            <Button
              data-view-chart
              size="sm"
              variant="default"
              className="flex-1 guide-desktop:hidden"
              onClick={planner.onViewChart}
            >
              {m.ui_companion_view_chart({}, locale)}
              <ArrowRight size={14} aria-hidden="true" />
            </Button>
            <Toggle
              data-planner-overlay-toggle
              pressed={overlay}
              className="h-8 rounded-lg text-xs whitespace-nowrap"
              onPressedChange={onOverlay}
            >
              {overlay ? <Eye size={15} aria-hidden="true" /> : <EyeOff size={15} aria-hidden="true" />}
              {(overlay ? m.ui_plan_clear_overlay : m.ui_plan_overlay)({}, locale)}
            </Toggle>
          </div>
        )}
        {chosen.kind === 'orb' && !effectiveAchieved && (
          <OrbRoute item={chosen} model={model} school={history.school} active={activePlan} />
        )}
        {outsideRoute && activePlan.overlay ? (
          <button
            type="button"
            data-route-start
            className={cn(linkClass, 'mt-2 text-xs')}
            onClick={() => planner.onJumpStep(pathPlanner.sectionOf(first), first)}
          >
            {m.ui_plan_route_start({ chapter: model.chapterTitle(pathPlanner.sectionOf(first)) }, locale)}
          </button>
        ) : (
          activeReadingSection &&
          nearby.length > 0 && (
            <section className="mt-2" data-plan-nearby>
              <h3 className="mb-1 text-xs font-semibold text-[var(--ink-secondary)]">
                {m.ui_plan_nearby({ chapter: model.chapterTitle(activeReadingSection) }, locale)}
              </h3>
              <ol className="divide-y divide-[var(--border-soft)] overflow-hidden rounded-lg border border-[var(--border-soft)] bg-white">
                {nearby.map((step) => (
                  <li key={step.visit}>
                    <button
                      type="button"
                      className="group flex w-full items-center gap-2 px-2.5 py-1.5 text-left text-xs transition-colors wrap-anywhere hover:bg-[var(--accent-sky-soft)]"
                      data-read-menu={step.menu}
                      onClick={() => planner.onJumpStep(activeReadingSection, step.menu)}
                    >
                      <span className="grid min-w-0 flex-1 gap-0.5">
                        <span className="text-[var(--ink-secondary)]">{displayTitle(step.menu)}</span>
                        <span className="font-semibold text-[var(--accent-leaf)]">
                          {step.conditional === true && (
                            <span>
                              {m.ui_plan_pick_if_shown({}, locale)}
                              {localeSeparator(lang)}
                            </span>
                          )}
                          {nearbyAnswer(step)}
                        </span>
                      </span>
                      <ChevronRight
                        size={13}
                        aria-hidden="true"
                        className="shrink-0 text-[var(--ink-muted)]/60 transition-transform group-hover:translate-x-0.5 group-hover:text-[var(--accent-sky-deep)]"
                      />
                    </button>
                  </li>
                ))}
              </ol>
            </section>
          )
        )}
        {note && (
          <p
            data-ending-guide-note
            className="mt-1.5 mb-0 whitespace-pre-line rounded-lg border border-[var(--border-soft)] bg-white px-2.5 py-1.5 text-[0.76rem] leading-relaxed text-[var(--ink-secondary)]"
          >
            {noteSegments ? (
              <CommentSegments
                segments={qualifyCommentLinks(noteSegments, (id) => sectionTitle(lang, id), lang)}
                lang={lang}
              />
            ) : (
              note
            )}
          </p>
        )}
      </Card>

      <Alert
        variant={effectiveAchieved ? 'success' : ready || conditional || confirming ? 'info' : 'warm'}
        live="polite"
        className="flex items-center gap-2 text-[0.82rem] font-semibold guide-mobile:py-1 guide-mobile:text-xs"
      >
        <StatusIcon size={16} className="shrink-0" aria-hidden="true" />
        <span className="min-w-0 flex-1">{statusText}</span>
        {canReplay && (
          <button
            type="button"
            className="shrink-0 rounded-md border border-current/25 bg-white px-2 py-0.5 text-[0.72rem] font-medium text-inherit hover:underline"
            onClick={() => setReplayTarget(showReplay ? '' : target)}
          >
            {(showReplay ? m.ui_companion_hide_replay : m.ui_companion_view_replay)({}, locale)}
          </button>
        )}
      </Alert>

      {!effectiveAchieved &&
        (activePlan.status !== 'blocked' || continueHere || history.start || answers.length > 0) && (
          <div className="flex flex-wrap items-center gap-x-2.5 gap-y-1 rounded-lg border border-[var(--border-soft)] bg-white px-2.5 py-1.5 text-xs text-[var(--ink-secondary)] guide-mobile:py-1">
            <span className="font-medium">
              {m.ui_companion_start_label({}, locale)}
              {colon}
              {startLabel}
            </span>
            {continueHere && (
              <button
                type="button"
                data-plan-from-card
                className={linkClass}
                onClick={() => onHistory({ school: history.school, start: focus })}
              >
                {m.ui_plan_from_card({}, locale)}
              </button>
            )}
            {history.start && (
              <button
                type="button"
                data-plan-from-title
                className={linkClass}
                onClick={() => onHistory({ school: history.school })}
              >
                {(isAfterTarget ? m.ui_plan_from_after : m.ui_plan_from_title)({}, locale)}
              </button>
            )}
            {answers.length > 0 && (
              <button
                type="button"
                className={linkClass}
                onClick={() => onHistory({ start: history.start, school: isAfterTarget ? undefined : history.school })}
              >
                {m.ui_plan_history_reset({}, locale)}
              </button>
            )}
          </div>
        )}

      {conflict && conflictSite && (
        <Alert variant="warm" data-plan-rewind className="space-y-1 text-sm">
          {recorded && (
            <div data-recovery-record>
              {m.ui_goal_recorded({}, locale)}
              {localeSeparator(lang)}
              {jump(pathPlanner.siteChoice(conflictSite, recorded), true)}
            </div>
          )}
          <strong>{m.ui_plan_rewind({}, locale)}</strong>
          {conflict.before && (
            <>
              <div>
                {conflict.before.map((choice, i) => (
                  <span key={choice}>
                    {i > 0 && localeSlash(lang)}
                    {jump(choice, true)}
                  </span>
                ))}
              </div>
              <strong>{m.ui_plan_rewind_then({}, locale)}</strong>
            </>
          )}
          {conflictSite !== conflict.key && <div>{jump(conflictSite, true)}</div>}
          <div>
            {conflict.accepts.map((id, index) => (
              <span key={id ?? 'skip'}>
                {index > 0 && localeSlash(lang)}
                {id && id !== conflict.key ? (
                  jump(pathPlanner.siteChoice(conflictSite, id), true)
                ) : (
                  <>
                    {jump(conflictSite, true)}
                    {localeSeparator(lang)}
                    {answerLabel(model, conflict.key, id)}
                  </>
                )}
              </span>
            ))}
          </div>
        </Alert>
      )}

      {/* Missing prerequisites */}
      {unlock && (
        <Alert variant="warm" role="group" data-plan-unlock className="space-y-2">
          <AlertTitle>{m.ui_plan_unlock_title({ done: schoolClearsCount }, locale)}</AlertTitle>
          <details>
            <summary className="cursor-pointer py-1 font-medium">{m.ui_plan_remaining({}, locale)}</summary>
            <ul className="divide-y divide-[var(--accent-gold-border)]/70">
              {schoolOrder
                .filter((flag) => !progress.includes(plannerClearKey(flag)))
                .map((flag) => {
                  const id = plannerClears[flag]
                  return (
                    <li key={flag} className="flex items-center justify-between gap-2 py-2">
                      <span>{schoolLabel(id)}</span>
                      {pivot(id)}
                    </li>
                  )
                })}
            </ul>
          </details>
        </Alert>
      )}
      {!effectiveAchieved && otherRequirements.length > 0 && (
        <ul
          className="divide-y divide-[var(--accent-gold-border)]/70 rounded-xl border border-[var(--accent-gold-border)] bg-[var(--accent-gold-soft)]/40 px-3 py-1 text-xs"
          aria-label={m.ui_plan_blocked({}, locale)}
        >
          {otherRequirements.map((gate) => (
            <li className="flex items-center justify-between gap-2 py-2" key={requirementKey(gate)}>
              {missingRequirement(gate)}
            </li>
          ))}
        </ul>
      )}

      {!effectiveAchieved &&
        activePlan.inferred?.map(([key, answer]) => {
          const site = pathPlanner.activeSite(key, history.start)
          return (
            <p className="text-xs" key={key} data-plan-inferred={key}>
              <strong>{m.ui_plan_critical({}, locale)}</strong>
              {localeSeparator(lang)}
              {historyTitle(domain, site, displayTitle, chapterTitle, lang)}
              {colon}
              {answerLabel(model, key, answer, site)}
            </p>
          )
        })}
      {!effectiveAchieved && answers.length > 0 && (
        <div className="flex flex-wrap gap-1">
          <h4 className="w-full text-xs font-semibold">{m.ui_plan_confirmed({}, locale)}</h4>
          {answers.map(({ scope, key, answer, site }) => (
            <button
              key={scope + key}
              type="button"
              data-answer={key}
              className="rounded-lg bg-[var(--accent-sky-soft)] px-2 py-1 text-left text-xs text-[var(--accent-sky-deep)]"
              onClick={() => {
                const remaining = { ...history[scope] }
                delete remaining[key]
                onHistory({ ...history, [scope]: remaining })
              }}
            >
              {historyTitle(domain, site, displayTitle, chapterTitle, lang, {
                colon,
                answer: answerLabel(model, key, answer, site),
              })}
            </button>
          ))}
        </div>
      )}

      {effectiveAchieved && chosen.kind === 'good' && <p className="text-sm">{m.ui_save_finished({}, locale)}</p>}
      {!effectiveAchieved && questions.length > 0 && (
        <HistoryQuestions model={model} planner={planner} inputs={questions} />
      )}
      {/* Keep unresolved choices visible alongside known traps. */}
      {!effectiveAchieved && (ready || conditional) && count > 0 && (
        <DisclosureCard key={'choices-' + target} data-plan-checklist summary={m.ui_plan_choices({}, locale)}>
          <section className="mt-2 grid gap-2">
            <PlanChecklist model={model} planner={planner} decisions={decisions} showReplay={showReplay} jump={jump} />
            {ready && activePlan.choices.every((step) => step.kind === 'free' || decisions.includes(step)) && (
              <p className="m-0 text-xs text-muted-foreground">{m.ui_plan_unlisted({}, locale)}</p>
            )}
          </section>
        </DisclosureCard>
      )}

      {!effectiveAchieved && notes.length > 0 && (
        <DisclosureCard key={target} data-plan-notes summary={m.ui_plan_notes({ count: notes.length }, locale)}>
          {[prior, automatic].map(
            (group) =>
              group.length > 0 && (
                <section key={group === prior ? 'prior' : 'automatic'} className="mt-3 text-xs">
                  <h4 className="font-semibold">
                    {(group === prior ? m.ui_plan_prior : m.ui_plan_automatic)({}, locale)}
                  </h4>
                  <ul className="mt-2 grid gap-1.5">
                    {group.map(({ node, branch, date, skipped }) => (
                      <li key={node}>
                        <span className="text-[var(--ink-secondary)]">
                          {date ? displayTitle(date) : chapterTitle(pathPlanner.sectionOf(node))}
                          {localeSeparator(lang)}
                        </span>
                        {jump(node)}
                        {branch !== node && <> → {jump(branch)}</>}
                        {skipped?.map((key) => (
                          <span key={key} className="block">
                            {displayTitle(pathPlanner.activeSite(key, history.start ?? chosen.id))}
                            {localeSeparator(lang)}
                            {m.ui_plan_history_skip({}, locale)}
                          </span>
                        ))}
                      </li>
                    ))}
                  </ul>
                </section>
              ),
          )}
        </DisclosureCard>
      )}
    </>
  )
}
