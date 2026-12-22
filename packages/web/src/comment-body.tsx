import { Link } from '@tanstack/react-router'
import { Minus, Plus } from 'lucide-react'
import { cn } from '@/lib/utils'
import { qualifyCommentLinks } from './comment-template'
import { EventBadge } from './flowchart-node-card'
import { m, sectionTitle, type Lang } from './i18n'
import { manifest, routeEntry, sectionLink } from './manifest'
import type { GraphNode } from '@clannad/core/types'

type Comment = NonNullable<GraphNode['comment']>
const marks = manifest.assets?.eventMarks ?? []

function EventFlags({
  group,
  lang,
}: {
  group: Pick<Comment, 'events' | 'eventNote' | 'eventNoteSegments'>
  lang: Lang
}) {
  const { events: flags, eventNote: note, eventNoteSegments } = group
  const activeMarks = marks.filter((_, i) => Boolean(flags[i]))
  if (!activeMarks.length && !note) return null
  return (
    <div
      className="eventflags flex flex-col gap-2"
      role="group"
      aria-label={m.ui_event_flags_label({}, { locale: lang })}
    >
      {activeMarks.length > 0 && (
        <div className="flex flex-wrap gap-1.5">
          {activeMarks.map((mark) => (
            <EventBadge full key={mark} lang={lang} mark={mark} />
          ))}
        </div>
      )}
      {note && (
        <p className="m-0 text-[0.84rem] leading-[1.6] text-muted-foreground">
          {eventNoteSegments ? <CommentSegments segments={eventNoteSegments} lang={lang} /> : note}
        </p>
      )}
    </div>
  )
}

function segmentTarget(
  ref: { kind: 'node'; sectionId: string; nodeId: string } | { kind: 'route'; routeId: string },
): { sectionId: string; node: string } | null {
  if (ref.kind === 'node') return ref.sectionId && ref.nodeId ? { sectionId: ref.sectionId, node: ref.nodeId } : null
  const sectionId = routeEntry(ref.routeId)
  return sectionId ? { sectionId, node: '' } : null
}

const sectionClass = 'first:border-0 first:pt-0 mt-[18px] border-t border-[var(--border-soft)] pt-3.5'
const headingClass = 'm-0 mb-2 text-[0.82rem] font-semibold tracking-[0.02em] text-[var(--ink-muted)]'
const bodyParaClass = 'm-0 mb-2.5 whitespace-pre-line text-[0.9rem] text-[var(--ink-secondary)] last:mb-0'

export function OptionEventSection({ groups, lang }: { groups: Comment['optionGroups']; lang: Lang }) {
  if (!groups.length) return null
  return (
    <section className={sectionClass}>
      <h3 className={headingClass}>{m.ui_affected_events({}, { locale: lang })}</h3>
      {groups.map((group, i) => (
        <EventFlags key={i} group={{ ...group, events: [] }} lang={lang} />
      ))}
    </section>
  )
}

function CommentSegments({ segments, lang }: { segments: Comment['selectSegments']; lang: Lang }) {
  return segments.map((segment, i) => {
    if (segment.kind === 'text') return <span key={i}>{segment.text}</span>
    const toneClass = segment.color === 'blue' ? 'blue text-[#1f5c96]' : 'red text-[#a53352]'
    const target = segmentTarget(segment.ref)
    const text = segment.text
    return target ? (
      <Link
        key={i}
        resetScroll={false}
        {...sectionLink(target.sectionId, lang)}
        search={target.node ? { node: target.node } : {}}
        className={cn(
          toneClass,
          'token-ref rounded bg-white/80 px-1 font-medium underline decoration-current/45 underline-offset-2 transition-colors hover:decoration-current',
        )}
      >
        {text}
      </Link>
    ) : (
      <span key={i} className={segment.color === 'blue' ? 'font-semibold text-[var(--ink-primary)]' : toneClass}>
        {text}
      </span>
    )
  })
}

export function ConditionRules({
  rules,
  lang,
}: {
  rules: (NonNullable<Comment['rules']>[number] & { id?: string })[]
  lang: Lang
}) {
  return (
    <ol className="grid list-none gap-1.5 p-0 text-sm leading-relaxed">
      {rules.map((rule, index) => (
        <li
          key={rule.id ?? index}
          data-rule={rule.id}
          className={cn(
            'border-l-2 px-2.5 py-1',
            {
              require: 'border-sky-400',
              exclude: 'border-rose-400',
              case: 'border-slate-300',
              checklist: 'border-indigo-300',
              outcome: 'rounded-lg border-emerald-500 bg-emerald-50 px-3 py-2 font-medium text-emerald-950',
            }[rule.kind],
          )}
        >
          {rule.date && (
            <>
              <b className="inline-block rounded-full bg-white px-2 text-xs tabular-nums text-slate-700">{rule.date}</b>
              {' · '}
            </>
          )}
          <CommentSegments segments={qualifyCommentLinks(rule.segments, (id) => sectionTitle(lang, id))} lang={lang} />
        </li>
      ))}
    </ol>
  )
}

export function ChoiceHint({ segments, lang }: { segments: Comment['selectSegments']; lang: Lang }) {
  if (!segments.length) return null
  return (
    <section className="rounded-xl border border-[#c7dff4] bg-[#f2f8fe] px-3.5 py-2.5">
      <h3 className="m-0 mb-1 text-[0.78rem] font-semibold tracking-[0.03em] text-[#1f5c96]">
        {m.ui_choice_hint({}, { locale: lang })}
      </h3>
      <p className="m-0 whitespace-pre-line text-[0.88rem] leading-[1.6] text-[var(--ink-primary)]">
        <CommentSegments segments={qualifyCommentLinks(segments, (id) => sectionTitle(lang, id))} lang={lang} />
      </p>
    </section>
  )
}

export function CommentBody({
  comment,
  lang,
  headerEvents = false,
  optionGroups = comment.optionGroups,
}: {
  comment: Comment
  lang: Lang
  headerEvents?: boolean
  optionGroups?: Comment['optionGroups']
}) {
  const outcomes = comment.rules?.filter((rule) => rule.kind === 'outcome')
  const supporting = comment.rules?.filter((rule) => rule.kind !== 'outcome')
  const secondary = comment.rules?.length || comment.selectSegments.length || comment.caution
  return (
    <>
      {!!outcomes?.length && <ConditionRules rules={outcomes} lang={lang} />}
      <ChoiceHint segments={comment.selectSegments} lang={lang} />
      {!!supporting?.length && <ConditionRules rules={supporting} lang={lang} />}
      {comment.caution && (
        <section className="rounded-xl border border-[#ead49a] bg-[#fffbf0] px-3.5 py-2.5">
          <h3 className="m-0 mb-1 text-[0.78rem] font-semibold tracking-[0.03em] text-[#7c5312]">
            {m.ui_caution({}, { locale: lang })}
          </h3>
          <p className="m-0 whitespace-pre-line text-[0.88rem] leading-[1.6] text-[#4e3f22]">
            {comment.cautionSegments ? (
              <CommentSegments segments={comment.cautionSegments} lang={lang} />
            ) : (
              <span>{comment.caution}</span>
            )}
          </p>
        </section>
      )}
      {comment.summary && (
        <p className={cn(bodyParaClass, secondary && 'text-sm text-muted-foreground')}>{comment.summary}</p>
      )}
      {optionGroups.length > 0 && (
        <section className={sectionClass}>
          <h3 className={headingClass}>{m.ui_choice_path({}, { locale: lang })}</h3>
          {optionGroups.map((g, i) => (
            <div key={i}>
              <p className="choices my-1.5 flex flex-wrap items-center gap-1.5">
                {g.choices.map((choice, j) => {
                  // A linked path chip navigates to the canonical option card.
                  // Unlinked chips are the manual legend's plain sample text.
                  const target = choice.ref ? { sectionId: choice.ref.sectionId, node: choice.ref.nodeId } : null
                  const polarity =
                    choice.style === '+' ? (
                      <span
                        className="choice-polarity inline-flex shrink-0 items-center text-[#1f623f]"
                        data-choice-polarity="+"
                      >
                        <Plus size={11} strokeWidth={2.6} aria-hidden="true" />
                        <span className="sr-only">{m.ui_choice_positive({}, { locale: lang })}</span>
                      </span>
                    ) : choice.style === '-' ? (
                      <span
                        className="choice-polarity inline-flex shrink-0 items-center text-[#8a580e]"
                        data-choice-polarity="-"
                      >
                        <Minus size={11} strokeWidth={2.6} aria-hidden="true" />
                        <span className="sr-only">{m.ui_choice_negative({}, { locale: lang })}</span>
                      </span>
                    ) : null
                  const className = cn(
                    'choice inline-flex items-center gap-1 rounded-md border bg-[#f8fbfe] px-2 py-0.5 text-[0.84rem] text-[var(--ink-primary)]',
                    choice.style === '+'
                      ? 'a border-[#6fb38e]'
                      : choice.style === '-'
                        ? 'b border-[#cca362]'
                        : 'border-[var(--border-soft)]',
                    target &&
                      'token-ref rounded bg-white/80 px-1 font-medium after:ml-0.5 after:text-xs after:content-["↗"] underline decoration-current/45 underline-offset-2 transition-colors hover:bg-[var(--accent-sky-soft)] hover:decoration-current',
                  )
                  return (
                    <span key={j} className="inline-flex min-w-0 items-center gap-1.5">
                      {j > 0 && <span aria-hidden="true">→</span>}
                      {target ? (
                        <Link
                          resetScroll={false}
                          {...sectionLink(target.sectionId, lang)}
                          search={{ node: target.node }}
                          className={className}
                        >
                          {polarity}
                          {choice.text}
                        </Link>
                      ) : (
                        <span className={className}>
                          {polarity}
                          {choice.text}
                        </span>
                      )}
                    </span>
                  )
                })}
              </p>
              <EventFlags group={g} lang={lang} />
            </div>
          ))}
        </section>
      )}
      {!comment.optionGroups.length && (comment.events.some(Boolean) || comment.eventNote) && (
        <EventFlags group={headerEvents ? { ...comment, events: [] } : comment} lang={lang} />
      )}
    </>
  )
}
