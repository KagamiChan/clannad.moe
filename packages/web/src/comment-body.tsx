import { createContext, useContext, type ReactNode } from 'react'
import type { PathOverlay } from '@clannad/core/planner-types'
import cards from './generated/reference-cards.json'
import { plannerState, type ReferenceCard } from './node-schema'
import { Link, type HistoryState } from '@tanstack/react-router'
import { cn } from '@/lib/utils'
import { qualifyCommentLinks } from './comment-template'
import { EventBadge, ReferenceIcon, trapOutline } from './flowchart-node-card'
import { localeSeparator, m, sectionTitle, type Lang } from './i18n'
import { RouteIcon } from './icons'
import { manifest, routeEntry, sectionLink } from './manifest'
import type { CommentSelectSegment, GraphNode, GuidanceRule } from '@clannad/core/types'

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

export function OptionEventSection({
  groups,
  lang,
  embedded = false,
}: {
  groups: Comment['optionGroups']
  lang: Lang
  embedded?: boolean
}) {
  if (!groups.length) return null
  return (
    <section className={embedded ? 'grid gap-2' : sectionClass}>
      <h3 className={embedded ? 'm-0 text-sm font-semibold text-[var(--accent-sky-deep)]' : headingClass}>
        {m.ui_affected_events({}, { locale: lang })}
      </h3>
      {groups.map((group, i) => (
        <EventFlags key={i} group={{ ...group, events: [] }} lang={lang} />
      ))}
    </section>
  )
}

export const ReferenceOverlay = createContext<PathOverlay | undefined>(undefined)
const referenceCards = cards as Record<string, ReferenceCard>

type Reference = Extract<CommentSelectSegment, { kind: 'ref' }>['ref']

export function ReferenceToken({
  reference,
  children,
  className,
  render,
}: {
  reference: { nodeId: string } | { routeId: string }
  children: ReactNode
  className?: string
  render?: (props: { className: string; children: ReactNode }) => ReactNode
}) {
  const overlay = useContext(ReferenceOverlay)
  const planner =
    'nodeId' in reference ? plannerState(referenceCards[reference.nodeId].kind, reference.nodeId, overlay) : undefined
  const props = {
    className: cn(
      'border-[var(--border-soft)] bg-white/85 text-[var(--accent-sky-deep)] [&>svg]:text-current',
      planner === 'trap' && trapOutline,
      'token-ref box-decoration-clone rounded border px-1 py-px font-medium wrap-anywhere [&>svg]:mt-0 [&>svg]:mr-0.5 [&>svg]:inline [&>svg]:size-[13px] [&>svg]:align-[-2px]',
      'underline decoration-current/30 underline-offset-2 transition-colors hover:decoration-current',
      className,
    ),
    children: (
      <>
        {'routeId' in reference ? (
          <RouteIcon routeId={reference.routeId} size={13} className="shrink-0" aria-hidden="true" />
        ) : (
          <ReferenceIcon card={referenceCards[reference.nodeId]} />
        )}
        {children}
      </>
    ),
  }
  return render ? render(props) : <span {...props} />
}

export function ReferenceLink({
  state,
  reference,
  lang,
  children,
  className,
}: {
  state?: HistoryState
  reference: Reference
  lang: Lang
  children: ReactNode
  className?: string
}) {
  const target = segmentTarget(reference)
  return (
    <ReferenceToken
      reference={reference}
      className={className}
      render={
        target
          ? (props) => (
              <Link
                {...props}
                resetScroll={false}
                state={state}
                {...sectionLink(target.sectionId, lang)}
                search={target.node ? { node: target.node } : {}}
              />
            )
          : undefined
      }
    >
      {children}
    </ReferenceToken>
  )
}

export function CommentSegments({ segments, lang }: { segments: CommentSelectSegment[]; lang: Lang }) {
  return segments.map((segment, i) =>
    segment.kind === 'text' ? (
      <span key={i}>{segment.text}</span>
    ) : (
      <ReferenceLink key={i} reference={segment.ref} lang={lang}>
        {segment.text}
      </ReferenceLink>
    ),
  )
}

export function ConditionRules({ rules, lang }: { rules: (GuidanceRule & { id?: string })[]; lang: Lang }) {
  return (
    <ol className="grid list-none gap-2 p-0 text-sm leading-[1.7]">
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
              {localeSeparator(lang)}
            </>
          )}
          <CommentSegments
            segments={qualifyCommentLinks(rule.segments, (id) => sectionTitle(lang, id), lang)}
            lang={lang}
          />
        </li>
      ))}
    </ol>
  )
}

function hintLines(segments: CommentSelectSegment[]) {
  const lines: CommentSelectSegment[][] = [[]]
  for (const segment of segments) {
    if (segment.kind === 'ref') {
      lines.at(-1)!.push(segment)
      continue
    }
    for (const [index, text] of segment.text.split('\n').entries()) {
      if (index) lines.push([])
      if (text) lines.at(-1)!.push({ kind: 'text', text })
    }
  }
  return lines
}

export function ChoiceHint({ segments, lang }: { segments: Comment['selectSegments']; lang: Lang }) {
  if (!segments.length) return null
  const lines = hintLines(qualifyCommentLinks(segments, (id) => sectionTitle(lang, id), lang))
  const bodyClass = 'm-0 text-[0.88rem] leading-[1.75] text-[var(--ink-primary)]'
  return (
    <section className="rounded-xl border border-[#c7dff4] bg-[#f2f8fe] px-3.5 py-2.5">
      <h3 className="m-0 mb-1 text-[0.78rem] font-semibold tracking-[0.03em] text-[#1f5c96]">
        {m.ui_choice_hint({}, { locale: lang })}
      </h3>
      {lines.length === 1 ? (
        <p className={bodyClass}>
          <CommentSegments segments={lines[0]} lang={lang} />
        </p>
      ) : (
        <ul className={cn(bodyClass, 'list-none space-y-2 p-0')}>
          {lines.map(([first, ...rest], index) => {
            const bullet = first?.kind === 'text' && first.text.startsWith('• ')
            return (
              <li key={index} className={cn('min-h-lh', bullet && 'ml-4 list-disc marker:text-[#5382ab]')}>
                <CommentSegments
                  segments={bullet ? [{ kind: 'text', text: first.text.slice(2) }, ...rest] : lines[index]}
                  lang={lang}
                />
              </li>
            )
          })}
        </ul>
      )}
    </section>
  )
}

export function OptionPathSection({
  optionGroups,
  lang,
  heading,
}: {
  optionGroups: Comment['optionGroups']
  lang: Lang
  heading?: string | null
}) {
  if (!optionGroups.length) return null
  const label = heading === undefined ? m.ui_choice_path({}, { locale: lang }) : heading
  return (
    <section className={heading === null ? undefined : sectionClass}>
      {label && <h3 className={headingClass}>{label}</h3>}
      {optionGroups.map((g, i) => (
        <div key={i}>
          <p className="choices my-1.5 flex flex-wrap items-center gap-1.5">
            {g.choices.map((choice, j) => {
              // A linked path chip navigates to the canonical option card.
              // Unlinked chips are the manual legend's plain sample text.
              const position = g.choices.length > 1 ? String.fromCharCode(65 + j) : null
              const marker = position && (
                <>
                  <span aria-hidden="true" className="text-xs font-bold">
                    {position}
                  </span>
                  <span className="sr-only">{m.ui_choice_position({ position }, { locale: lang })} </span>
                </>
              )
              return (
                <span key={j} className="inline-flex min-w-0 items-center gap-1.5">
                  {j > 0 && <span aria-hidden="true">→</span>}
                  {choice.ref ? (
                    <ReferenceLink
                      lang={lang}
                      reference={{ kind: 'node', ...choice.ref }}
                      className="choice inline-flex items-center gap-1 text-[0.84rem]"
                    >
                      {marker}
                      {choice.text}
                    </ReferenceLink>
                  ) : (
                    <span className="choice inline-flex items-center gap-1 rounded-md border border-[var(--border-soft)] bg-[#f8fbfe] px-2 py-0.5 text-[0.84rem] text-[var(--ink-primary)]">
                      {marker}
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
  )
}

const bulletLineRe = /(?:^|\n)[•●▪][ \t]+/
const leadingBulletRe = /^[•●▪][ \t]+/
const splitBulletRe = /\n[•●▪][ \t]+/

function parseSummaryBlocks(
  summary: string,
  segments?: CommentSelectSegment[],
): { lead: CommentSelectSegment[]; bullets: CommentSelectSegment[][] } | null {
  if (!bulletLineRe.test(summary)) return null
  const items: CommentSelectSegment[][] = [[]]
  const source: CommentSelectSegment[] = segments ?? [{ kind: 'text', text: summary }]
  for (const segment of source) {
    if (segment.kind === 'ref') {
      items.at(-1)!.push(segment)
      continue
    }
    const lines = segment.text.split(splitBulletRe)
    for (const [index, line] of lines.entries()) {
      if (index) items.push([])
      const row = items.at(-1)!
      const text = row.length ? line : line.replace(leadingBulletRe, '')
      if (text) row.push({ kind: 'text', text })
    }
  }
  const startsWithBullet = leadingBulletRe.test(summary)
  return startsWithBullet ? { lead: [], bullets: items } : { lead: items[0], bullets: items.slice(1) }
}

export function CommentBody({
  comment,
  rules,
  lang,
  headerEvents = false,
  caution,
  includeCaution = true,
  optionGroups = comment.optionGroups,
  pathsHeading,
}: {
  comment: Comment
  rules?: (GuidanceRule & { id?: string })[]
  lang: Lang
  headerEvents?: boolean
  caution?: ReactNode
  includeCaution?: boolean
  optionGroups?: Comment['optionGroups']
  pathsHeading?: string | null
}) {
  const secondary = rules?.length || comment.selectSegments.length || (includeCaution && comment.caution)
  const summaryClass = cn(bodyParaClass, secondary && 'text-sm text-muted-foreground')
  const summaryBlocks = comment.summary ? parseSummaryBlocks(comment.summary, comment.summarySegments) : null
  return (
    <>
      {comment.summary &&
        (summaryBlocks ? (
          <>
            {summaryBlocks.lead.length > 0 && (
              <p className={summaryClass}>
                <CommentSegments segments={summaryBlocks.lead} lang={lang} />
              </p>
            )}
            <ul className={cn(summaryClass, 'list-disc pl-5')}>
              {summaryBlocks.bullets.map((item, index) => (
                <li key={index}>
                  <CommentSegments segments={item} lang={lang} />
                </li>
              ))}
            </ul>
          </>
        ) : (
          <p className={summaryClass}>
            {comment.summarySegments ? (
              <CommentSegments segments={comment.summarySegments} lang={lang} />
            ) : (
              comment.summary
            )}
          </p>
        ))}
      <OptionPathSection optionGroups={optionGroups} lang={lang} heading={pathsHeading} />
      {!comment.optionGroups.length && (comment.events.some(Boolean) || comment.eventNote) && (
        <EventFlags group={headerEvents ? { ...comment, events: [] } : comment} lang={lang} />
      )}
      {!!rules?.length && <ConditionRules rules={rules} lang={lang} />}
      <ChoiceHint segments={comment.selectSegments} lang={lang} />
      {includeCaution &&
        comment.caution &&
        (caution ?? (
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
        ))}
    </>
  )
}
