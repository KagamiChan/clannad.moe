import { useState } from 'react'
import { ExternalLink } from 'lucide-react'
import { m, type Lang } from '../i18n'
import { timeline, type TimelineCategory, type TimelineId } from './timeline'

const CATEGORY_STYLES: Record<TimelineCategory, string> = {
  audio: 'border-[#d7c7eb] bg-[#f5effc] text-[#64478b]',
  print: 'border-[#eac9ae] bg-[#fff3e9] text-[#844622]',
  pc: 'border-[var(--accent-sky-border)] bg-[var(--accent-sky-soft)] text-[var(--accent-sky-deep)]',
  mobile: 'border-[#aadbdc] bg-[#effafa] text-[#196064]',
  console: 'border-[#b9dec9] bg-[var(--accent-leaf-soft)] text-[#1f6140]',
  anime: 'border-[#efc4d1] bg-[var(--accent-sakura-soft)] text-[#8f2f4d]',
  update: 'border-[var(--accent-gold-border)] bg-[var(--accent-gold-soft)] text-[#7d500a]',
}

type TimelineItemCopy = {
  title: string
  summary: string
  sourceLabel?: string
}

const filters = ['all', 'games', 'anime', 'audio', 'print'] as const

export function TimelineList({
  lang,
  items,
}: {
  lang: Lang
  items: Record<TimelineId, TimelineItemCopy>
}) {
  const format = new Intl.DateTimeFormat(lang, { dateStyle: 'long', timeZone: 'UTC' })
  const issueMonth = new Intl.DateTimeFormat(lang, { year: 'numeric', month: 'long', timeZone: 'UTC' })
  const locale = { locale: lang }
  const eras = [
    { start: '2004', end: '2010', title: m.ui_timeline_original({}, locale) },
    { start: '2011', end: '2020', title: m.ui_timeline_hd({}, locale) },
  ]
  const labels = {
    all: m.ui_timeline_all({}, locale),
    games: m.ui_timeline_games({}, locale),
    pc: m.ui_timeline_pc({}, locale),
    console: m.ui_timeline_console({}, locale),
    mobile: m.ui_timeline_mobile({}, locale),
    anime: m.ui_timeline_anime({}, locale),
    audio: m.ui_timeline_audio({}, locale),
    print: m.ui_timeline_print({}, locale),
    update: m.ui_timeline_update({}, locale),
  }
  const [filter, setFilter] = useState<(typeof filters)[number]>('all')
  const visible = timeline.filter(({ category }) => {
    const group = category === 'pc' || category === 'console' || category === 'mobile' || category === 'update' ? 'games' : category
    return filter === 'all' || filter === group
  })

  return (
    <div className="release-timeline my-8 space-y-10">
      <div role="group" aria-label={m.ui_timeline_group({}, locale)} className="flex flex-wrap gap-2 [@media(scripting:none)]:hidden">
        {filters.map(key => (
          <button
            key={key}
            type="button"
            aria-pressed={filter === key}
            onClick={() => setFilter(key)}
            className="min-h-9 cursor-pointer rounded-full border border-[var(--border-soft)] bg-white px-3 text-sm font-medium text-[var(--ink-secondary)] hover:border-[var(--accent-sky)] aria-pressed:border-[var(--accent-sky-deep)] aria-pressed:bg-[var(--accent-sky-deep)] aria-pressed:text-white"
          >
            {labels[key]}
          </button>
        ))}
      </div>
      {eras.map(era => {
        const releases = visible.filter(({ date }) => date >= era.start && date.slice(0, 4) <= era.end)
        if (!releases.length) return null
        return (
          <section key={era.start}>
            <h2 className="mb-4 text-lg font-semibold text-[var(--ink-primary)]">{era.title}</h2>
            <ol className="relative my-0 ml-2 list-none pl-[var(--rail-gap)] [--rail-gap:1.375rem] sm:ml-2.5 sm:[--rail-gap:2rem]">
              {releases.map((milestone) => {
                const { id, date, category } = milestone
                const source = 'source' in milestone ? milestone.source : undefined
                const copy = items[id]
                return (
                  <li key={id} className="relative pb-4 last:pb-0">
                    <span aria-hidden="true" className="timeline-dot" data-category={category} />
                    <div className="rounded-xl border border-[var(--border-soft)] bg-white px-4 py-4 shadow-[var(--shadow-card)] transition-all duration-150 hover:border-[var(--accent-sky-border)] hover:shadow-[var(--shadow-card-hover)] sm:px-5">
                      <div className="flex flex-wrap items-center gap-2">
                        <time
                          dateTime={date}
                          className="text-[0.8rem] font-medium tabular-nums tracking-[0.02em] text-[var(--ink-muted)]"
                        >
                          {(date.length === 7 ? issueMonth : format).format(new Date(date))}
                        </time>
                        <span
                          className={`inline-flex items-center rounded-full border px-2.5 py-0.5 text-[0.72rem] font-medium ${CATEGORY_STYLES[category]}`}
                        >
                          {labels[category]}
                        </span>
                      </div>
                      <h3 className="mt-2.5 mb-0 border-0 p-0 text-[1.02rem] font-semibold leading-snug text-[var(--ink-primary)]">
                        {copy.title}
                      </h3>
                      <p className="mt-1.5 mb-0 text-[0.91rem] leading-relaxed text-[var(--ink-secondary)]">
                        {copy.summary}
                      </p>
                      {source && (
                        <div className="mt-2.5">
                          <a
                            href={source}
                            target="_blank"
                            rel="noopener noreferrer"
                            className="inline-flex items-center gap-1 text-[0.82rem] font-medium text-[var(--accent-sky)] !no-underline transition-colors hover:text-[var(--accent-sky-deep)]"
                          >
                            <span>{copy.sourceLabel ?? m.ui_timeline_source({}, locale)}</span>
                            <ExternalLink size={12} strokeWidth={2} aria-hidden="true" />
                          </a>
                        </div>
                      )}
                    </div>
                  </li>
                )
              })}
            </ol>
          </section>
        )
      })}
    </div>
  )
}
