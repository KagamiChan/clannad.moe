import { Button, buttonVariants } from '@/components/ui/button'
import { Badge, badgeVariants } from '@/components/ui/badge'
import { Separator } from '@/components/ui/separator'
import { useCallback, useEffect, useLayoutEffect, useRef, useState } from 'react'
import { Skeleton } from '@/components/ui/skeleton'
import { getCachedChapter, loadChapter } from './chapter-content'
import { useAsyncResource } from './use-async-resource'
import type { ChapterContent, ChapterGroup, ChapterPart } from './chapter-types'
import { BookText, X } from 'lucide-react'
import { m, type Lang } from './i18n'
import { Link, useHydrated, useLocation } from '@tanstack/react-router'
import { sectionLink } from './manifest'
import { localizedPath, markdownPath } from './public-pages'
import { permitted, visibleText } from './visibility'

type RenderPart = (part: ChapterPart, index: number) => React.ReactNode

function Group({ group, renderPart }: { group: ChapterGroup; renderPart: RenderPart }) {
  const List = group.ordered ? 'ol' : 'ul'
  return (
    <div className="my-2" data-group={group.kind}>
      {group.label && <p className="font-medium">{group.label}</p>}
      {group.note && <p>{group.note}</p>}
      {group.annotation && (
        <p>
          <em>{group.annotation}</em>
        </p>
      )}
      {group.itemsLabel && <p className="font-medium">{group.itemsLabel}</p>}
      <List className={group.ordered ? 'list-decimal pl-6' : 'list-disc pl-6'}>
        {group.items.map(({ parts, groups }, index) => (
          <li key={index}>
            {parts.map(renderPart)}
            {groups?.map((child, childIndex) => (
              <Group key={childIndex} group={child} renderPart={renderPart} />
            ))}
          </li>
        ))}
      </List>
    </div>
  )
}

export function ChapterReading({
  chapter: initial,
  lang,
  sectionId,
  spoilerShield,
  open,
  onToggle,
  onJump,
}: {
  chapter: ChapterContent | null
  lang: Lang
  sectionId: string
  spoilerShield: boolean
  open: boolean
  onToggle: (open: boolean) => void
  onJump: (section: string, nodeId: string) => void
}) {
  const hydrated = useHydrated()
  const details = useRef<HTMLDetailsElement>(null)
  // A native fragment can expand the server-rendered disclosure before hydration.
  // Reconcile it before the queued toggle opens reading mode.
  const hash = useLocation({ select: (location) => location.hash })
  useLayoutEffect(() => {
    if (details.current) details.current.open = open
  }, [open, hash])

  const [warmed, setWarmed] = useState<ChapterContent | null>(null)
  const cached =
    initial ??
    getCachedChapter(sectionId, lang) ??
    (warmed && warmed.sectionId === sectionId && warmed.lang === lang ? warmed : null)
  const load = useCallback((id: string) => loadChapter(id, lang), [lang])
  const resource = useAsyncResource(load, open && !cached ? sectionId : undefined)
  const chapter = cached ?? resource.value?.content

  useEffect(() => {
    const { connection } = navigator as Navigator & { connection?: { saveData?: boolean } }
    if (initial || connection?.saveData || getCachedChapter(sectionId, lang)) return
    let active = true
    // A failed speculative load is evicted and retried on demand.
    const warm = () => {
      void load(sectionId)
        .then((result) => {
          if (active && result) setWarmed(result.content)
        })
        .catch(() => {})
    }
    if (window.requestIdleCallback) {
      const id = window.requestIdleCallback(warm)
      return () => {
        active = false
        window.cancelIdleCallback(id)
      }
    }
    const timer = window.setTimeout(warm, 800)
    return () => {
      active = false
      window.clearTimeout(timer)
    }
  }, [initial, lang, load, sectionId])

  const hidden = m.ui_spoiler_hidden({}, { locale: lang })
  const renderPart: RenderPart = (part, index) => {
    const { target } = part
    const nodeId = target?.nodeId
    const label = visibleText(part, spoilerShield, hidden)
    if (!target) return label
    const section = target.sectionId

    // Local fragments move focus inside the open reading panel without changing the URL.
    if (section === sectionId && nodeId) {
      return (
        <a key={index} className="underline" href={'#' + nodeId}>
          {label}
        </a>
      )
    }
    return (
      <Link
        key={index}
        className="underline"
        {...sectionLink(section, lang)}
        hash={nodeId}
        resetScroll={false}
        hashScrollIntoView={false}
      >
        {label}
      </Link>
    )
  }
  return (
    <details
      className="chapter-reading group"
      ref={details}
      open={open}
      onToggle={(event) => {
        // Find in page can expand the panel without activating its summary.
        if (event.currentTarget.open !== open) onToggle(event.currentTarget.open)
      }}
      onClick={(event) => {
        if (event.defaultPrevented || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return
        const link = (event.target as Element).closest('a')
        if (!link?.hash || link.origin !== location.origin) return
        if (!link.getAttribute('href')?.startsWith('#')) return
        event.preventDefault()
        const id = link.hash.slice(1)
        const target = document.getElementById(id)
        if (!link.hasAttribute('data-chart') && target && event.currentTarget.contains(target)) {
          target.scrollIntoView({ block: 'start' })
          target.focus({ preventScroll: true })
        } else onJump(sectionId, id)
      }}
    >
      <summary
        title={m.ui_chapter_reading({}, { locale: lang })}
        className={buttonVariants({ variant: 'mast', size: 'sm', className: 'list-none align-middle' })}
      >
        <BookText size={16} aria-hidden="true" />
        <span className="reading-label">{m.ui_chapter_reading({}, { locale: lang })}</span>
      </summary>
      {!chapter ? (
        open && (
          <section className="absolute inset-x-0 top-full z-[5] grid gap-4 bg-card p-5" aria-busy={!resource.failed}>
            {resource.failed ? (
              <div role="alert">
                {m.ui_load_failed({}, { locale: lang })}{' '}
                <Button variant="outline" size="sm" onClick={resource.retry}>
                  {m.ui_planner_retry({}, { locale: lang })}
                </Button>
              </div>
            ) : (
              <>
                <Skeleton className="h-6 w-1/3" />
                <Skeleton className="h-4 w-5/6" />
                <Skeleton className="h-4 w-2/3" />
              </>
            )}
          </section>
        )
      ) : (
        <section
          aria-label={chapter.title}
          className="absolute inset-x-0 top-full z-[5] overflow-auto select-text bg-card px-5 pb-4 whitespace-pre-line leading-relaxed text-[var(--ink-secondary)] [overflow-wrap:anywhere]"
        >
          <header className="sticky top-0 flex items-center justify-between gap-2 border-b border-[var(--border-soft)] bg-card py-2">
            <strong className="min-w-0 leading-snug">
              {chapter.route === chapter.title ? chapter.title : chapter.route + ' · ' + chapter.title}
            </strong>
            <Button
              size="icon"
              className="shrink-0"
              aria-label={m.ui_close({}, { locale: lang })}
              onClick={() => {
                const panel = details.current!
                panel.open = false
                panel.querySelector('summary')?.focus()
              }}
            >
              <X size={18} />
            </Button>
          </header>
          <p className="mt-3 text-sm">
            <a href={localizedPath(lang, markdownPath(sectionId))} className="underline">
              {m.ui_chapter_markdown({}, { locale: lang })}
              {spoilerShield && (
                <small className={badgeVariants({ variant: 'gold', className: 'ml-1 whitespace-normal' })}>
                  {' '}
                  {m.ui_markdown_spoilers({}, { locale: lang })}
                </small>
              )}
            </a>
          </p>
          {/* Keep the text searchable while the chart owns fragment navigation. */}
          <ol className="mt-4 list-none">
            {chapter.nodes.map((node) => (
              <li
                key={node.id}
                id={!hydrated || open ? node.id : undefined}
                tabIndex={-1}
                className="scroll-mt-14 pb-3"
              >
                <Separator className="mb-3" />
                <p className="mb-1">
                  <Badge variant="sky">{node.kind}</Badge>
                </p>
                <h2 className="inline font-semibold text-[var(--accent-sky-deep)]">
                  {visibleText({ text: node.title, spoiler: node.spoiler }, spoilerShield, hidden)}
                </h2>{' '}
                <a data-chart href={'#' + node.id} className="text-xs font-normal underline">
                  {m.ui_view_card({}, { locale: lang })}
                </a>
                {node.noteHeading && <h3 className="mt-2 font-semibold">{node.noteHeading}</h3>}
                {node.notes
                  .filter((note) => permitted(note.visibility, spoilerShield, 'display'))
                  .map((note) => (
                    <p key={note.id} className="my-2">
                      {note.text}
                    </p>
                  ))}
                {node.groups.map((group, index) => (
                  <Group key={index} group={group} renderPart={renderPart} />
                ))}
              </li>
            ))}
          </ol>
        </section>
      )}
    </details>
  )
}
