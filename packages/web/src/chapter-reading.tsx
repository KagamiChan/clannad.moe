import { Button, buttonVariants } from '@/components/ui/button'
import { EndingSafeTagBadge } from '@/components/ui/badge'
import { Separator } from '@/components/ui/separator'
import { Fragment, useCallback, useEffect, useLayoutEffect, useRef, useState } from 'react'
import { Skeleton } from '@/components/ui/skeleton'
import { getCachedChapter, loadChapter, withLiveSavePoint } from './chapter-content'
import { useAsyncResource } from './use-async-resource'
import type { ChapterContent, ChapterGroup, ChapterPart } from './chapter-types'
import { CardKindPill, ReturnToMenuBadge } from './flowchart-node-card'
import { activeSavePointForMenu, type ActiveSavePoints } from './save-points'
import { BookText, X } from 'lucide-react'
import { localeSeparator, m, type Lang } from './i18n'
import { Link, useHydrated, useLocation } from '@tanstack/react-router'
import { ReferenceToken } from './comment-body'
import { routeOfSection, sectionLink } from './manifest'
import { localizedPath, markdownPath } from './public-pages'

type RenderPart = (part: ChapterPart, index: number) => React.ReactNode

function Group({ group, renderPart }: { group: ChapterGroup; renderPart: RenderPart }) {
  const List = group.ordered ? 'ol' : 'ul'
  const isCommentNote = group.kind === 'commentNote'
  const isEmphasis = group.tier === 'emphasis'
  return (
    <div
      className={
        isEmphasis
          ? 'my-2 rounded-xl border border-[var(--accent-gold-border)] bg-[var(--accent-gold-soft)]/55 p-3 text-[#4e3f22]'
          : 'my-2'
      }
      data-group={group.kind}
      data-note-tier={group.tier}
    >
      {group.label &&
        (isCommentNote ? (
          <h3 className="mt-2 font-semibold">{group.label}</h3>
        ) : (
          <p className={isEmphasis ? 'font-semibold text-amber-900' : 'font-medium'}>
            {group.labelParts?.map(renderPart) ?? group.label}
          </p>
        ))}
      {(group.noteParts?.length || group.note) && (
        <p className={isCommentNote ? 'my-2 whitespace-pre-line' : undefined}>
          {group.noteParts ? group.noteParts.map(renderPart) : group.note}
        </p>
      )}
      {group.annotation && (
        <p>
          <em>{group.annotationParts?.map(renderPart) ?? group.annotation}</em>
        </p>
      )}
      {group.itemsLabel && <p className="font-medium">{group.itemsLabel}</p>}
      {group.items.length > 0 && (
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
      )}
    </div>
  )
}

export function ChapterReading({
  chapter: initial,
  savePoints,
  lang,
  sectionId,
  open,
  onToggle,
  onJump,
}: {
  chapter: ChapterContent | null
  savePoints?: ActiveSavePoints
  lang: Lang
  sectionId: string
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

  const renderPart: RenderPart = (part, index) => {
    const { target } = part
    const nodeId = target?.nodeId
    const label = part.text
    if (!target) return label
    const section = target.sectionId

    const reference = nodeId ? { nodeId } : { routeId: routeOfSection(section)!.id }
    return (
      <ReferenceToken
        key={index}
        reference={reference}
        render={(props) =>
          section === sectionId && nodeId ? (
            <a {...props} href={'#' + nodeId} />
          ) : (
            <Link
              {...props}
              {...sectionLink(section, lang)}
              hash={nodeId}
              resetScroll={false}
              hashScrollIntoView={false}
            />
          )
        }
      >
        {label}
      </ReferenceToken>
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
          className="absolute inset-x-0 top-full z-[5] flex flex-col overflow-hidden select-text bg-card whitespace-pre-line leading-relaxed text-[var(--ink-secondary)] wrap-anywhere"
        >
          <header className="flex shrink-0 items-center justify-between gap-2 border-b border-[var(--border-soft)] bg-card py-2">
            <strong className="min-w-0 leading-snug">
              {chapter.route === chapter.title ? chapter.title : chapter.route + localeSeparator(lang) + chapter.title}
            </strong>
            <Button
              size="icon"
              className="shrink-0"
              aria-label={m.ui_chapter_reading_close({}, { locale: lang })}
              onClick={() => {
                const panel = details.current!
                panel.open = false
                panel.querySelector('summary')?.focus()
              }}
            >
              <X size={18} />
            </Button>
          </header>
          <div className="chapter-reading-body min-h-0 flex-1 overflow-auto overscroll-contain scroll-py-2 pb-4">
            <p className="mt-3 text-sm">
              <a href={localizedPath(lang, markdownPath(sectionId))} className="underline">
                {m.ui_chapter_markdown({}, { locale: lang })}
              </a>
            </p>
            {/* Keep the text searchable while the chart owns fragment navigation. */}
            <ol className="mt-4 list-none">
              {chapter.nodes.map((node) => {
                const groups = savePoints
                  ? withLiveSavePoint(
                      node.groups,
                      activeSavePointForMenu(savePoints, node.id) ??
                        savePoints.returns.find((entry) => entry.menu === node.id),
                      lang,
                    )
                  : node.groups
                return (
                  <li
                    key={node.id}
                    id={!hydrated || open ? node.id : undefined}
                    tabIndex={-1}
                    className="scroll-mt-2 pb-3"
                  >
                    <Separator className="mb-3" />
                    <p className="mb-1 flex flex-wrap items-center gap-1.5">
                      <CardKindPill
                        lang={lang}
                        kind={node.cardKind}
                        semanticKind={node.semanticKind}
                        endingKind={node.endingKind}
                        positiveEnding={node.positiveEnding}
                        title={node.title}
                      />
                      {node.returnsToMenu && <ReturnToMenuBadge lang={lang} />}
                      {node.safeTag && <EndingSafeTagBadge>{node.safeTag}</EndingSafeTagBadge>}
                    </p>
                    <h2 className="inline font-semibold text-[var(--accent-sky-deep)]">{node.title}</h2>{' '}
                    <ReferenceToken
                      reference={{ nodeId: node.id }}
                      className="text-xs"
                      render={(props) => <a {...props} data-chart href={'#' + node.id} />}
                    >
                      {m.ui_view_card({}, { locale: lang })}
                    </ReferenceToken>
                    {node.parentLink && (
                      <p className="mt-1 text-sm" data-parent-link="">
                        <span className="font-medium">{node.parentLink.label}</span>
                        {localeSeparator(lang)}
                        {node.parentLink.parts.map(renderPart)}
                      </p>
                    )}
                    {node.notes.map((note) => (
                      <Fragment key={note.id}>
                        {(!note.parts || note.parts.length > 0) && (
                          <p className="my-2 whitespace-pre-line">
                            {note.parts ? note.parts.map(renderPart) : note.text}
                          </p>
                        )}
                        {note.bullets && note.bullets.length > 0 && (
                          <ul className="my-2 list-disc pl-5">
                            {note.bullets.map((item, index) => (
                              <li key={index}>{item.parts.map(renderPart)}</li>
                            ))}
                          </ul>
                        )}
                      </Fragment>
                    ))}
                    {groups.map((group, index) => (
                      <Group key={index} group={group} renderPart={renderPart} />
                    ))}
                  </li>
                )
              })}
            </ol>
          </div>
        </section>
      )}
    </details>
  )
}
