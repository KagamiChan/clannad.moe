import { Button, buttonVariants } from '@/components/ui/button'
import { Badge, badgeVariants } from '@/components/ui/badge'
import { Separator } from '@/components/ui/separator'
import { useLayoutEffect, useRef } from 'react'
import type { ChapterContent, ChapterGroup, ChapterPart } from './chapter-types'
import { BookText, X } from 'lucide-react'
import { m } from './i18n'
import { Link } from '@tanstack/react-router'
import { sectionLink } from './manifest'
import { siteOrigin } from './public-pages'

type RenderPart = (part: ChapterPart, index: number) => React.ReactNode

function Group({ group, renderPart }: { group: ChapterGroup; renderPart: RenderPart }) {
  const List = group.ordered ? 'ol' : 'ul'
  return (
    <div className="my-2" data-group={group.kind}>
      {group.label && <p className="font-medium">{group.label}</p>}
      {group.note && <p>{group.note}</p>}
      <List className={group.ordered ? 'list-decimal pl-6' : 'list-disc pl-6'}>
        {group.items.map(({ parts, groups }, index) => (
          <li key={index}>
            {parts.map(renderPart)}
            {groups?.map((child, childIndex) => <Group key={childIndex} group={child} renderPart={renderPart} />)}
          </li>
        ))}
      </List>
    </div>
  )
}

export function ChapterReading({ chapter, spoilerShield, open, maskTitle, badgeLabel, onToggle, onJump }: {
  chapter: ChapterContent
  spoilerShield: boolean
  open: boolean
  badgeLabel: (key: string, text: string) => string
  maskTitle: (nodeId: string, title: string) => string
  onToggle: (open: boolean) => void
  onJump: (section: string, nodeId: string) => void
}) {
  const details = useRef<HTMLDetailsElement>(null)
  // A native fragment can expand the server-rendered details before hydration.
  useLayoutEffect(() => {
    if (details.current) details.current.open = open
  }, [open])

  const { lang, title, route, nodes, markdown } = chapter
  const renderPart: RenderPart = ({ nodeId, badgeKey, text, href, emphasis }, index) => {
    const label = nodeId ? maskTitle(nodeId, text) : badgeKey ? badgeLabel(badgeKey, text) : text
    if (!href) return emphasis ? <strong key={index}>{label}</strong> : label

    // Local fragments move focus inside the open reading panel without changing the URL.
    if (href.startsWith(chapter.source + '#')) {
      return <a key={index} className="underline" href={href.slice(siteOrigin.length)}>{label}</a>
    }
    const section = href.split('/guide/')[1].split('#')[0]
    return (
      <Link key={index} className="underline" {...sectionLink(section, lang)}
        hash={nodeId} resetScroll={false} hashScrollIntoView={false}>
        {label}
      </Link>
    )
  }
  return (
    <details className="chapter-reading group" ref={details} open={open}
      onToggle={event => {
        // Find in page can expand the panel without activating its summary.
        if (event.currentTarget.open !== open) onToggle(event.currentTarget.open)
      }}
      onClick={event => {
        if (event.defaultPrevented || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return
        const link = (event.target as Element).closest('a')
        if (!link?.hash || link.origin !== location.origin) return
        const sectionId = link.pathname.split('/guide/')[1]
        if (!sectionId) return
        event.preventDefault()
        const id = link.hash.slice(1)
        const target = document.getElementById(id)
        if (!link.hasAttribute('data-chart') && sectionId === chapter.sectionId && target && event.currentTarget.contains(target)) {
          target.scrollIntoView({ block: 'start' })
          target.focus({ preventScroll: true })
        } else onJump(sectionId, id)
      }}
    >
      <summary title={m.ui_chapter_reading({}, { locale: lang })}
        className={buttonVariants({ variant: 'mast', size: 'sm', className: 'list-none align-middle' })}>
        <BookText size={16} aria-hidden="true" />
        <span className="reading-label">{m.ui_chapter_reading({}, { locale: lang })}</span>
      </summary>
      <section aria-label={title} className="absolute inset-x-0 top-full z-[5] overflow-auto select-text bg-card px-5 pb-4 whitespace-pre-line leading-relaxed text-[var(--ink-secondary)] [overflow-wrap:anywhere]">
        <header className="sticky top-0 flex items-center justify-between gap-2 border-b border-[var(--border-soft)] bg-card py-2">
          <strong className="truncate">{route === title ? title : route + ' · ' + title}</strong>
          <Button size="icon" className="shrink-0" aria-label={m.ui_close({}, { locale: lang })}
            onClick={() => {
              const panel = details.current!
              panel.open = false
              panel.querySelector('summary')?.focus()
            }}>
            <X size={18} />
          </Button>
        </header>
        <p className="mt-3 text-sm">
          <a href={markdown} className="underline">
            {m.ui_chapter_markdown({}, { locale: lang })}
            {spoilerShield && <small className={badgeVariants({ variant: 'gold', className: 'ml-1 whitespace-normal' })}> {m.ui_markdown_spoilers({}, { locale: lang })}</small>}
          </a>
        </p>
        <ol className="mt-4 list-none">
          {nodes.map(node => (
            <li key={node.id} id={node.id} tabIndex={-1} className="scroll-mt-14 pb-3">
              <Separator className="mb-3" />
              <p className="mb-1"><Badge variant="sky">{node.kind}</Badge></p>
              <h2 className="inline font-semibold text-[var(--accent-sky-deep)]">
                {maskTitle(node.id, node.title)}
              </h2>{' '}
              <a data-chart href={'#' + node.id} className="text-xs font-normal underline">{m.ui_view_card({}, { locale: lang })}</a>
              {node.notes.map((parts, index) => <p key={index} className="my-2">{parts.map(renderPart)}</p>)}
              {node.groups.map((group, index) => <Group key={index} group={group} renderPart={renderPart} />)}
            </li>
          ))}
        </ol>
      </section>
    </details>
  )
}
