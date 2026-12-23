import { useHydrated } from '@tanstack/react-router'
import { Skeleton } from '@/components/ui/skeleton'
import { Alert } from '@/components/ui/alert'
import { badgeVariants } from '@/components/ui/badge'
import { Button } from '@/components/ui/button'
import { Input } from '@/components/ui/input'
import { Kbd } from '@/components/ui/kbd'
import { ToggleGroup, ToggleGroupItem } from '@/components/ui/toggle-group'
import { Toggle } from '@/components/ui/toggle'
import { NativeSelect } from '@/components/ui/native-select'
import { memo, useDeferredValue, useEffect, useId, useMemo, useRef, useState, type KeyboardEvent } from 'react'
import { Layers, Search } from 'lucide-react'
import { Dialog, DialogContent, DialogTitle, DialogTrigger } from '@/components/ui/dialog'
import { useAnnounce } from '@/components/ui/live-announcer'
import { isImeKey } from '@/lib/utils'
import { CardKindPill } from './flowchart-node-card'
import { EventIcon, RouteIcon } from './icons'
import { coreValue, kindLabel, localeSeparator, m, type Lang } from './i18n'
import { useAsyncResource } from './use-async-resource'
import { resultContext } from './search-match'
import { loadSearch, visibleResults, type SearchMatchMode, type SearchResult } from './search'

function compileHighlightPattern(query: string, lang: Lang): RegExp | null {
  const trimmed = query.trim()
  if (!trimmed) return null
  const phrases = new Set(trimmed.split(/\s+/))
  const segmenter = new Intl.Segmenter(lang, { granularity: 'word' })
  for (const { segment, isWordLike } of segmenter.segment(trimmed)) {
    if (isWordLike) phrases.add(segment)
  }
  const terms = [...phrases].map((term) => term.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'))
  return new RegExp('(' + terms.join('|') + ')', 'gi')
}

function highlight(text: string, pattern: RegExp | null) {
  if (!pattern) return text
  return text.split(pattern).map((part, i) =>
    i % 2 ? (
      <mark
        className="rounded-[2px] bg-[var(--accent-gold-soft)] px-0.5 font-semibold text-[var(--ink-primary)]"
        key={i}
      >
        {part}
      </mark>
    ) : (
      part
    ),
  )
}

type Props = {
  lang: Lang
  open: boolean
  onOpenChange: (open: boolean) => void
  onProgress: () => void
  onJump: (section: string, node: string) => void
}

export function SearchSpotlight({ open, onOpenChange, ...props }: Props) {
  const hydrated = useHydrated()
  const locale = { locale: props.lang }
  return (
    <Dialog open={open} onOpenChange={onOpenChange}>
      <DialogTrigger
        disabled={!hydrated}
        className="search mr-auto flex h-8 min-w-0 max-w-[440px] flex-1 items-center gap-2 rounded-lg border border-[var(--border-soft)] bg-card px-2.5 text-[0.83rem] text-muted-foreground shadow-xs transition-colors hover:border-[var(--accent-sky-border)] hover:bg-[var(--accent-sky-soft)]"
        aria-keyshortcuts="/ Control+K Meta+K"
      >
        <Search size={15} className="shrink-0" aria-hidden />
        <span className="truncate">{m.ui_search_placeholder({}, locale)}</span>
        <Kbd decorative className="ml-auto max-sm:hidden">
          /
        </Kbd>
      </DialogTrigger>
      {open && <SearchPanel {...props} onOpenChange={onOpenChange} />}
    </Dialog>
  )
}

function SearchPanel({ lang, onJump, onProgress, onOpenChange }: Omit<Props, 'open'>) {
  const locale = { locale: lang }
  const label = m.ui_search_label({}, locale)
  const input = useRef<HTMLInputElement>(null)
  const resultsRef = useRef<HTMLDivElement>(null)
  const list = useId()
  const [query, setQuery] = useState('')
  const deferredQuery = useDeferredValue(query)
  const [mode, setMode] = useState<SearchMatchMode>('or')
  const [kind, setKind] = useState('')
  const [story, setStory] = useState(false)
  const [grouped, setGrouped] = useState(false)
  const [active, setActive] = useState(-1)
  const items = useRef(new Map<number, HTMLButtonElement>())
  const { value: searcher, failed } = useAsyncResource(loadSearch, lang)
  const announce = useAnnounce()

  const matches = useMemo(() => searcher?.(deferredQuery, mode) ?? [], [searcher, deferredQuery, mode])
  const { hits, total } = useMemo(() => visibleResults(matches, kind, story, grouped), [matches, kind, story, grouped])
  const highlightPattern = useMemo(() => compileHighlightPattern(deferredQuery, lang), [deferredQuery, lang])
  const segments = useMemo(() => {
    type Segment =
      | { type: 'option'; hit: SearchResult; index: number }
      | { type: 'group'; routeId: string; routeLabel: string; items: { hit: SearchResult; index: number }[] }
    const result: Segment[] = []
    for (const [index, hit] of hits.entries()) {
      if (!grouped || hit.kind === 'achievement' || hit.kind === 'route') {
        result.push({ type: 'option', hit, index })
        continue
      }
      const last = result.at(-1)
      if (last?.type === 'group' && last.routeId === hit.routeId) {
        last.items.push({ hit, index })
      } else {
        result.push({ type: 'group', routeId: hit.routeId, routeLabel: hit.routeLabel, items: [{ hit, index }] })
      }
    }
    return result
  }, [hits, grouped])
  const hasQuery = !!deferredQuery.trim()

  useEffect(() => {
    if (resultsRef.current) resultsRef.current.scrollTop = 0
  }, [deferredQuery, mode, kind, story, grouped])

  useEffect(() => {
    if (failed) {
      announce(m.ui_search_index_error({}, { locale: lang }), { politeness: 'assertive' })
    } else if (!searcher) {
      announce(m.ui_search_index_loading({}, { locale: lang }))
    }
  }, [announce, failed, lang, searcher])

  useEffect(() => {
    if (!searcher || failed) return
    if (!hasQuery) return
    const loc = { locale: lang }
    const message = total
      ? m.ui_results_count({ count: total }, loc) +
        (total > hits.length ? m.ui_results_cap({ count: hits.length }, loc) : '')
      : m.ui_no_results({}, loc)
    return announce(message, { politeness: 'polite', debounceMs: 300 })
  }, [announce, deferredQuery, mode, failed, grouped, hasQuery, hits.length, kind, lang, searcher, story, total])
  const resetSelection = () => {
    setActive(-1)
    input.current?.focus()
  }
  function clear() {
    setQuery('')
    resetSelection()
  }
  function openResult(hit: SearchResult) {
    if (hit.kind === 'achievement') onProgress()
    else onJump(hit.sectionId, hit.nodeId)
  }
  function navigate(event: KeyboardEvent<HTMLInputElement>) {
    if (isImeKey(event.nativeEvent) || !hits.length) return
    if (event.key === 'Enter') {
      const result = hits[active] ?? hits[0]
      openResult(result)
      return
    }
    if (event.key !== 'ArrowDown' && event.key !== 'ArrowUp') return
    event.preventDefault()
    const next = event.key === 'ArrowDown' ? (active + 1) % hits.length : active <= 0 ? hits.length - 1 : active - 1
    setActive(next)
    items.current.get(next)?.scrollIntoView({ block: 'nearest' })
  }

  return (
    <DialogContent
      className="w-[min(680px,calc(100vw-1rem))] max-h-[min(76dvh,680px)] text-[var(--ink-primary)]"
      closeLabel={m.ui_search_close({}, locale)}
      aria-describedby={undefined}
      onOpenAutoFocus={(event) => {
        event.preventDefault()
        input.current?.focus()
      }}
      aria-modal="true"
      // Handle Escape locally from first focus, even before Radix registers this layer.
      onEscapeKeyDown={(event) => event.preventDefault()}
      onKeyDown={(event) => {
        if (event.key !== 'Escape' || isImeKey(event.nativeEvent)) return
        event.preventDefault()
        if (query) clear()
        else onOpenChange(false)
      }}
    >
      <DialogTitle className="sr-only">{label}</DialogTitle>
      <div className="flex h-13 shrink-0 items-center gap-3 px-4 pr-13">
        <Search size={19} className="shrink-0 text-muted-foreground" aria-hidden />
        <div className="relative min-w-0 flex-1">
          <Input
            ref={input}
            role="combobox"
            aria-label={label}
            aria-autocomplete="list"
            autoComplete="off"
            aria-expanded={hasQuery}
            aria-controls={hasQuery ? list : undefined}
            aria-activedescendant={hits[active] ? list + '-' + active : undefined}
            className={query ? 'pr-16 sm:text-base' : 'sm:text-base'}
            placeholder={m.ui_search_placeholder({}, locale)}
            value={query}
            onChange={(event) => {
              setQuery(event.target.value)
              setActive(-1)
            }}
            onKeyDown={navigate}
          />
          {query && (
            <Button
              size="xs"
              variant="ghost"
              aria-label={m.ui_clear_search({}, locale)}
              onClick={clear}
              className="absolute top-1 right-1 w-14 bg-muted text-muted-foreground hover:text-foreground"
            >
              {m.ui_clear({}, locale)}
            </Button>
          )}
        </div>
      </div>
      <div className="flex shrink-0 flex-wrap items-center gap-2 border-y border-[var(--border-soft)] bg-[var(--bg-sidebar)] px-3 py-2 text-xs">
        <ToggleGroup
          type="single"
          value={mode}
          aria-label={m.ui_search_mode({}, locale)}
          onValueChange={(value) => {
            if (value === 'or' || value === 'and') {
              setMode(value)
              resetSelection()
            }
          }}
        >
          <ToggleGroupItem value="or">{m.ui_search_mode_or({}, locale)}</ToggleGroupItem>
          <ToggleGroupItem value="and">{m.ui_search_mode_and({}, locale)}</ToggleGroupItem>
        </ToggleGroup>
        <NativeSelect
          wrapperClassName="min-w-0"
          className="min-w-0"
          aria-label={m.ui_search_sort({}, locale)}
          value={story ? 'story' : 'relevance'}
          onChange={(e) => {
            setStory(e.target.value === 'story')
            resetSelection()
          }}
        >
          <option value="relevance">{m.ui_search_relevance({}, locale)}</option>
          <option value="story">{m.ui_search_story({}, locale)}</option>
        </NativeSelect>
        <NativeSelect
          wrapperClassName="min-w-0"
          className="min-w-0"
          aria-label={m.ui_search_kind({}, locale)}
          value={kind}
          onChange={(e) => {
            setKind(e.target.value)
            resetSelection()
          }}
        >
          <option value="">{m.ui_search_all({}, locale)}</option>
          {['selection', 'option', 'condition', 'condition_branch', 'event', 'orb', 'quit', 'date'].map((value) => (
            <option key={value} value={value}>
              {kindLabel(lang, value)}
            </option>
          ))}
        </NativeSelect>
        <Toggle
          variant="chip"
          pressed={grouped}
          aria-label={m.ui_search_group({}, locale)}
          className="ml-auto px-2.5"
          onPressedChange={(next) => {
            setGrouped(next)
            resetSelection()
          }}
        >
          <Layers size={14} aria-hidden />
          <span className="max-sm:hidden">{m.ui_search_group({}, locale)}</span>
        </Toggle>
      </div>
      {!hasQuery && searcher ? (
        <div className="min-h-0 overflow-y-auto p-4 text-muted-foreground">
          <p className="mb-3 text-center text-sm">{m.ui_search_prompt({}, locale)}</p>
          <div className="mx-auto max-w-lg space-y-2 rounded-lg bg-[var(--bg-sidebar)] p-3 text-xs leading-relaxed">
            <p>{m.ui_search_mode_hint({}, locale)}</p>
            <p>{m.ui_search_external_hint({}, locale)}</p>
          </div>
        </div>
      ) : (
        <div
          ref={resultsRef}
          tabIndex={0}
          role="region"
          aria-label={m.ui_search_results({}, locale)}
          className="results min-h-0 overflow-y-auto overscroll-contain p-2"
        >
          {failed ? (
            <Alert variant="destructive">{m.ui_search_index_error({}, locale)}</Alert>
          ) : !searcher ? (
            <div className="grid gap-3 p-2">
              <span className="sr-only">{m.ui_search_index_loading({}, locale)}</span>
              <Skeleton className="h-8 w-11/12" />
              <Skeleton className="h-8 w-3/4" />
              <Skeleton className="h-8 w-5/6" />
            </div>
          ) : (
            <small className={badgeVariants({ variant: 'sky', className: 'mx-2 my-1' })}>
              {m.ui_results_count({ count: total }, locale)}
              {total > hits.length && m.ui_results_cap({ count: hits.length }, locale)}
            </small>
          )}
          {searcher && !total && (
            <div className="text-center">
              <p className="empty p-8 text-center text-sm text-muted-foreground">{m.ui_no_results({}, locale)}</p>
              {mode === 'and' && (
                <Button
                  variant="outline"
                  size="sm"
                  onClick={() => {
                    setMode('or')
                    resetSelection()
                  }}
                >
                  {m.ui_search_try_or({}, locale)}
                </Button>
              )}
              <p className="mx-auto max-w-lg p-3 text-xs leading-relaxed text-muted-foreground">
                {m.ui_search_external_hint({}, locale)}
              </p>
            </div>
          )}
          <div id={list} role="listbox" aria-label={label}>
            {segments.map((segment, segmentIndex) => {
              const renderOption = (hit: SearchResult, index: number) => (
                <button
                  key={hit.achievementId || hit.nodeId || hit.routeId}
                  type="button"
                  role="option"
                  tabIndex={-1}
                  aria-selected={active === index}
                  ref={(item) => {
                    if (item) items.current.set(index, item)
                    else items.current.delete(index)
                  }}
                  id={list + '-' + index}
                  onClick={() => openResult(hit)}
                  className="block w-full rounded-lg border border-transparent p-2.5 text-left wrap-break-word hover:border-[var(--border-soft)] hover:bg-[var(--bg-sidebar)] aria-selected:border-[var(--accent-sky-border)] aria-selected:bg-[var(--accent-sky-soft)]"
                >
                  <ResultContent hit={hit} lang={lang} highlightPattern={highlightPattern} />
                </button>
              )
              if (segment.type === 'option') return renderOption(segment.hit, segment.index)
              const groupId = list + '-group-' + segmentIndex
              return (
                <div key={groupId} role="group" aria-labelledby={groupId}>
                  <div
                    id={groupId}
                    role="presentation"
                    className="result-group flex items-center gap-2 px-2 pt-3 pb-1 text-sm font-semibold text-[var(--accent-sky-deep)]"
                  >
                    <RouteIcon routeId={segment.routeId} size={17} />
                    {segment.routeLabel}
                  </div>
                  {segment.items.map(({ hit, index }) => renderOption(hit, index))}
                </div>
              )
            })}
          </div>
        </div>
      )}
      <div className="flex shrink-0 gap-4 border-t border-[var(--border-soft)] px-4 py-2 text-xs text-muted-foreground max-sm:hidden">
        <span>
          <Kbd>↑</Kbd> <Kbd>↓</Kbd> {m.ui_search_navigate({}, locale)}
        </span>
        <span>
          <Kbd>Enter</Kbd> {m.ui_search_open({}, locale)}
        </span>
        <span className="ml-auto">
          <Kbd>Esc</Kbd> {query ? m.ui_clear_search({}, locale) : m.ui_search_close({}, locale)}
        </span>
      </div>
    </DialogContent>
  )
}

const ResultContent = memo(function ResultContent({
  hit,
  lang,
  highlightPattern,
}: Pick<Props, 'lang'> & {
  hit: SearchResult
  highlightPattern: RegExp | null
}) {
  if (hit.kind === 'achievement')
    return (
      <>
        <span className="result-text text-sm font-semibold">{highlight(hit.text, highlightPattern)}</span>
        <span className="result-context block text-xs text-muted-foreground">
          {hit.routeLabel}
          {localeSeparator(lang)}
          {m.ui_companion_tab_progress({}, { locale: lang })}
        </span>
        {hit.snippet && <span className="block text-xs">{highlight(hit.snippet, highlightPattern)}</span>}
      </>
    )
  if (hit.kind === 'route')
    return (
      <span className="flex items-center gap-2 text-[var(--accent-sky-deep)]">
        <RouteIcon routeId={hit.routeId} size={22} />
        <span className="result-text text-sm font-semibold">{hit.routeLabel}</span>
        {hit.sectionTitle !== hit.routeLabel && (
          <span className="text-xs text-muted-foreground">{hit.sectionTitle}</span>
        )}
      </span>
    )
  const { snippet } = hit
  return (
    <>
      <span className="flex flex-wrap items-center gap-1.5">
        <CardKindPill
          positiveEnding={!!hit.endingKind && hit.endingKind !== 'bad'}
          lang={lang}
          kind={hit.kind}
          title={hit.text}
        />
        {hit.eventMarks?.map((mark) => (
          <span key={mark} role="img" aria-label={coreValue(lang, 'event.' + mark + '.label', mark)}>
            <EventIcon mark={mark} size={17} />
          </span>
        ))}
        <span className="result-text min-w-32 flex-1 text-sm font-semibold">
          {highlight(hit.text, highlightPattern)}
        </span>
      </span>
      <span className="result-context mt-1 flex items-center gap-1 text-xs text-muted-foreground">
        <RouteIcon routeId={hit.routeId} size={15} className="shrink-0" />
        {resultContext(hit, lang)}
      </span>
      {snippet && (
        <span className="result-snippet mt-1 line-clamp-2 text-xs text-[var(--ink-secondary)]">
          {highlight(snippet, highlightPattern)}
        </span>
      )}
    </>
  )
})
