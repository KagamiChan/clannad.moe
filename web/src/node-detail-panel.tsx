import { Alert } from '@/components/ui/alert'
import { Button } from '@/components/ui/button'
import { Card } from '@/components/ui/card'
import { Separator } from '@/components/ui/separator'
import { useMemo } from 'react'
import { ArrowUpRight } from 'lucide-react'
import { Badge } from '@/components/ui/badge'
import { RouteEffectBadge } from './flowchart-node-card'
import { CommentBody, OptionEventSection } from './comment-body'
import { GameMenu, outcomeKind } from './game-menu'
import { deduplicateVisibleMenus } from './localize-guide'
import { getEndingMeta, isSpoilerMaskedBadge, maskNodeTitle } from './ending-meta'
import { m, type Lang } from './i18n'
import { jumpTargetTitle } from './manifest'
import type { OptionAttribution } from './option-events'
import { showAdditionalSkipBadge, type GraphNode, type Section } from './types'
import { Skeleton } from '@/components/ui/skeleton'
import type { SteamMenus } from './data'
import type { NodeRef } from './choice-ref'

type Props = {
  attribution: OptionAttribution
  data: Section
  steamMenusLoading?: boolean
  steamMenusFailed?: boolean
  chapterHeading: string
  node: GraphNode
  lang: Lang
  steamMenus?: SteamMenus | null
  nodeIndex?: ReadonlyMap<string, { sectionId: string; text: string }>
  spoilerShield: boolean
  jumpToNode: (section: string, id: string) => void
  navigateNode: (id: string) => void
  planFromHere?: () => void
}

const action = 'h-auto justify-start py-2 text-left whitespace-normal text-[var(--accent-sky-deep)]'

export function NodeDetailPanel({
  attribution, data, steamMenusLoading, steamMenusFailed, chapterHeading, node: n, lang, steamMenus, nodeIndex,
  spoilerShield, jumpToNode, navigateNode, planFromHere,
}: Props) {
  const locale = { locale: lang }
  const { sectionId } = data
  const title = maskNodeTitle(n.id, n.text, lang, spoilerShield)
  const ending = getEndingMeta(n.id, lang)
  const attributedOptionGroups = attribution.attributedGroupsByNode.get(n.id) ?? []
  const c = n.comment
  const parent = useMemo(() => {
    const parents = data.edges.filter((edge) => edge.to === n.id).map((edge) => edge.from)
    if (parents.length !== 1) return undefined
    return data.nodes.find((node) => node.id === parents[0])
  }, [n, data])
  const parentCondition = parent?.kind === 'condition' ? parent : undefined
  const selection = n.kind === 'option' && parent?.kind === 'selection' ? parent : undefined
  const choiceRef = n.choiceRef
  const activeConditionRef = n.conditionRef ?? parentCondition?.conditionRef
  const sourceOwner = n.conditionRef ? n : parentCondition
  const sourceLabel = activeConditionRef && getEndingMeta(activeConditionRef.nodeId, lang)
    ? m.ui_source_ending : sourceOwner?.conditionSourceIsChoice ? m.ui_condition_source : m.ui_source_event
  const selectedSteam = steamMenus?.nodes[n.id]
  const scriptNoteText = selectedSteam?.scriptNote || ''
  const referencedMenus = useMemo(() => {
    const refs = selectedSteam?.menuRefs
    if (!steamMenus || !refs?.length) return []
    const wanted = new Set(refs)
    return steamMenus.menus.filter(
      (menu) => menu.role === 'live-choice' && wanted.has(menu.scriptMenuId),
    )
  }, [steamMenus, selectedSteam])
  const selectedMenus = useMemo(
    () => (steamMenus?.menus ?? []).filter((menu) => menu.parentId === n.id),
    [n, steamMenus],
  )
  const order = selectedMenus.flatMap(menu => menu.choices.map(choice => choice.nodeId))
  const pathOptionGroups = [...(attribution.pathGroupsByParent.get(n.id) ?? [])]
  if (pathOptionGroups.every(group => group.choices.length === 1)) {
    pathOptionGroups.sort((a, b) => order.indexOf(a.choices[0].ref?.nodeId) - order.indexOf(b.choices[0].ref?.nodeId))
  }
  function lookup(id: string) {
    const indexed = nodeIndex?.get(id)
    if (indexed) return indexed
    const local = data.nodes.find(node => node.id === id)
    return local ? { sectionId, text: local.text } : data.externalLabels?.[id]
  }
  const destination = (id: string, exit: boolean) => {
    const dest = lookup(id)
    if (!dest) return m.ui_choice_target({}, locale)
    const title = maskNodeTitle(id, dest.text, lang, spoilerShield)
    if (exit) return m.ui_continue_to({}, locale) + ' · ' + title
    return dest.sectionId === sectionId ? m.ui_choice_target({}, locale)
      : m.ui_go_to({ target: jumpTargetTitle(dest.sectionId, lang) + ' · ' + title }, locale)
  }
  const parentRetry = useMemo(() => {
    for (const menu of steamMenus?.menus ?? []) {
      const choice = menu.choices.find(item => item.nodeId === n.id)
      if (!choice) continue
      const kind = outcomeKind(choice)
      if (kind === 'retry' || kind === 'conditional-retry') return { menu, kind, trigger: choice.outcome?.text }
    }
  }, [n.id, steamMenus])

  function sourceLink(label: string, ref: NodeRef, text = lookup(ref.nodeId)?.text || ref.nodeId) {
    return (
      <Button onClick={() => jumpToNode(ref.sectionId, ref.nodeId)}
        className="h-auto w-full justify-between bg-[var(--bg-sidebar)] px-3 py-2 text-left whitespace-normal">
        <span className="min-w-0">
          <span className="block text-xs text-[var(--ink-secondary)]">
            {label} · {jumpTargetTitle(ref.sectionId, lang)}
          </span>
          <span className="block text-sm font-medium">{maskNodeTitle(ref.nodeId, text, lang, spoilerShield)}</span>
        </span>
        <ArrowUpRight size={15} className="shrink-0 text-[var(--accent-sky-deep)]" aria-hidden />
      </Button>
    )
  }

  return (
    <section className="grid min-w-0 gap-3 [overflow-wrap:anywhere] [&>div:empty]:hidden">
      <header>
        <small className="drawer-eyebrow text-xs font-medium text-[var(--ink-muted)]">
          {chapterHeading}{c?.number && <> · {m.ui_note_label({ number: c.number }, locale)}</>}
        </small>
        <h2 className="drawer-title mt-1 text-xl leading-snug font-semibold text-[var(--ink-primary)]">
          {title}
        </h2>
        {c?.title && c.title !== n.text && c.title !== title && (
          <p className="mt-1 text-sm text-[var(--ink-secondary)]">{c.title}</p>
        )}
        <div className="mt-2 flex flex-wrap gap-1.5 empty:hidden">
          {showAdditionalSkipBadge(n) && <RouteEffectBadge lang={lang} effect="skipped" />}
          {n.routeBadges.map((badge, index) => (
            <RouteEffectBadge key={index} lang={lang} effect={badge.effect}
              label={isSpoilerMaskedBadge(badge.key, spoilerShield) ? m.ui_spoiler_hidden_character({}, locale) : badge.label} />
          ))}
          {ending?.safeTag && <Badge variant="gold" className="whitespace-normal">{ending.safeTag}</Badge>}
        </div>
      </header>

      <div className="grid gap-2 [&>*]:my-0">
        {steamMenusFailed ? (
          <div className="load-error" role="alert">
            {m.ui_load_failed({}, locale)}
            <button type="button" onClick={() => location.reload()}>{m.ui_reload_page({}, locale)}</button>
          </div>
        ) : steamMenusLoading && (
          <div className="grid gap-2 py-1" aria-busy="true" aria-label={m.ui_game_menu_title({}, locale)}>
            <Skeleton className="h-3 w-1/3" />
            <Skeleton className="h-8" />
          </div>
        )}
        {selection && (
          <Card className="grid gap-2 p-3 text-sm leading-relaxed text-[var(--ink-secondary)]">
            {sourceLink(m.ui_kinds_selection({}, locale), { sectionId, nodeId: selection.id }, selection.text)}
            {deduplicateVisibleMenus(
              (steamMenus?.menus ?? [])
                .filter(menu => menu.role === 'live-choice' && menu.parentId === selection.id &&
                  menu.choices.some(choice => choice.nodeId === n.id))
                .map(menu => ({
                  ...menu,
                  prompt: undefined,
                  note: undefined,
                  variantNote: undefined,
                  variants: undefined,
                  choices: menu.choices.map(({ index, text, nodeId }) => ({ index, text, nodeId })),
                })),
            ).map(menu => (
              <ol key={menu.scriptMenuId} className="grid gap-1">
                {menu.choices.map(choice => (
                  <li key={choice.index} aria-current={choice.nodeId === n.id || undefined}
                    className="rounded-md px-2 py-1 aria-current:bg-[var(--accent-sky-soft)] aria-current:font-semibold">
                    {choice.index + 1}. {choice.text}
                  </li>
                ))}
              </ol>
            ))}
            {selection.comment && (
              <>
                <strong>{m.ui_note_label({ number: selection.comment.number }, locale)}</strong>
                <CommentBody spoilerShield={spoilerShield} comment={selection.comment} lang={lang}
                  optionGroups={attribution.pathGroupsByParent.get(selection.id) ?? []} />
              </>
            )}
          </Card>
        )}
        {selectedMenus.length > 0 && (
          <GameMenu
            menus={selectedMenus}
            lang={lang}
            onNavigate={navigateNode}
            destination={destination}
          />
        )}
        {referencedMenus.length > 0 && (
          <GameMenu
            mode="referenced"
            menus={referencedMenus}
            lang={lang}
            onNavigate={navigateNode}
            destination={destination}
          />
        )}
        {!referencedMenus.length && !!selectedSteam?.menuRefs?.length && (
          <Alert variant="warm" className="referenced-missing">
            {m.ui_referenced_menu_missing({}, locale)}{' '}
            <code>{selectedSteam.menuRefs.join(', ')}</code>
          </Alert>
        )}
        {parentCondition && sourceLink(m.ui_condition_branch_of({}, locale),
          { sectionId, nodeId: parentCondition.id }, parentCondition.text)}
        {choiceRef && sourceLink(m.ui_condition_source({}, locale), choiceRef)}
        {activeConditionRef && activeConditionRef.nodeId !== choiceRef?.nodeId &&
          sourceLink(sourceLabel({}, locale), activeConditionRef)}
        {!spoilerShield && ending?.spoilerNote && (
          <Alert variant="info" className="ending-meta-box text-sm">
            {ending.spoilerNote}
          </Alert>
        )}
      </div>

      <Card className="grid gap-3 p-3 text-sm leading-relaxed text-[var(--ink-secondary)] [&>*]:my-0">
        {c?.number && <CommentBody spoilerShield={spoilerShield} comment={c} lang={lang} optionGroups={pathOptionGroups} />}
        {attributedOptionGroups.length > 0 && <OptionEventSection spoilerShield={spoilerShield} groups={attributedOptionGroups} lang={lang} />}
        {scriptNoteText && <p className="script-note whitespace-pre-line">{scriptNoteText}</p>}
        {n.asideNotes?.map(note => <p key={note} className="whitespace-pre-line">{note}</p>)}
      </Card>

      <div className="grid gap-2">
        <Separator className="mb-1 only:hidden" />
        {n.jumps.filter(j => j.target.nodeId !== parentRetry?.menu.parentId).map(({ kind, target }) => {
          const section = jumpTargetTitle(target.sectionId, lang)
          const text = maskNodeTitle(target.nodeId, lookup(target.nodeId)?.text || '', lang, spoilerShield)
          const label = kind === 'menuReturn' ? text || section : text && text !== section ? text + ' · ' + section : section
          return (
            <Button key={kind + target.nodeId}
              className={(kind === 'menuReturn' ? 'replay ' : 'jump ') + action}
              onClick={() => jumpToNode(target.sectionId, target.nodeId)}>
              {kind === 'transition' ? m.ui_continue_to({}, locale) : m.ui_replay_from({}, locale)} · {label}
            </Button>
          )
        })}
        {parentRetry && (
          <Button className={'retry-parent ' + action}
            onClick={() => jumpToNode(sectionId, parentRetry.menu.parentId)}>
            {parentRetry.kind === 'conditional-retry'
              ? m.ui_conditional_retry({}, locale)
              : m.ui_retry_menu({}, locale)} · {parentRetry.trigger}
          </Button>
        )}
        {n.jumps.some(jump => jump.kind !== 'transition') &&
          data.edges.filter(edge => edge.from === n.id && edge.source !== 'retry').map(({ to }) => (
            <Button key={to} className={'continue ' + action} onClick={() => navigateNode(to)}>
              {destination(to, true)}
            </Button>
          ))}
        {planFromHere && (
          <Button data-start-plan className={action} onClick={planFromHere}>
            {m.ui_plan_start_here({}, locale)}
          </Button>
        )}
      </div>
    </section>
  )
}
