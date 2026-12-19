import type { ActiveSavePoint } from './save-points'
import skipData from '../../data/skip-causes.json'
import { skipPaths, skipSource } from './skip-causes'
import type { SkipCauses } from './node-schema'
import { Alert } from '@/components/ui/alert'
import { Button } from '@/components/ui/button'
import { Card } from '@/components/ui/card'
import { Separator } from '@/components/ui/separator'
import type { ReactNode } from 'react'
import { classifyDetailNode, visualKind, type SemanticNodeKind } from './node-schema'
import { hasRemainingCommentBody, type OptionAttribution } from './option-events'
import { ArrowUpRight } from 'lucide-react'
import { Badge } from '@/components/ui/badge'
import { CardKindPill, EventBadge, RouteEffectBadge } from './flowchart-node-card'
import { ChoiceHint, CommentBody, ConditionRules, OptionEventSection } from './comment-body'
import { GameMenu, outcomeKind } from './game-menu'
import { deduplicateVisibleMenus } from './localize-guide'
import { endingNote, getEndingMeta, maskedBadgeLabel, maskNodeTitle } from './ending-meta'
import { m, type Lang } from './i18n'
import { jumpTargetTitle } from './manifest'
import { showAdditionalSkipBadge, type GraphNode, type Section } from './types'
import { Skeleton } from '@/components/ui/skeleton'
import type { SteamMenus } from './data'
import type { NodeRef } from './choice-ref'

type Props = {
  attribution: OptionAttribution
  data: Section
  savePoint?: ActiveSavePoint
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

const card = 'grid gap-3 p-3 text-sm leading-relaxed text-[var(--ink-secondary)] [&>*]:my-0'

function NodeDetailHeader({ data, attribution, chapterHeading, node: n, lang, spoilerShield, kind }: Props & { kind: SemanticNodeKind }) {
  const locale = { locale: lang }
  const title = maskNodeTitle(n.id, n.text, lang, spoilerShield)
  const ending = getEndingMeta(n.id, lang)
  const events = attribution.pathGroupsByParent.has(n.id) ? [] : attribution.eventMarksByNode.get(n.id) ?? []
  return (
    <header>
      <div className="flex flex-wrap items-center gap-2">
        <CardKindPill semanticKind={kind} kind={visualKind({ semanticKind: kind }, n)} lang={lang} title={title} />
        <small className="drawer-eyebrow text-xs font-medium text-[var(--ink-muted)]">
          {chapterHeading}
        </small>
      </div>
      <h2 className="drawer-title mt-1 text-xl leading-snug font-semibold text-[var(--ink-primary)]">
        {title}
      </h2>
      {(showAdditionalSkipBadge(n) || n.routeBadges.length > 0 || events.length > 0 || ending?.safeTag) && (
        <div className="mt-2 flex flex-wrap gap-1.5">
          {showAdditionalSkipBadge(n) && <RouteEffectBadge lang={lang} effect="skipped" />}
          {n.routeBadges.map((badge, index) => (
            <RouteEffectBadge key={index} lang={lang} effect={badge.effect}
              label={maskedBadgeLabel(badge.key, spoilerShield, m.ui_spoiler_hidden_character({}, locale), data.sectionId) ?? badge.label} />
          ))}
          {events.map(mark => <EventBadge full key={mark} lang={lang} mark={mark} />)}
          {ending?.safeTag && <Badge variant="gold" className="whitespace-normal">{ending.safeTag}</Badge>}
        </div>
      )}
    </header>
  )
}

function NodeDetailShell({ kind, children, ...props }: Props & { kind: SemanticNodeKind; children: ReactNode }) {
  const { node: n, lang, data, steamMenus, steamMenusFailed, steamMenusLoading, planFromHere,
    jumpToNode, navigateNode, spoilerShield } = props
  const locale = { locale: lang }
  const { sectionId } = data
  function findRetry() {
    for (const menu of steamMenus?.menus ?? []) {
      const choice = menu.choices.find(item => item.nodeId === n.id)
      if (!choice) continue
      const kind = outcomeKind(choice)
      if (kind === 'retry' || kind === 'conditional-retry') return { menu, kind, trigger: choice.outcome?.text }
    }
  }
  const parentRetry = findRetry()
  const returnLabels = steamMenus?.nodes[n.id]?.returnLabels
  const waitingReturnLabels = Boolean(steamMenusLoading && n.jumps.some(j => j.kind === 'menuReturn'))
  const visibleJumps = n.jumps.filter(j => j.target.nodeId !== parentRetry?.menu.parentId
    && !(waitingReturnLabels && j.kind === 'menuReturn'))

  return (
    <section className="grid min-w-0 gap-3 [overflow-wrap:anywhere]">
      <NodeDetailHeader {...props} kind={kind} />
      {n.asideNotes?.map(note => (
        <p key={note} className="detail-aside rounded-lg bg-[var(--accent-sky-soft)] px-3 py-2 text-sm leading-relaxed whitespace-pre-line text-[var(--accent-sky-deep)]">
          {note}
        </p>
      ))}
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
      {children}
      {(visibleJumps.length > 0 || parentRetry || planFromHere) && (
        <div className="grid gap-2">
          <Separator className="mb-1" />
          {visibleJumps.map(({ kind, target }) => {
            const section = jumpTargetTitle(target.sectionId, lang)
            const text = maskNodeTitle(target.nodeId, lookup(props, target.nodeId)?.text || '', lang, spoilerShield)
            const label = kind === 'retry' && text && text !== section ? text + ' · ' + section : text || section
            return (
              <Button key={kind + target.nodeId}
                className={(kind === 'menuReturn' ? 'replay ' : 'jump ') + action}
                onClick={() => jumpToNode(target.sectionId, target.nodeId)}>
                {returnLabels ? returnLabels[0] : kind === 'transition' ? m.ui_continue_to({}, locale) : m.ui_replay_from({}, locale)} · {label}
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
          {!waitingReturnLabels && n.jumps.some(jump => jump.kind !== 'transition') &&
            data.edges.filter(edge => edge.from === n.id && edge.source !== 'retry').map(({ to }) => (
              <Button key={to} className={'continue ' + action} onClick={() => navigateNode(to)}>
                {returnLabels && returnLabels[1] + ' · '}{destination(props, to, true)}
              </Button>
            ))}
          {planFromHere && (
            <Button data-start-plan className={action} onClick={planFromHere}>
              {m.ui_plan_start_here({}, locale)}
            </Button>
          )}
        </div>
      )}
    </section>
  )
}

function lookup({ nodeIndex, data }: Props, id: string) {
  const { sectionId } = data
  const indexed = nodeIndex?.get(id)
  if (indexed) return indexed
  const local = data.nodes.find(node => node.id === id)
  return local ? { sectionId, text: local.text } : data.externalLabels?.[id]
}

function destination(props: Props, id: string, exit: boolean) {
  const { lang, spoilerShield, data: { sectionId } } = props
  const locale = { locale: lang }
  const dest = lookup(props, id)
  if (!dest) return m.ui_choice_target({}, locale)
  const title = maskNodeTitle(id, dest.text, lang, spoilerShield)
  if (exit) return m.ui_continue_to({}, locale) + ' · ' + title
  return dest.sectionId === sectionId ? m.ui_choice_target({}, locale)
    : m.ui_go_to({ target: jumpTargetTitle(dest.sectionId, lang) + ' · ' + title }, locale)
}

function sourceLink(props: Props, label: string, ref: NodeRef, condition?: GraphNode) {
  const text = lookup(props, ref.nodeId)?.text || ref.nodeId
  const { lang, spoilerShield, jumpToNode } = props
  return (
    <Button variant="outline" onClick={() => jumpToNode(ref.sectionId, ref.nodeId)}
      className="h-auto w-full justify-between bg-[var(--bg-sidebar)] px-3 py-2 text-left whitespace-normal">
      <span className="min-w-0">
        <span className="block text-xs text-[var(--ink-secondary)]">
          {label} · {jumpTargetTitle(ref.sectionId, lang)}
        </span>
        <span className="block text-sm font-medium">
          {condition && maskNodeTitle(condition.id, condition.text, lang, spoilerShield) + ' → '}
          {maskNodeTitle(ref.nodeId, text, lang, spoilerShield)}
        </span>
      </span>
      <ArrowUpRight size={15} className="shrink-0 text-[var(--accent-sky-deep)]" aria-hidden />
    </Button>
  )
}

function conditionSource(props: Props, owner: GraphNode, ref: NodeRef) {
  const label = getEndingMeta(ref.nodeId, props.lang) ? m.ui_source_ending
    : owner.conditionSourceIsChoice ? m.ui_condition_source : m.ui_source_event
  return sourceLink(props, label({}, { locale: props.lang }), ref)
}

function NoteSection({ node, lang, spoilerShield, paths, parent = false }: Pick<Props, 'node' | 'lang' | 'spoilerShield'> & {
  paths: NonNullable<GraphNode['comment']>['optionGroups']
  parent?: boolean
}) {
  const comment = node.comment
  if (!comment || !hasRemainingCommentBody(node, paths, parent)) return null
  return (
    <Card data-detail-card data-note className={card}>
      <h3 className="font-semibold text-[var(--accent-sky-deep)]">
        {m.ui_note_label({}, { locale: lang })}
        {comment.title && comment.title !== node.text && ' · ' + comment.title}
      </h3>
      <CommentBody headerEvents={!parent} spoilerShield={spoilerShield} comment={comment} lang={lang} optionGroups={paths} />
    </Card>
  )
}

function Notes(props: Props) {
  const { node, lang, attribution, steamMenus, spoilerShield } = props
  const groups = (attribution.attributedGroupsByNode.get(node.id) ?? []).filter(group => group.eventNote)
  const paths = [...(attribution.pathGroupsByParent.get(node.id) ?? [])]
  if (paths.length > 1 && paths.every(group => group.choices.length === 1)) {
    const order = steamMenus?.menus.filter(menu => menu.parentId === node.id)
      .flatMap(menu => menu.choices.map(choice => choice.nodeId)) ?? []
    paths.sort((a, b) => order.indexOf(a.choices[0].ref?.nodeId) - order.indexOf(b.choices[0].ref?.nodeId))
  }
  const script = steamMenus?.nodes[node.id]?.scriptNote
  return (
    <>
      <NoteSection {...props} paths={paths} />
      {groups.length > 0 && (
        <Card data-detail-card className={card}>
          <OptionEventSection spoilerShield={spoilerShield} groups={groups} lang={lang} />
        </Card>
      )}
      {script && <p className="script-note text-sm leading-relaxed whitespace-pre-line text-muted-foreground">{script}</p>}
    </>
  )
}

function MenuList({ referenced, ...props }: Props & { referenced?: boolean }) {
  const { node, steamMenus, lang, navigateNode, data } = props
  const refs = steamMenus?.nodes[node.id]?.menuRefs
  const menus = steamMenus?.menus.filter(menu => referenced
    ? menu.role === 'live-choice' && refs?.includes(menu.scriptMenuId)
    : menu.parentId === node.id) ?? []
  if (!menus.length) {
    return referenced && refs?.length ? (
      <Alert variant="warm" className="referenced-missing">
        {m.ui_referenced_menu_missing({}, { locale: lang })} <code>{refs.join(', ')}</code>
      </Alert>
    ) : null
  }
  return <GameMenu menus={menus} lang={lang} mode={referenced ? 'referenced' : 'current'}
    sectionId={data.sectionId} targetSection={id => lookup(props, id)?.sectionId}
    onNavigate={navigateNode} destination={(id, exit) => destination(props, id, exit)} />
}

function SavePrior({ lang, earlier, outcome }: { lang: Lang; earlier: string[]; outcome: string[] }) {
  const locale = { locale: lang }
  const chip = (item: string) => <span key={item} className="rounded bg-amber-100 px-1.5">{item}</span>
  return (
    <>
      {earlier.length > 0 && (
        <div data-save-prior className="flex flex-wrap items-center gap-1 text-amber-900">
          {m.ui_save_prior({}, locale)}
          {earlier.slice(0, 3).map(chip)}
          {earlier.length > 3 && (
            <details>
              <summary className="cursor-pointer font-semibold underline underline-offset-2">
                +{earlier.length - 3} <span className="sr-only">{m.ui_save_more({}, locale)}</span>
              </summary>
              <div className="mt-1 flex flex-wrap gap-1">{earlier.slice(3).map(chip)}</div>
            </details>
          )}
        </div>
      )}
      {outcome.length > 0 && (
        <div data-save-outcome className="mt-1 flex flex-wrap items-center gap-1 text-amber-900">
          {m.ui_save_outcome({}, locale)}
          {outcome.map(chip)}
        </div>
      )}
    </>
  )
}

function ChoiceMenuDetail(props: Props) {
  const { savePoint, lang, jumpToNode } = props
  const locale = { locale: lang }
  return (
    <>
      <MenuList {...props} />
      {savePoint && (
        <Card data-detail-card data-save-point={savePoint.scope} variant="warm" className="grid gap-2 p-3 text-sm">
          <h3 className="font-semibold text-amber-900">{m.ui_save_heading({}, locale)}</h3>
          <p className="text-xs leading-relaxed text-[var(--ink-secondary)]">
            {(savePoint.replay ? m.ui_save_replay : savePoint.scope === 'cross-route' ? m.ui_save_cross : m.ui_save_inside)({}, locale)}
          </p>
          {savePoint.missing.length > 0 && (
            <p data-save-requires className="text-xs leading-relaxed text-amber-900">
              <strong>{m.ui_require({}, locale)}</strong> · {savePoint.missing.join(' · ')}
            </p>
          )}
          {savePoint.arms.map(arm => (
            <div key={arm.choice} className="text-xs leading-relaxed">
              <strong>{arm.label}</strong>
              {arm.destinations.map(({ id, section, label, missing, prior, outcome }) => (
                <div key={id} className="mt-1 pl-2">
                  →{' '}
                  <button className="cursor-pointer text-left text-[var(--accent-sky-deep)] underline underline-offset-2"
                    onClick={() => jumpToNode(section, id)}>{label}</button>
                  {missing.length > 0 && (
                    <span data-save-requires className="ml-1 text-amber-900">({missing.join(' · ')})</span>
                  )}
                  <SavePrior lang={lang} earlier={prior.filter(item => !outcome.includes(item))} outcome={outcome} />
                </div>
              ))}
            </div>
          ))}
          {savePoint.arms.some(arm => arm.destinations.some(d => d.followUp)) && (
            <p data-save-follow-up className="text-xs text-amber-900">{m.ui_save_follow_up({}, locale)}</p>
          )}
        </Card>
      )}
      <Notes {...props} />
    </>
  )
}

function ChoiceOptionDetail({ parent: selection, ...props }: Props & { parent: GraphNode }) {
  const { node: n, data: { sectionId }, lang, steamMenus, attribution, spoilerShield } = props
  const locale = { locale: lang }
  const paths = attribution.pathGroupsByParent.get(selection.id) ?? []
  return (
    <>
      <Card data-detail-card className={card}>
        {sourceLink(props, m.ui_detail_menu({}, locale), { sectionId, nodeId: selection.id })}
        {deduplicateVisibleMenus(
          (steamMenus?.menus ?? [])
            .filter(menu => menu.role === 'live-choice' && menu.parentId === selection.id &&
              menu.choices.some(choice => choice.nodeId === n.id))
            .map(({ scriptMenuId, parentId, role, choices }) => ({
              scriptMenuId, parentId, role,
              choices: choices.map(({ index, text, nodeId }) => ({ index, text, nodeId })),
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
      </Card>
      <NoteSection node={selection} paths={paths} parent lang={lang} spoilerShield={spoilerShield} />
      <MenuList {...props} referenced />
      <Notes {...props} />
    </>
  )
}

function ConditionDetail(props: Props) {
  const { node, lang, spoilerShield } = props
  const locale = { locale: lang }
  const req = node.progressRequirement
  const basis = { counter: m.ui_detail_counter, routeState: m.ui_detail_route,
    aggregate: m.ui_detail_aggregate, sourceGuard: m.ui_detail_guard, retired: undefined }
  const category = node.conditionBasis && basis[node.conditionBasis]
  const rules = node.formulaRules ?? node.comment?.rules
  const hint = node.comment?.selectSegments
  const supplement = node.comment && { ...node.comment, rules: undefined, selectSegments: [] }
  return (
    <>
      <Card data-detail-card className={card} data-condition-basis>
        <h3 className="font-semibold text-[var(--accent-sky-deep)]">{m.ui_detail_basis({}, locale)}</h3>
        {node.conditionRef && conditionSource(props, node, node.conditionRef)}
        {req?.kind === 'orbs' && <p>{m.ui_light_orbs({}, locale)} {'minimum' in req ? '≥ ' + req.minimum
          : 'maximum' in req ? '≤ ' + req.maximum : '= ' + req.exact}</p>}
        {!rules && !hint?.length && !req && category && <p>{category({}, locale)}</p>}
        {rules && <ConditionRules rules={rules} lang={lang} spoilerShield={spoilerShield} />}
        {hint && <ChoiceHint segments={hint} lang={lang} spoilerShield={spoilerShield} />}
        <MenuList {...props} />
      </Card>
      <Notes {...props} node={{ ...node, comment: supplement }} />
    </>
  )
}

function ConditionBranchDetail({ parent, source, ...props }: Props & { parent: GraphNode; source?: NodeRef }) {
  const locale = { locale: props.lang }
  const causes = skipData as SkipCauses
  const id = skipSource(parent, props.node, causes)
  const index = props.nodeIndex
  const sectionId = id && index?.get(id)?.sectionId
  const origin = source ?? (id && sectionId && { sectionId, nodeId: id })
  const paths = id && skipPaths(id, causes)
  const lead = props.node.skippedOnly ? m.ui_skip_only : !source ? m.ui_skip_formula : m.ui_skip_also
  return (
    <>
      {sourceLink(props, m.ui_detail_parent({}, locale), { sectionId: props.data.sectionId, nodeId: parent.id })}
      {origin && (source && !props.node.choiceRef ? conditionSource(props, parent, origin)
        : sourceLink(props, m.ui_condition_source({}, locale), origin))}
      {paths && index && (
        <Card data-detail-card data-skip-cause className={card}>
          <h3 className="font-semibold text-[var(--accent-sky-deep)]">{m.ui_skip_heading({}, locale)}</h3>
          <p>{lead({}, locale)}</p>
          <p>{(!paths.excluded ? m.ui_skip_bypasses : paths.items.length === 1 ? m.ui_skip_path : m.ui_skip_paths)({}, locale)}</p>
          <ConditionRules lang={props.lang} spoilerShield={props.spoilerShield}
            rules={paths.items.map(({ parentId, nodeId, skipped }) => ({
              kind: paths.excluded ? 'exclude' : 'case',
              date: index.get(parentId)!.sectionId === sectionId ? undefined : jumpTargetTitle(index.get(parentId)!.sectionId, props.lang),
              segments: [
                { kind: 'ref', color: 'blue', text: index.get(parentId)?.text ?? parentId,
                  ref: { kind: 'node', sectionId: index.get(parentId)!.sectionId, nodeId: parentId } },
                { kind: 'text', text: ' → ' },
                { kind: 'ref', color: 'red', text: index.get(nodeId)!.text,
                  ref: { kind: 'node', sectionId: index.get(nodeId)!.sectionId, nodeId } },
                ...(skipped ? [{ kind: 'text' as const, text: ' (' + m.ui_includes_skipped({}, locale) + ')' }] : []),
              ],
            }))} />
        </Card>
      )}
      <Notes {...props} />
    </>
  )
}

function EndingDetail(props: Props) {
  const note = endingNote(getEndingMeta(props.node.id, props.lang), props.spoilerShield)
  return (
    <>
      {note && <Alert variant="info" className="ending-meta-box text-sm">{note}</Alert>}
      <Notes {...props} />
    </>
  )
}

function EventDetail({ context, ...props }: Props & { context?: GraphNode }) {
  const branch = context && classifyDetailNode(context, props.data, new Set(props.data.liveMenuIds))
  return (
    <>
      {context && sourceLink(props, m.ui_condition_branch_of({}, { locale: props.lang }),
        { sectionId: props.data.sectionId, nodeId: context.id }, branch?.semanticKind === 'condition-branch' ? branch.parent : undefined)}
      <Notes {...props} />
    </>
  )
}

export function NodeDetailPanel(props: Props) {
  const model = classifyDetailNode(props.node, props.data, new Set(props.data.liveMenuIds))
  function detail() {
    switch (model.semanticKind) {
      case 'choice-menu': return <ChoiceMenuDetail {...props} />
      case 'choice-option': return <ChoiceOptionDetail {...props} parent={model.parent} />
      case 'condition': return <ConditionDetail {...props} />
      case 'condition-branch': return <ConditionBranchDetail {...props} parent={model.parent} source={model.source} />
      case 'ending': return <EndingDetail {...props} />
      case 'event': return <EventDetail {...props} context={model.context} />
    }
  }
  return <NodeDetailShell {...props} kind={model.semanticKind}>{detail()}</NodeDetailShell>
}
