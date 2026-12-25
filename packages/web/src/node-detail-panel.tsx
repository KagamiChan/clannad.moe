import type { NodeIndexEntry } from '@clannad/core/types'
import type { ActiveSavePoint, SaveReason } from './save-points'
import { skipExplanation } from './skip-explanation'
import { Alert } from '@/components/ui/alert'
import { Button } from '@/components/ui/button'
import { Card } from '@/components/ui/card'
import { DisclosureCard } from '@/components/ui/disclosure'
import { Separator } from '@/components/ui/separator'
import { Fragment, useMemo, type ReactNode } from 'react'
import type { SemanticNodeKind } from '@clannad/core/node-schema'
import type { ChoiceStep, Plan } from '@clannad/core/path-planner'
import type { plannerState } from './node-schema'
import type { OptionAttribution } from '@clannad/core/option-events'
import { ArrowUpRight } from 'lucide-react'
import { Badge, EndingSafeTagBadge } from '@/components/ui/badge'
import {
  CardKindPill,
  EventBadge,
  KeyChoiceBadge,
  PathBadge,
  ReturnToMenuBadge,
  RouteEffectBadge,
  SkipBadge,
  TrapBadge,
} from './flowchart-node-card'
import {
  ChoiceHint,
  CommentBody,
  CommentSegments,
  ConditionRules,
  OptionEventSection,
  OptionPathSection,
  ReferenceToken,
} from './comment-body'
import { qualifyCommentLinks } from './comment-template'
import { choiceHint, GameMenu, VariantNote } from './game-menu'
import {
  chapterTitles,
  distinctNoteTitle,
  nodeFacts,
  projectNodeSemantics,
  type NodeSemanticProjection,
} from './presentation'
import { localeSeparator, m, sectionTitle, type Lang } from './i18n'
import { jumpTargetTitle } from './manifest'
import type { GraphNode, Section } from '@clannad/core/types'
import { Skeleton } from '@/components/ui/skeleton'
import type { SteamMenus } from './data'
import type { NodeRef } from '@clannad/core/choice-ref'

type Props = PanelProps & {
  step?: ChoiceStep
  facts: ReturnType<typeof nodeFacts>
  projection: NodeSemanticProjection
  qualifiedTitle: string
}
type PanelProps = {
  attribution: OptionAttribution
  data: Section
  savePoint?: ActiveSavePoint
  steamMenusLoading?: boolean
  detailLoadFailed?: boolean
  chapterHeading: string
  node: GraphNode
  lang: Lang
  steamMenus?: SteamMenus | null
  nodeIndex?: ReadonlyMap<string, NodeIndexEntry>
  jumpToNode: (section: string, id: string) => void
  navigateNode: (id: string) => void
  planner?: ReturnType<typeof plannerState>
  plan?: Plan
}

const action = 'h-auto justify-start py-2 text-left whitespace-normal text-[var(--accent-sky-deep)]'

const card = 'grid gap-3 p-3 text-sm leading-relaxed text-[var(--ink-secondary)] [&>*]:my-0'

function NodeDetailHeader({ facts, projection, qualifiedTitle: title, chapterHeading, node: n, lang, planner }: Props) {
  const { semanticKind, cardKind, endingKind, positiveEnding, returnsToMenu, safeTag } = projection.header
  const events = facts.eventMarks
  return (
    <header>
      <div className="flex flex-wrap items-center gap-2">
        <CardKindPill
          endingKind={endingKind}
          positiveEnding={positiveEnding}
          semanticKind={semanticKind}
          kind={cardKind}
          lang={lang}
          title={title}
        />
        {returnsToMenu && <ReturnToMenuBadge lang={lang} />}
        <small className="drawer-eyebrow text-xs font-medium text-[var(--ink-muted)]">{chapterHeading}</small>
      </div>
      <h2 className="drawer-title mt-1 text-xl leading-snug font-semibold text-[var(--ink-primary)]">{title}</h2>
      {(planner || n.skipBadge || n.routeBadges.length > 0 || events.length > 0 || safeTag) && (
        <div className="mt-2 flex flex-wrap gap-1.5">
          {planner === 'critical' && <KeyChoiceBadge lang={lang} placement="inline" />}
          {(planner === 'free' || planner === 'path') && <PathBadge kind={planner} lang={lang} placement="inline" />}
          {planner === 'trap' && <TrapBadge lang={lang} />}
          {n.skipBadge && <SkipBadge lang={lang} badge={n.skipBadge} />}
          {n.routeBadges.map((badge, index) => (
            <RouteEffectBadge key={index} lang={lang} effect={badge.effect} label={badge.label} />
          ))}
          {events.map((mark) => (
            <EventBadge full key={mark} lang={lang} mark={mark} />
          ))}
          {safeTag && <EndingSafeTagBadge>{safeTag}</EndingSafeTagBadge>}
        </div>
      )}
    </header>
  )
}

function AsideNotes({ asideNotes, lang }: { asideNotes: ReturnType<typeof nodeFacts>['asideNotes']; lang: Lang }) {
  return asideNotes.map(({ id, text, segments }) => (
    <p
      key={id}
      className="detail-aside rounded-lg bg-[var(--accent-sky-soft)] px-3 py-2 text-sm leading-relaxed whitespace-pre-line text-[var(--accent-sky-deep)]"
    >
      {segments ? <CommentSegments segments={segments} lang={lang} /> : text}
    </p>
  ))
}

function replayOutcomeData(props: Props) {
  const { steamMenusLoading } = props
  const { reduced, parentRetry, jumps, returns } = props.facts
  const waitingReturnLabels = Boolean(steamMenusLoading && returns.length > 0)
  const visibleJumps = jumps.filter(
    (jump) =>
      !(jump.kind === 'retry' && jump.target.nodeId === parentRetry?.parentId) &&
      !(waitingReturnLabels && jump.kind === 'menuReturn'),
  )
  const replayJumps = visibleJumps.filter((jump) => jump.kind !== 'transition')
  const transitionJumps = visibleJumps.filter((jump) => jump.kind === 'transition')
  const hasReplayOutcomes = replayJumps.length > 0 || Boolean(reduced || parentRetry)
  return { waitingReturnLabels, replayJumps, transitionJumps, hasReplayOutcomes }
}

function JumpButton({ props, jump }: { props: Props; jump: Props['facts']['jumps'][number] }) {
  const { lang, jumpToNode } = props
  const { returnLabels } = props.facts
  const locale = { locale: lang }
  const { kind, target } = jump
  const sep = localeSeparator(lang)
  const section = jumpTargetTitle(target.sectionId, lang)
  const text = lookup(props, target.nodeId)?.text ?? ''
  const label = kind === 'retry' && text && text !== section ? text + sep + section : text || section
  return (
    <Button
      data-retry-target={kind === 'retry' ? target.nodeId : undefined}
      className={(kind === 'menuReturn' ? 'replay ' : 'jump ') + action}
      onClick={() => jumpToNode(target.sectionId, target.nodeId)}
    >
      {returnLabels
        ? returnLabels[0]
        : kind === 'transition'
          ? m.ui_continue_to({}, locale)
          : m.ui_replay_from({}, locale)}
      {sep}
      <ReferenceToken reference={target}>{label}</ReferenceToken>
    </Button>
  )
}

function ReplayOutcomes(props: Props) {
  const { lang, data, jumpToNode, navigateNode } = props
  const locale = { locale: lang }
  const { sectionId } = data
  const { reduced, parentRetry } = props.facts
  const { replayJumps } = replayOutcomeData(props)
  return (
    <>
      {replayJumps.map((jump) => (
        <JumpButton key={jump.kind + jump.target.nodeId} props={props} jump={jump} />
      ))}
      {reduced && (
        <Button
          data-target={reduced.parent.nodeId}
          className={'replay ' + action}
          onClick={() => navigateNode(reduced.parent.nodeId)}
        >
          {m.ui_reduced_return({}, locale)}
          {localeSeparator(lang)}
          <ReferenceToken reference={reduced.parent}>{lookup(props, reduced.parent.nodeId)!.text}</ReferenceToken>
        </Button>
      )}
      {parentRetry && (
        <div className="grid gap-1.5">
          <p className="detail-retry-outcome text-sm leading-relaxed text-[var(--ink-secondary)]">
            {parentRetry.trigger}
          </p>
          <Button
            className={'retry-parent ' + action}
            data-retry-target={parentRetry.parentId}
            onClick={() => jumpToNode(sectionId, parentRetry.parentId)}
          >
            {parentRetry.kind === 'conditional-retry'
              ? m.ui_conditional_retry({}, locale)
              : m.ui_retry_menu({}, locale)}
            {localeSeparator(lang)}
            <ReferenceToken reference={{ nodeId: parentRetry.parentId }}>
              {lookup(props, parentRetry.parentId)?.text ?? parentRetry.parentId}
            </ReferenceToken>
          </Button>
        </div>
      )}
    </>
  )
}

function NodeDetailShell({ kind, children, ...props }: Props & { kind: SemanticNodeKind; children: ReactNode }) {
  const { lang, detailLoadFailed, steamMenusLoading, navigateNode } = props
  const locale = { locale: lang }
  const { reduced, returnLabels, jumps, continuations } = props.facts
  const { waitingReturnLabels, transitionJumps, hasReplayOutcomes } = replayOutcomeData(props)
  const showContinuations = Boolean(reduced || jumps.some((jump) => jump.kind !== 'transition'))
  const visibleContinuations = !waitingReturnLabels && showContinuations ? continuations : []
  const showFooterReplay = kind !== 'choice-option' && hasReplayOutcomes
  const hasFooter = transitionJumps.length > 0 || showFooterReplay || visibleContinuations.length > 0

  return (
    <section className="grid min-w-0 gap-3 wrap-anywhere">
      <NodeDetailHeader {...props} />
      {kind !== 'choice-option' && <AsideNotes asideNotes={props.facts.asideNotes} lang={lang} />}
      {detailLoadFailed ? (
        <div className="load-error" role="alert">
          {m.ui_detail_load_failed({}, locale)}
          <button type="button" onClick={() => location.reload()}>
            {m.ui_reload_page({}, locale)}
          </button>
        </div>
      ) : (
        steamMenusLoading && (
          <div role="status" aria-busy="true" className="grid gap-2 py-1">
            <span className="sr-only">{m.ui_game_menu_loading({}, locale)}</span>
            <Skeleton className="h-3 w-1/3" />
            <Skeleton className="h-8" />
          </div>
        )
      )}
      {children}
      {hasFooter && (
        <div className="grid gap-2">
          <Separator className="mb-1" />
          {transitionJumps.map((jump) => (
            <JumpButton key={jump.kind + jump.target.nodeId} props={props} jump={jump} />
          ))}
          {showFooterReplay && <ReplayOutcomes {...props} />}
          {visibleContinuations.map(({ nodeId: to }) => (
            <Button key={to} data-target={to} className={'continue ' + action} onClick={() => navigateNode(to)}>
              {returnLabels && returnLabels[1] + localeSeparator(lang)}
              <ReferenceToken reference={{ nodeId: to }}>{destination(props, to, true)}</ReferenceToken>
            </Button>
          ))}
        </div>
      )}
    </section>
  )
}

function lookup({ nodeIndex, data }: Props, id: string) {
  const { sectionId } = data
  const indexed = nodeIndex?.get(id)
  if (indexed) return indexed
  const local = data.nodes.find((node) => node.id === id)
  return local ? { sectionId, text: local.text } : data.externalLabels?.[id]
}

function destination(props: Props, id: string, exit: boolean) {
  const {
    lang,
    data: { sectionId },
  } = props
  const locale = { locale: lang }
  const dest = lookup(props, id)
  if (!dest) return m.ui_choice_target({}, locale)
  const sep = localeSeparator(lang)
  const title = dest.text
  if (exit) return m.ui_continue_to({}, locale) + sep + title
  return dest.sectionId === sectionId
    ? m.ui_choice_target({}, locale)
    : m.ui_go_to({ target: jumpTargetTitle(dest.sectionId, lang) + sep + title }, locale)
}

function sourceLink(props: Props, label: string, ref: NodeRef, condition?: GraphNode) {
  const text = lookup(props, ref.nodeId)
  const { lang, jumpToNode } = props
  const showTitle = Boolean(condition || text?.text !== props.node.text)
  return (
    <Button
      variant="outline"
      data-target={ref.nodeId}
      onClick={() => jumpToNode(ref.sectionId, ref.nodeId)}
      className="h-auto w-full justify-between bg-[var(--bg-sidebar)] px-3 py-2 text-left whitespace-normal"
    >
      <span className="min-w-0">
        <span className="block text-xs text-[var(--ink-secondary)]">
          {label}
          {localeSeparator(lang)}
          {jumpTargetTitle(ref.sectionId, lang)}
        </span>
        {showTitle && (
          <span className="mt-1 block text-sm leading-relaxed">
            <ReferenceToken reference={ref}>
              {condition && condition.text + ' → '}
              {text?.text ?? label}
            </ReferenceToken>
          </span>
        )}
      </span>
      <ArrowUpRight size={15} className="shrink-0 text-[var(--accent-sky-deep)]" aria-hidden />
    </Button>
  )
}

function conditionSource(props: Props) {
  const { source } = props.facts
  return source && sourceLink(props, m[source.kind]({}, { locale: props.lang }), source.target)
}

function SourceContextCard({ children }: { children: ReactNode }) {
  return (
    <Card data-detail-card data-source-context className={card}>
      {children}
    </Card>
  )
}

function CautionCard({ caution, lang }: { caution: ReturnType<typeof nodeFacts>['caution']; lang: Lang }) {
  if (!caution) return null
  return (
    <Card data-detail-card data-note-tier="emphasis" data-caution variant="warm" className="grid gap-2 p-3 text-sm">
      <h3 className="font-semibold text-amber-900">{m.ui_caution({}, { locale: lang })}</h3>
      <p className="m-0 whitespace-pre-line text-[0.88rem] leading-[1.6] text-[#4e3f22]">
        {caution.segments ? <CommentSegments segments={caution.segments} lang={lang} /> : <span>{caution.text}</span>}
      </p>
    </Card>
  )
}

function NoteSection({
  node,
  lang,
  paths,
  rules,
}: Pick<Props, 'node' | 'lang'> & {
  paths: NonNullable<GraphNode['comment']>['optionGroups']
  rules?: Props['facts']['rules']
}) {
  const comment = node.comment
  const title = distinctNoteTitle(node)
  if (!comment) return null
  return (
    <section data-note className="grid gap-2">
      <h3 className="font-semibold text-[var(--accent-sky-deep)]">
        {m.ui_note_label({}, { locale: lang })}
        {title && localeSeparator(lang) + title}
      </h3>
      <CommentBody
        includeCaution={false}
        headerEvents
        comment={comment}
        rules={rules}
        preserveRuleOrder={Boolean(node.formulaRef || node.conditionFormula)}
        lang={lang}
        optionGroups={paths}
      />
    </section>
  )
}

function DetailNotes({
  includeEventGroups = true,
  includeCaution = true,
  ...props
}: Props & { includeEventGroups?: boolean; includeCaution?: boolean }) {
  const { lang, facts } = props
  const locale = { locale: lang }
  const { paths, scriptNote: script, scriptNoteSegments, attributed, notes, caution, hasCommentNoteBody } = facts
  const groups = includeEventGroups ? attributed.filter((group) => group.eventNote) : []

  const infoBlocks: { key: string; content: ReactNode }[] = []
  for (const note of notes) {
    infoBlocks.push({
      key: note.id,
      content: (
        <p className="ending-note-box m-0 text-sm leading-relaxed whitespace-pre-line text-[var(--ink-primary)]">
          {note.segments ? (
            <CommentSegments
              segments={qualifyCommentLinks(note.segments, (id) => sectionTitle(lang, id), lang)}
              lang={lang}
            />
          ) : (
            note.text
          )}
        </p>
      ),
    })
  }
  if (hasCommentNoteBody) {
    infoBlocks.push({
      key: props.node.id + ':note',
      content: (
        <NoteSection
          node={facts.supplement}
          lang={lang}
          paths={paths}
          rules={facts.model.semanticKind === 'condition' ? undefined : facts.rules}
        />
      ),
    })
  }
  if (groups.length > 0) {
    infoBlocks.push({
      key: props.node.id + ':events',
      content: <OptionEventSection embedded groups={groups} lang={lang} />,
    })
  }
  if (script) {
    infoBlocks.push({
      key: props.node.id + ':script',
      content: (
        <section className="grid gap-1.5">
          <h3 className="font-semibold text-[var(--accent-sky-deep)]">{m.ui_script_note({}, locale)}</h3>
          <p className="script-note m-0 text-sm leading-relaxed whitespace-pre-line text-muted-foreground">
            {scriptNoteSegments ? (
              <CommentSegments
                segments={qualifyCommentLinks(scriptNoteSegments, (id) => sectionTitle(lang, id), lang)}
                lang={lang}
              />
            ) : (
              script
            )}
          </p>
        </section>
      ),
    })
  }

  return (
    <>
      {infoBlocks.length > 0 && (
        <Card data-detail-card data-note-tier="info" className={card}>
          {infoBlocks.map((block, index) => (
            <Fragment key={block.key}>
              {index > 0 && <Separator />}
              {block.content}
            </Fragment>
          ))}
        </Card>
      )}
      {includeCaution && <CautionCard caution={caution} lang={lang} />}
    </>
  )
}

function MenuList({ referenced, ...props }: Props & { referenced?: boolean }) {
  const { facts, lang, navigateNode, data } = props
  const { refs } = facts
  const menus = referenced ? facts.referenced : facts.menus
  if (!menus.length) {
    return referenced && refs?.length ? (
      <Alert variant="warm" className="referenced-missing">
        {m.ui_referenced_menu_missing({}, { locale: lang })} <code>{refs.join(', ')}</code>
      </Alert>
    ) : null
  }
  return (
    <GameMenu
      menus={menus}
      step={referenced ? undefined : props.step}
      lang={lang}
      mode={referenced ? 'referenced' : 'current'}
      sectionId={data.sectionId}
      targetSection={(id) => lookup(props, id)?.sectionId}
      onNavigate={navigateNode}
      destination={(id, exit) => destination(props, id, exit)}
    />
  )
}

function SavePrior({ lang, earlier, outcome }: { lang: Lang; earlier: SaveReason[]; outcome: SaveReason[] }) {
  const locale = { locale: lang }
  const chip = (item: SaveReason) => (
    <span key={JSON.stringify(item.alternatives)} className="rounded bg-amber-100 px-1.5">
      {item.label}
    </span>
  )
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

type SaveArmDestination = ActiveSavePoint['arms'][number]['destinations'][number]

type PriorDestinationGroup = {
  key: string
  earlier: SaveReason[]
  outcome: SaveReason[]
  destinations: SaveArmDestination[]
}

function groupDestinationsByPrior(destinations: SaveArmDestination[]): PriorDestinationGroup[] {
  const groups = new Map<string, PriorDestinationGroup>()
  for (const dest of destinations) {
    const earlier = dest.prior.filter((item) => item.alternatives.length === 1 || !item.outcome)
    const outcome = dest.prior.filter((item) => item.outcome)
    const key = JSON.stringify([
      earlier.map((item) => [item.label, item.alternatives]),
      outcome.map((item) => [item.label, item.alternatives]),
    ])
    const existing = groups.get(key)
    if (existing) {
      existing.destinations.push(dest)
    } else {
      groups.set(key, { key, earlier, outcome, destinations: [dest] })
    }
  }
  return [...groups.values()]
}

function ChoiceMenuDetail(props: Props) {
  const { lang, jumpToNode } = props
  const savePoint = props.projection.savePoint
  const locale = { locale: lang }
  const sep = localeSeparator(lang)
  const totalDestinations = savePoint?.arms.reduce((sum, arm) => sum + arm.destinations.length, 0) ?? 0
  const defaultOpen = totalDestinations <= 3
  const hasFollowUp = Boolean(savePoint?.arms.some((arm) => arm.destinations.some((d) => d.followUp)))
  return (
    <>
      <MenuList {...props} />
      {savePoint && (
        <Card
          data-detail-card
          data-note-tier="emphasis"
          data-save-point={savePoint.scope}
          variant="warm"
          className="grid gap-2 p-3 text-sm"
        >
          <h3 className="font-semibold text-amber-900">{m.ui_save_heading({}, locale)}</h3>
          <p className="text-xs leading-relaxed text-[var(--ink-secondary)]">
            {(savePoint.replay
              ? m.ui_save_replay
              : savePoint.scope === 'cross-route'
                ? m.ui_save_cross
                : m.ui_save_inside)({}, locale)}
          </p>
          {hasFollowUp && (
            <p data-save-follow-up className="text-xs leading-relaxed text-amber-900">
              {m.ui_save_follow_up({}, locale)}
            </p>
          )}
          {savePoint.missing.length > 0 && (
            <div
              data-save-requires
              className="flex flex-wrap items-center gap-1 text-xs leading-relaxed text-amber-900"
            >
              <strong>{m.ui_require({}, locale)}</strong>
              {savePoint.missing.map((req) => (
                <Badge key={req} variant="gold" size="compact" className="max-w-full wrap-anywhere whitespace-normal">
                  {req}
                </Badge>
              ))}
            </div>
          )}
          <div className="grid gap-1.5">
            {savePoint.arms.map((arm) => {
              const groups = groupDestinationsByPrior(arm.destinations)
              const preview = arm.destinations.map((d) => d.label).join(sep)
              return (
                <DisclosureCard
                  key={`${props.node.id}:${arm.choice}:${defaultOpen ? 'open' : 'closed'}`}
                  data-save-arm={arm.choice}
                  open={defaultOpen || undefined}
                  className="border-amber-200/80 bg-white/75 p-2.5"
                  summary={
                    <span className="grid gap-0.5">
                      <span className="flex items-center justify-between gap-2">
                        <span className="min-w-0 font-semibold text-[var(--ink-primary)]">{arm.label}</span>
                        <Badge variant="gold" size="compact" className="shrink-0 tabular-nums">
                          {arm.destinations.length}
                        </Badge>
                      </span>
                      <span
                        aria-hidden="true"
                        className="truncate text-[11px] font-normal text-[var(--ink-secondary)] group-open:hidden"
                      >
                        {preview}
                      </span>
                    </span>
                  }
                >
                  <div className="mt-2 grid gap-2 text-xs leading-relaxed">
                    {groups.map((group, groupIndex) => (
                      <div
                        key={group.key}
                        data-save-prior-group
                        className={groupIndex > 0 ? 'grid gap-1.5 border-t border-amber-200/70 pt-2' : 'grid gap-1.5'}
                      >
                        {group.destinations.map(({ id, section, label, missing }) => (
                          <div key={id} className="flex flex-wrap items-center gap-1.5">
                            <span aria-hidden="true" className="text-[var(--ink-secondary)]">
                              →
                            </span>
                            <button
                              type="button"
                              className="cursor-pointer text-left"
                              onClick={() => jumpToNode(section, id)}
                            >
                              <ReferenceToken reference={{ nodeId: id }}>{label}</ReferenceToken>
                            </button>
                            {missing.length > 0 && (
                              <span data-save-requires className="inline-flex flex-wrap items-center gap-1">
                                {missing.map((req) => (
                                  <Badge
                                    key={req}
                                    variant="gold"
                                    size="compact"
                                    className="max-w-full wrap-anywhere whitespace-normal"
                                  >
                                    {req}
                                  </Badge>
                                ))}
                              </span>
                            )}
                          </div>
                        ))}
                        <SavePrior lang={lang} earlier={group.earlier} outcome={group.outcome} />
                      </div>
                    ))}
                  </div>
                </DisclosureCard>
              )
            })}
          </div>
        </Card>
      )}
      <DetailNotes {...props} />
    </>
  )
}

function ChoiceOptionDetail(props: Props) {
  const { node: n, lang, projection } = props
  const locale = { locale: lang }
  const { borrowed, attributed, siblingMenuGroups } = props.facts
  const { hasReplayOutcomes } = replayOutcomeData(props)
  const optionPaths = borrowed?.optionPaths ?? []
  const eventGroups = attributed.filter((group) => group.eventNote)
  const parentLink = projection.parentContext
  return (
    <>
      {parentLink && (
        <SourceContextCard>
          {sourceLink(props, m[parentLink.labelKey]({}, locale), parentLink.target)}
        </SourceContextCard>
      )}
      <AsideNotes asideNotes={props.facts.asideNotes} lang={lang} />
      <DetailNotes {...props} includeEventGroups={false} />
      {hasReplayOutcomes && (
        <Card data-detail-card data-option-direct-outcome className={card}>
          <h3 className="font-semibold text-[var(--accent-sky-deep)]">{m.ui_option_direct_outcome({}, locale)}</h3>
          <div className="grid gap-2">
            <ReplayOutcomes {...props} />
          </div>
        </Card>
      )}
      {(optionPaths.length > 0 || eventGroups.length > 0) && (
        <Card data-detail-card data-option-downstream className={card}>
          {optionPaths.length > 0 && (
            <>
              <h3 className="font-semibold text-[var(--accent-sky-deep)]">{m.ui_option_downstream({}, locale)}</h3>
              <OptionPathSection optionGroups={optionPaths.map((item) => item.group)} lang={lang} heading={null} />
            </>
          )}
          {optionPaths.length > 0 && eventGroups.length > 0 && <Separator />}
          {eventGroups.length > 0 && <OptionEventSection embedded groups={eventGroups} lang={lang} />}
        </Card>
      )}
      <MenuList {...props} referenced />
      {siblingMenuGroups.length > 0 && (
        <Card data-detail-card data-sibling-options className={card}>
          <h3 className="font-semibold text-[var(--accent-sky-deep)]">{m.ui_sibling_options({}, locale)}</h3>
          {siblingMenuGroups.map((group) => (
            <div key={group.key}>
              {group.scopePriority === 'primary' &&
                group.variantNotes.map((note) => (
                  <h4 key={note.text} className="menu-alternative mb-1 font-semibold">
                    <VariantNote menu={{ variantNote: note.text, variantNoteSegments: note.segments }} lang={lang} />
                  </h4>
                ))}
              <ol className="grid gap-1">
                {group.choices.map((choice) => {
                  const hint = choiceHint(props.step, choice.nodeId, lang)
                  return (
                    <li
                      key={choice.index}
                      aria-current={choice.nodeId === n.id || undefined}
                      data-plan-answer={hint ? choice.nodeId : undefined}
                      className="rounded-md px-2 py-1 aria-current:bg-[var(--accent-sky-soft)] aria-current:font-semibold"
                    >
                      {choice.index + 1}.{' '}
                      {!choice.nodeId ? (
                        choice.text
                      ) : choice.nodeId === n.id ? (
                        <ReferenceToken reference={{ nodeId: n.id }} className="no-underline font-semibold">
                          {choice.text}
                        </ReferenceToken>
                      ) : (
                        <button type="button" className="text-left" onClick={() => props.navigateNode(choice.nodeId!)}>
                          <ReferenceToken reference={{ nodeId: choice.nodeId }}>{choice.text}</ReferenceToken>
                        </button>
                      )}
                      {hint && (
                        <Badge variant="leaf" size="compact" className="ml-1">
                          {hint}
                        </Badge>
                      )}
                    </li>
                  )
                })}
              </ol>
              {group.scopePriority === 'secondary' && group.variantNotes.length > 0 && (
                <DisclosureCard
                  data-sibling-scopes
                  className="mt-2 p-2.5"
                  summary={m.ui_sibling_menu_scopes({ count: group.variantNotes.length }, locale)}
                >
                  <ul className="mt-2 grid list-disc gap-1.5 pl-4 text-xs text-[var(--ink-secondary)]">
                    {group.variantNotes.map((note) => (
                      <li key={note.text}>
                        <VariantNote
                          menu={{ variantNote: note.text, variantNoteSegments: note.segments }}
                          lang={lang}
                        />
                      </li>
                    ))}
                  </ul>
                </DisclosureCard>
              )}
            </div>
          ))}
        </Card>
      )}
      {borrowed?.hasDisclosure && (
        <DisclosureCard
          data-parent-menu-notes
          summary={
            <span className="flex flex-wrap items-center gap-1.5">
              <span>
                {(borrowed.otherMenuPaths.length > 0 ? m.ui_parent_menu_other_paths : m.ui_parent_menu_notes)(
                  {},
                  locale,
                )}
                {localeSeparator(lang)}
                {distinctNoteTitle(borrowed.node) ?? borrowed.node.text}
              </span>
              {borrowed.hasCaution && (
                <Badge variant="gold" size="compact">
                  {m.ui_caution({}, locale)}
                </Badge>
              )}
            </span>
          }
        >
          <div className="mt-3 grid gap-3 text-sm leading-relaxed text-[var(--ink-secondary)] [&>*]:my-0">
            <CommentBody
              headerEvents={false}
              comment={borrowed.node.comment!}
              rules={borrowed.node.derivedRules}
              lang={lang}
              optionGroups={borrowed.otherMenuPaths.map((item) => item.group)}
              pathsHeading={m.ui_other_choice_paths({}, locale)}
            />
          </div>
        </DisclosureCard>
      )}
    </>
  )
}

function ConditionDetail(props: Props) {
  const { lang, navigateNode, projection } = props
  const locale = { locale: lang }
  const { basisKey, orbRequirement: req } = projection.conditionBasis
  const category = basisKey && m[basisKey]
  const { rules, hint, source, continuations, caution } = props.facts
  const hasCheckSummary = Boolean(category || req)
  const hasFactors = Boolean(source || rules?.length || hint)
  return (
    <>
      <Card data-detail-card className={card} data-condition-basis>
        <div data-condition-check className="grid gap-1.5">
          <h3 className="font-semibold text-[var(--accent-sky-deep)]">{m.ui_detail_basis({}, locale)}</h3>
          {category && <p className="m-0 text-sm text-[var(--ink-secondary)]">{category({}, locale)}</p>}
          {req && (
            <p className="m-0 font-medium text-[var(--ink-primary)]">
              {m.ui_light_orbs({}, locale)}{' '}
              {'minimum' in req ? '≥ ' + req.minimum : 'maximum' in req ? '≤ ' + req.maximum : '= ' + req.exact}
            </p>
          )}
        </div>
        {hasFactors && (
          <>
            {hasCheckSummary && <Separator />}
            <div data-condition-factors className="grid gap-2.5">
              {conditionSource(props)}
              {rules && <ConditionRules rules={rules} lang={lang} />}
              {hint && <ChoiceHint segments={hint.segments} lang={lang} />}
            </div>
          </>
        )}
        <MenuList {...props} />
      </Card>
      <CautionCard caution={caution} lang={lang} />
      {continuations.length > 0 && (
        <Card data-detail-card data-condition-outcomes className={card}>
          <h3 className="font-semibold text-[var(--accent-sky-deep)]">{m.ui_chapter_branches({}, locale)}</h3>
          <div className="grid gap-2">
            {continuations.map((target) => {
              const label = lookup(props, target.nodeId)?.text ?? target.nodeId
              return (
                <Button
                  key={target.nodeId}
                  variant="outline"
                  data-target={target.nodeId}
                  onClick={() => navigateNode(target.nodeId)}
                  className="h-auto w-full justify-between bg-[var(--bg-sidebar)] px-3 py-2 text-left whitespace-normal"
                >
                  <span className="min-w-0 text-sm leading-relaxed">
                    <ReferenceToken reference={target}>{label}</ReferenceToken>
                  </span>
                  <ArrowUpRight size={15} className="shrink-0 text-[var(--accent-sky-deep)]" aria-hidden />
                </Button>
              )
            })}
          </div>
        </Card>
      )}
      <DetailNotes {...props} includeCaution={false} />
    </>
  )
}

function ConditionBranchDetail(props: Props) {
  const locale = { locale: props.lang }
  const { explanation } = props.facts
  const parentLink = props.projection.parentContext
  return (
    <>
      <SourceContextCard>
        {parentLink && sourceLink(props, m[parentLink.labelKey]({}, locale), parentLink.target)}
        {conditionSource(props)}
      </SourceContextCard>
      {explanation && (
        <Card data-detail-card data-skip-cause className={card}>
          <h3 className="font-semibold text-[var(--accent-sky-deep)]">{explanation.heading}</h3>
          <p>{explanation.summary}</p>
          <ConditionRules lang={props.lang} rules={explanation.rules} />
        </Card>
      )}
      <DetailNotes {...props} />
    </>
  )
}

function EndingDetail(props: Props) {
  return <DetailNotes {...props} />
}

function EventDetail({ condition, ...props }: Props & { condition?: GraphNode }) {
  const parentLink = props.projection.parentContext
  return (
    <>
      {parentLink && (
        <SourceContextCard>
          {sourceLink(props, m[parentLink.labelKey]({}, { locale: props.lang }), parentLink.target, condition)}
        </SourceContextCard>
      )}
      <DetailNotes {...props} />
    </>
  )
}

export function NodeDetailPanel(input: PanelProps) {
  const { data, steamMenus, lang, node, savePoint } = input
  // Skip context already has its own badge below the heading.
  const { qualify } = useMemo(
    () => chapterTitles(data, steamMenus, (date) => m.ui_branch_date({ date }, { locale: lang }), undefined, lang),
    [data, steamMenus, lang],
  )
  const qualifiedTitle = qualify(node.id, node.text)
  const facts = nodeFacts(data, node, lang, { ...input, skipExplanation })
  const projection = projectNodeSemantics(data, node, facts, { qualifiedTitle, savePoint })
  const { model } = facts
  const menu =
    model.semanticKind === 'choice-option'
      ? model.parent.id
      : model.semanticKind === 'choice-menu'
        ? node.id
        : undefined
  const visits = menu ? input.plan?.choices.filter((step) => step.menu === menu) : undefined
  // A static card cannot identify the current visit to a repeated menu.
  const step = visits?.length === 1 ? visits[0] : undefined
  const props = { ...input, facts, projection, qualifiedTitle, step }
  function detail() {
    switch (model.semanticKind) {
      case 'choice-menu':
        return <ChoiceMenuDetail {...props} />
      case 'choice-option':
        return <ChoiceOptionDetail {...props} />
      case 'condition':
        return <ConditionDetail {...props} />
      case 'condition-branch':
        return <ConditionBranchDetail {...props} />
      case 'ending':
        return <EndingDetail {...props} />
      case 'event':
        return <EventDetail {...props} condition={model.condition} />
    }
  }
  return (
    <NodeDetailShell {...props} kind={model.semanticKind}>
      {detail()}
    </NodeDetailShell>
  )
}
