import type { NodeIndexEntry } from '@clannad/core/types'
import type { ActiveSavePoint, SaveReason } from './save-points'
import { skipExplanation } from './skip-explanation'
import { Alert } from '@/components/ui/alert'
import { Button } from '@/components/ui/button'
import { Card } from '@/components/ui/card'
import { Separator } from '@/components/ui/separator'
import type { ReactNode } from 'react'
import type { SemanticNodeKind } from '@clannad/core/node-schema'
import { visualKind } from './node-schema'
import { hasRemainingCommentBody, type OptionAttribution } from '@clannad/core/option-events'
import { ArrowUpRight } from 'lucide-react'
import { Badge } from '@/components/ui/badge'
import { CardKindPill, EventBadge, RouteEffectBadge, SkipBadge } from './flowchart-node-card'
import { ChoiceHint, CommentBody, ConditionRules, OptionEventSection } from './comment-body'
import { GameMenu } from './game-menu'
import { distinctNoteTitle, nodeFacts } from './presentation'
import { permitted, visibleText, visibleBadge } from './visibility'
import { m, type Lang } from './i18n'
import { jumpTargetTitle } from './manifest'
import type { GraphNode, Section } from '@clannad/core/types'
import { Skeleton } from '@/components/ui/skeleton'
import type { SteamMenus } from './data'
import type { NodeRef } from '@clannad/core/choice-ref'

type Props = PanelProps & { facts: ReturnType<typeof nodeFacts> }
type PanelProps = {
  attribution: OptionAttribution
  data: Section
  savePoint?: ActiveSavePoint
  steamMenusLoading?: boolean
  steamMenusFailed?: boolean
  chapterHeading: string
  node: GraphNode
  lang: Lang
  steamMenus?: SteamMenus | null
  nodeIndex?: ReadonlyMap<string, NodeIndexEntry>
  spoilerShield: boolean
  jumpToNode: (section: string, id: string) => void
  navigateNode: (id: string) => void
  planFromHere?: () => void
}

const action = 'h-auto justify-start py-2 text-left whitespace-normal text-[var(--accent-sky-deep)]'

const card = 'grid gap-3 p-3 text-sm leading-relaxed text-[var(--ink-secondary)] [&>*]:my-0'

function NodeDetailHeader({
  facts,
  chapterHeading,
  node: n,
  lang,
  spoilerShield,
  kind,
}: Props & { kind: SemanticNodeKind }) {
  const title = visibleText(n, spoilerShield, m.ui_spoiler_hidden({}, { locale: lang }))
  const ending = n.endingMeta
  const events = facts.eventMarks
  return (
    <header>
      <div className="flex flex-wrap items-center gap-2">
        <CardKindPill
          positiveEnding={!!n.endingKind && n.endingKind !== 'bad'}
          returnsToMenu={facts.returns.length > 0}
          semanticKind={kind}
          kind={visualKind({ semanticKind: kind }, n)}
          lang={lang}
          title={title}
        />
        <small className="drawer-eyebrow text-xs font-medium text-[var(--ink-muted)]">{chapterHeading}</small>
      </div>
      <h2 className="drawer-title mt-1 text-xl leading-snug font-semibold text-[var(--ink-primary)]">{title}</h2>
      {(n.skipBadge || n.routeBadges.length > 0 || events.length > 0 || ending?.safeTag) && (
        <div className="mt-2 flex flex-wrap gap-1.5">
          {n.skipBadge && <SkipBadge lang={lang} badge={n.skipBadge} />}
          {n.routeBadges.map((badge, index) => (
            <RouteEffectBadge
              key={index}
              lang={lang}
              effect={badge.effect}
              label={visibleBadge(badge, spoilerShield, m.ui_spoiler_hidden({}, { locale: lang }))}
            />
          ))}
          {events.map((mark) => (
            <EventBadge full key={mark} lang={lang} mark={mark} />
          ))}
          {ending?.safeTag && (
            <Badge variant="gold" className="whitespace-normal">
              {ending.safeTag}
            </Badge>
          )}
        </div>
      )}
    </header>
  )
}

function NodeDetailShell({ kind, children, ...props }: Props & { kind: SemanticNodeKind; children: ReactNode }) {
  const { lang, data, steamMenusFailed, steamMenusLoading, planFromHere, jumpToNode, navigateNode, spoilerShield } =
    props
  const locale = { locale: lang }
  const { sectionId } = data
  const { reduced, notes, asideNotes, parentRetry, returnLabels, jumps, returns, continuations } = props.facts
  const waitingReturnLabels = steamMenusLoading && returns.length > 0
  const visibleJumps = jumps.filter(
    (jump) =>
      !(jump.kind === 'retry' && jump.target.nodeId === parentRetry?.parentId) &&
      !(waitingReturnLabels && jump.kind === 'menuReturn'),
  )
  const showContinuations = Boolean(reduced || jumps.some((jump) => jump.kind !== 'transition'))

  return (
    <section className="grid min-w-0 gap-3 [overflow-wrap:anywhere]">
      <NodeDetailHeader {...props} kind={kind} />
      {asideNotes.map(({ id, text }) => (
        <p
          key={id}
          className="detail-aside rounded-lg bg-[var(--accent-sky-soft)] px-3 py-2 text-sm leading-relaxed whitespace-pre-line text-[var(--accent-sky-deep)]"
        >
          {text}
        </p>
      ))}
      {steamMenusFailed ? (
        <div className="load-error" role="alert">
          {m.ui_load_failed({}, locale)}
          <button type="button" onClick={() => location.reload()}>
            {m.ui_reload_page({}, locale)}
          </button>
        </div>
      ) : (
        steamMenusLoading && (
          <div className="grid gap-2 py-1" aria-busy="true" aria-label={m.ui_game_menu_title({}, locale)}>
            <Skeleton className="h-3 w-1/3" />
            <Skeleton className="h-8" />
          </div>
        )
      )}
      {notes
        .filter((note) => permitted(note.visibility, spoilerShield, 'display'))
        .map((note) => (
          <Alert key={note.id} variant="info" className="ending-note-box text-sm">
            {note.text}
          </Alert>
        ))}
      {children}
      {(visibleJumps.length > 0 || parentRetry || reduced || planFromHere) && (
        <div className="grid gap-2">
          <Separator className="mb-1" />
          {visibleJumps.map(({ kind, target }) => {
            const section = jumpTargetTitle(target.sectionId, lang)
            const text = visibleText(
              lookup(props, target.nodeId) ?? { text: '' },
              spoilerShield,
              m.ui_spoiler_hidden({}, { locale: lang }),
            )
            const label = kind === 'retry' && text && text !== section ? text + ' · ' + section : text || section
            return (
              <Button
                key={kind + target.nodeId}
                data-retry-target={kind === 'retry' ? target.nodeId : undefined}
                className={(kind === 'menuReturn' ? 'replay ' : 'jump ') + action}
                onClick={() => jumpToNode(target.sectionId, target.nodeId)}
              >
                {returnLabels
                  ? returnLabels[0]
                  : kind === 'transition'
                    ? m.ui_continue_to({}, locale)
                    : m.ui_replay_from({}, locale)}{' '}
                · {label}
              </Button>
            )
          })}
          {reduced && (
            <Button
              data-target={reduced.parent.nodeId}
              className={'replay ' + action}
              onClick={() => navigateNode(reduced.parent.nodeId)}
            >
              {m.ui_reduced_return({}, locale)} ·{' '}
              {visibleText(
                lookup(props, reduced.parent.nodeId)!,
                spoilerShield,
                m.ui_spoiler_hidden({}, { locale: lang }),
              )}
            </Button>
          )}
          {parentRetry && (
            <Button
              className={'retry-parent ' + action}
              data-retry-target={parentRetry.parentId}
              onClick={() => jumpToNode(sectionId, parentRetry.parentId)}
            >
              {parentRetry.kind === 'conditional-retry'
                ? m.ui_conditional_retry({}, locale)
                : m.ui_retry_menu({}, locale)}{' '}
              · {parentRetry.trigger}
            </Button>
          )}
          {!waitingReturnLabels &&
            showContinuations &&
            continuations.map(({ nodeId: to }) => (
              <Button key={to} data-target={to} className={'continue ' + action} onClick={() => navigateNode(to)}>
                {returnLabels && returnLabels[1] + ' · '}
                {destination(props, to, true)}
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
  const local = data.nodes.find((node) => node.id === id)
  return local ? { sectionId, text: local.text, spoiler: local.spoiler } : data.externalLabels?.[id]
}

function destination(props: Props, id: string, exit: boolean) {
  const {
    lang,
    spoilerShield,
    data: { sectionId },
  } = props
  const locale = { locale: lang }
  const dest = lookup(props, id)
  if (!dest) return m.ui_choice_target({}, locale)
  const title = visibleText(dest, spoilerShield, m.ui_spoiler_hidden({}, { locale: lang }))
  if (exit) return m.ui_continue_to({}, locale) + ' · ' + title
  return dest.sectionId === sectionId
    ? m.ui_choice_target({}, locale)
    : m.ui_go_to({ target: jumpTargetTitle(dest.sectionId, lang) + ' · ' + title }, locale)
}

function sourceLink(props: Props, label: string, ref: NodeRef, condition?: GraphNode) {
  const text = lookup(props, ref.nodeId) ?? { text: ref.nodeId }
  const { lang, spoilerShield, jumpToNode } = props
  return (
    <Button
      variant="outline"
      data-target={ref.nodeId}
      onClick={() => jumpToNode(ref.sectionId, ref.nodeId)}
      className="h-auto w-full justify-between bg-[var(--bg-sidebar)] px-3 py-2 text-left whitespace-normal"
    >
      <span className="min-w-0">
        <span className="block text-xs text-[var(--ink-secondary)]">
          {label} · {jumpTargetTitle(ref.sectionId, lang)}
        </span>
        <span className="block text-sm font-medium">
          {condition && visibleText(condition, spoilerShield, m.ui_spoiler_hidden({}, { locale: lang })) + ' → '}
          {visibleText(text, spoilerShield, m.ui_spoiler_hidden({}, { locale: lang }))}
        </span>
      </span>
      <ArrowUpRight size={15} className="shrink-0 text-[var(--accent-sky-deep)]" aria-hidden />
    </Button>
  )
}

function conditionSource(props: Props) {
  const { source } = props.facts
  return source && sourceLink(props, m[source.kind]({}, { locale: props.lang }), source.target)
}

function NoteSection({
  node,
  lang,
  spoilerShield,
  paths,
  parent = false,
}: Pick<Props, 'node' | 'lang' | 'spoilerShield'> & {
  paths: NonNullable<GraphNode['comment']>['optionGroups']
  parent?: boolean
}) {
  const comment = node.comment
  const title = distinctNoteTitle(node)
  if (!comment || !hasRemainingCommentBody(node, paths, parent)) return null
  return (
    <Card data-detail-card data-note className={card}>
      <h3 className="font-semibold text-[var(--accent-sky-deep)]">
        {m.ui_note_label({}, { locale: lang })}
        {title && ' · ' + title}
      </h3>
      <CommentBody
        headerEvents={!parent}
        spoilerShield={spoilerShield}
        comment={comment}
        lang={lang}
        optionGroups={paths}
      />
    </Card>
  )
}

function Notes(props: Props) {
  const { lang, spoilerShield, facts } = props
  const { paths, scriptNote: script, attributed } = facts
  const groups = attributed.filter((group) => group.eventNote)
  return (
    <>
      <NoteSection {...props} node={facts.supplement} paths={paths} />
      {groups.length > 0 && (
        <Card data-detail-card className={card}>
          <OptionEventSection spoilerShield={spoilerShield} groups={groups} lang={lang} />
        </Card>
      )}
      {script && (
        <p className="script-note text-sm leading-relaxed whitespace-pre-line text-muted-foreground">{script}</p>
      )}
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
            {(savePoint.replay
              ? m.ui_save_replay
              : savePoint.scope === 'cross-route'
                ? m.ui_save_cross
                : m.ui_save_inside)({}, locale)}
          </p>
          {savePoint.missing.length > 0 && (
            <p data-save-requires className="text-xs leading-relaxed text-amber-900">
              <strong>{m.ui_require({}, locale)}</strong> · {savePoint.missing.join(' · ')}
            </p>
          )}
          {savePoint.arms.map((arm) => (
            <div key={arm.choice} className="text-xs leading-relaxed">
              <strong>{arm.label}</strong>
              {arm.destinations.map(({ id, section, label, missing, prior }) => (
                <div key={id} className="mt-1 pl-2">
                  →{' '}
                  <button
                    className="cursor-pointer text-left text-[var(--accent-sky-deep)] underline underline-offset-2"
                    onClick={() => jumpToNode(section, id)}
                  >
                    {label}
                  </button>
                  {missing.length > 0 && (
                    <span data-save-requires className="ml-1 text-amber-900">
                      ({missing.join(' · ')})
                    </span>
                  )}
                  <SavePrior
                    lang={lang}
                    earlier={prior.filter((item) => item.alternatives.length === 1 || !item.outcome)}
                    outcome={prior.filter((item) => item.outcome)}
                  />
                </div>
              ))}
            </div>
          ))}
          {savePoint.arms.some((arm) => arm.destinations.some((d) => d.followUp)) && (
            <p data-save-follow-up className="text-xs text-amber-900">
              {m.ui_save_follow_up({}, locale)}
            </p>
          )}
        </Card>
      )}
      <Notes {...props} />
    </>
  )
}

function ChoiceOptionDetail({ parent: selection, ...props }: Props & { parent: GraphNode }) {
  const {
    node: n,
    data: { sectionId },
    lang,
    spoilerShield,
  } = props
  const locale = { locale: lang }
  const { borrowed } = props.facts
  return (
    <>
      <Card data-detail-card className={card}>
        {sourceLink(props, m.ui_detail_menu({}, locale), { sectionId, nodeId: selection.id })}
        {props.facts.parentMenus.map((menu) => (
          <div key={menu.scriptMenuId}>
            {props.facts.parentMenus.length > 1 && menu.variantNote && (
              <h4 className="menu-alternative mb-1 font-semibold">{menu.variantNote}</h4>
            )}
            <ol className="grid gap-1">
              {menu.choices.map((choice) => (
                <li
                  key={choice.index}
                  aria-current={choice.nodeId === n.id || undefined}
                  className="rounded-md px-2 py-1 aria-current:bg-[var(--accent-sky-soft)] aria-current:font-semibold"
                >
                  {choice.index + 1}. {choice.text}
                </li>
              ))}
            </ol>
          </div>
        ))}
      </Card>
      {borrowed && <NoteSection {...borrowed} parent lang={lang} spoilerShield={spoilerShield} />}
      <MenuList {...props} referenced />
      <Notes {...props} />
    </>
  )
}

function ConditionDetail(props: Props) {
  const { node, lang, spoilerShield } = props
  const locale = { locale: lang }
  const req = node.progressRequirement
  const basis = {
    counter: m.ui_detail_counter,
    routeState: m.ui_detail_route,
    aggregate: m.ui_detail_aggregate,
    sourceGuard: m.ui_detail_guard,
    retired: undefined,
  }
  const category = node.conditionBasis && basis[node.conditionBasis]
  const { rules, hint } = props.facts
  return (
    <>
      <Card data-detail-card className={card} data-condition-basis>
        <h3 className="font-semibold text-[var(--accent-sky-deep)]">{m.ui_detail_basis({}, locale)}</h3>
        {conditionSource(props)}
        {req?.kind === 'orbs' && (
          <p>
            {m.ui_light_orbs({}, locale)}{' '}
            {'minimum' in req ? '≥ ' + req.minimum : 'maximum' in req ? '≤ ' + req.maximum : '= ' + req.exact}
          </p>
        )}
        {!rules && !hint && !req && category && <p>{category({}, locale)}</p>}
        {rules && <ConditionRules rules={rules} lang={lang} spoilerShield={spoilerShield} />}
        {hint && <ChoiceHint segments={hint.segments} lang={lang} spoilerShield={spoilerShield} />}
        <MenuList {...props} />
      </Card>
      <Notes {...props} />
    </>
  )
}

function ConditionBranchDetail({ parent, ...props }: Props & { parent: GraphNode }) {
  const locale = { locale: props.lang }
  const { explanation } = props.facts
  return (
    <>
      {sourceLink(props, m.ui_detail_parent({}, locale), { sectionId: props.data.sectionId, nodeId: parent.id })}
      {conditionSource(props)}
      {explanation && (
        <Card data-detail-card data-skip-cause className={card}>
          <h3 className="font-semibold text-[var(--accent-sky-deep)]">{explanation.heading}</h3>
          <p>{explanation.lead}</p>
          <p>{explanation.description}</p>
          <ConditionRules lang={props.lang} spoilerShield={props.spoilerShield} rules={explanation.rules} />
        </Card>
      )}
      <Notes {...props} />
    </>
  )
}

function EndingDetail(props: Props) {
  return <Notes {...props} />
}

function EventDetail({ context, condition, ...props }: Props & { context?: GraphNode; condition?: GraphNode }) {
  return (
    <>
      {context &&
        sourceLink(
          props,
          m.ui_condition_branch_of({}, { locale: props.lang }),
          { sectionId: props.data.sectionId, nodeId: context.id },
          condition,
        )}
      <Notes {...props} />
    </>
  )
}

export function NodeDetailPanel(input: PanelProps) {
  const facts = nodeFacts(input.data, input.node, input.lang, { ...input, skipExplanation })
  const { model } = facts
  const props = { ...input, facts }
  function detail() {
    switch (model.semanticKind) {
      case 'choice-menu':
        return <ChoiceMenuDetail {...props} />
      case 'choice-option':
        return <ChoiceOptionDetail {...props} parent={model.parent} />
      case 'condition':
        return <ConditionDetail {...props} />
      case 'condition-branch':
        return <ConditionBranchDetail {...props} parent={model.parent} />
      case 'ending':
        return <EndingDetail {...props} />
      case 'event':
        return <EventDetail {...props} context={model.context} condition={model.condition} />
    }
  }
  return (
    <NodeDetailShell {...props} kind={model.semanticKind}>
      {detail()}
    </NodeDetailShell>
  )
}
