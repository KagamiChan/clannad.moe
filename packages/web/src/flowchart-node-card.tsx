import type { SemanticNodeKind } from '@clannad/core/node-schema'
import type { CardKind, ReferenceCard } from './node-schema'
import { memo, type CSSProperties, type ReactNode } from 'react'
import { cva } from 'class-variance-authority'
import {
  Bookmark,
  Sparkles,
  RotateCcw,
  ArrowRight,
  ArrowUpRight,
  Award,
  BadgeCheck,
  Calendar,
  Check,
  ChevronRight,
  Circle,
  CornerDownRight,
  Diamond,
  Flag,
  GitBranch,
  KeyRound,
  MessageSquareText,
  Minus,
  Plus,
  Route,
} from 'lucide-react'
import type { GraphNode, RouteEffect } from '@clannad/core/types'
import { Badge, EndingSafeTagBadge, badgeVariants } from '@/components/ui/badge'
import { cn } from '@/lib/utils'
import { LightOrbMark } from './brand'
import { EventIcon } from './icons'
import { coreValue, kindLabel, localeSeparator, m, type Lang } from './i18n'
import { shortEventLabel, type CardSlots } from './card-slots'

type FlowchartNodeCardData = {
  node?: string
  layer?: number
  order?: number
  component?: number
  met?: boolean
}

export type FlowchartNodeCardProps = {
  slots: CardSlots
  kind: CardKind
  lang: Lang
  positiveEnding?: boolean
  replay?: boolean
  dateExit?: boolean
  visited?: boolean
  met?: boolean
  focused?: boolean
  expanded?: boolean
  tabIndex?: number
  focusSeq?: number
  planner?: 'path' | 'critical' | 'trap'
  onJump?: (target: NonNullable<GraphNode['conditionRef']>) => void
  onPrimary: () => void
  onComment?: () => void
  onMouseEnter?: () => void
  onMouseLeave?: () => void
  style?: CSSProperties
  data?: FlowchartNodeCardData
}

export const trapOutline = 'outline-2 outline-dashed outline-[#af5163] outline-offset-1'

const cornerPlacement = 'absolute -top-2.5 right-2'

export function KeyChoiceBadge({ lang, placement }: { lang: Lang; placement?: 'inline' | 'corner' }) {
  return (
    <Badge
      variant="plain"
      size="compact"
      icon="leading"
      className={cn('shrink-0 bg-[#1d6a49] text-white shadow-xs', placement === 'corner' && cornerPlacement)}
    >
      <KeyRound size={11} strokeWidth={2.2} aria-hidden="true" />
      {m.ui_plan_key_choice({}, { locale: lang })}
    </Badge>
  )
}

export function PathBadge({ lang, placement }: { lang: Lang; placement?: 'inline' | 'corner' }) {
  return (
    <Badge
      variant="leaf"
      size="compact"
      icon="leading"
      className={cn(
        'shrink-0 border-[#31745b] bg-[#eefaf3] text-[#1d5a3b] shadow-xs',
        placement === 'corner' && cornerPlacement,
      )}
    >
      <Route size={10} strokeWidth={2.2} aria-hidden="true" />
      {m.ui_plan_path({}, { locale: lang })}
    </Badge>
  )
}

const criticalSurface = 'border-[#1f6b4b] bg-[#eefaf3]'

const kindSurfaces = {
  event: 'border-slate-300 bg-slate-50 text-slate-700',
  orb: 'border-[#e6c373] [--strip:#e3a426] bg-[#fff8e5] text-[#754911]',
  option: 'border-[#d4e0ea] [--strip:#4a9a70] bg-white text-[var(--ink-primary)]',
  selection: 'border-[#b5d4ea] [--strip:#256aa8] bg-[#f4f9fe] text-[var(--ink-primary)]',
  condition: 'border-dashed border-[#ddb054] bg-[#fffcf2] text-[var(--ink-primary)]',
  condition_branch: 'border-[#e4d5b0] bg-[#fcfaf2] text-[#4d4026]',
  date: 'border-[#1c3d5c] bg-[linear-gradient(135deg,#28547d_0%,#1d3e5e_100%)] text-[#fcfdff]',
  quit: 'border-[#561f2e] [--strip:#eab062] bg-[linear-gradient(135deg,#7c3548_0%,#602535_100%)] text-[#fffafb]',
  jump: 'border-[#cabde2] [--strip:#7b5ea8] bg-[#f8f5fd]',
}

const nodeCardVariants = cva(
  'node absolute flex select-none w-[224px] cursor-pointer flex-col justify-center gap-[5px] overflow-visible rounded-[10px] border px-3 py-[9px] text-left leading-[1.38] shadow-[var(--shadow-card)] z-[1] transition-[transform,box-shadow,border-color,opacity] duration-150 ease-out hover:shadow-[var(--shadow-card-hover)] hover:z-[2]',
  {
    variants: {
      kind: {
        ...kindSurfaces,
        condition: [kindSurfaces.condition, 'border-[1.5px]'],
        condition_branch: [kindSurfaces.condition_branch, 'rounded-[11px] shadow-[0_1px_3px_rgba(77,64,38,0.06)]'],
        date: [kindSurfaces.date, 'rounded-[14px] px-3.5 shadow-[0_3px_10px_rgba(29,62,94,0.22)]'],
        quit: [kindSurfaces.quit, 'rounded-[11px] shadow-[0_3px_10px_rgba(96,37,53,0.22)]'],
      },
      dateExit: {
        true: 'hover:bg-[linear-gradient(135deg,#2e6190_0%,#224a70_100%)]',
        false: '',
      },
      visited: {
        true: 'border-[#66aa84] shadow-[inset_0_0_0_1px_rgba(43,122,82,0.14),var(--shadow-card)]',
        false: '',
      },
    },
    compoundVariants: [
      { kind: 'option', visited: true, class: 'bg-[#f3fbf6]' },
      { kind: 'selection', visited: true, class: 'bg-[#eff8f7]' },
      { kind: 'condition', visited: true, class: 'border-[#77ad88] bg-[#fafbf0]' },
      { kind: 'condition_branch', visited: true, class: 'border-[#77ad88] bg-[#f7faf0]' },
    ],
    defaultVariants: {
      kind: 'option',
      dateExit: false,
      visited: false,
    },
  },
)

const positiveSurface =
  'border-[#1b5245] [--strip:#f2c85b] bg-[linear-gradient(135deg,#256b5b_0%,#1b5245_100%)] text-[#fffef8]'

export function ReferenceIcon({ card }: { card: ReferenceCard }) {
  if (card.eventMark)
    return <EventIcon mark={card.eventMark} active size={13} className="shrink-0" aria-hidden="true" />
  if (card.replay && card.kind !== 'event') return <ReplayMark />
  return <NodeKindIcon {...card} />
}

export function CardKindPill({
  lang,
  kind,
  semanticKind,
  returnsToMenu,
  iconOnly,
  positiveEnding,
}: {
  lang: Lang
  kind: CardKind
  title: string
  returnsToMenu?: boolean
  semanticKind?: SemanticNodeKind
  iconOnly?: boolean
  positiveEnding?: boolean
}) {
  const positive = positiveEnding
  if (iconOnly) return <NodeKindIcon kind={kind} positiveEnding={positive} />
  return (
    <Badge
      variant="plain"
      size="compact"
      icon="leading"
      data-semantic-kind={semanticKind}
      data-card-kind={kind}
      className={cn(kindSurfaces[kind], positive && positiveSurface, 'shrink-0 [&>svg]:mt-0 [&>svg]:size-[13px]')}
    >
      <NodeKindIcon kind={kind} positiveEnding={positive} returnsToMenu={returnsToMenu} />
      {kindLabel(lang, kind, returnsToMenu)}
    </Badge>
  )
}

const KIND_ICON_COLOR: Partial<Record<CardKind, string>> = {
  selection: 'text-[#256aa8]',
  condition: 'text-[#c07f18]',
  condition_branch: 'text-[#b88930]',
  date: 'text-[#f3ca6b] mt-0',
  quit: 'text-[#f2be72]',
}

function NodeKindIcon({
  kind,
  positiveEnding,
  returnsToMenu,
}: {
  kind: CardKind
  positiveEnding?: boolean
  returnsToMenu?: boolean
}) {
  const props = {
    className: cn('mt-[3px] shrink-0', kind === 'event' ? 'text-slate-500' : 'opacity-90', KIND_ICON_COLOR[kind]),
    size: 13,
    strokeWidth: 2,
    'aria-hidden': true as const,
  }
  if (returnsToMenu) return <RotateCcw {...props} />
  switch (kind) {
    case 'option':
      return <ChevronRight {...props} strokeWidth={2.2} className="mt-[3px] shrink-0 text-[#307552]" />
    case 'jump':
      return <ArrowRight {...props} />
    case 'event':
      return <Sparkles {...props} />
    case 'orb':
      return <LightOrbMark size={16} className="mt-px" />
    case 'selection':
      return <GitBranch {...props} />
    case 'condition':
      return <Diamond {...props} />
    case 'condition_branch':
      return <CornerDownRight {...props} />
    case 'date':
      return <Calendar {...props} />
    case 'quit':
      return positiveEnding ? (
        <Award className="mt-[2px] shrink-0 text-[#f5cd64]" size={14} strokeWidth={2.1} aria-hidden="true" />
      ) : (
        <Flag {...props} />
      )
  }
}

export function SkipBadge({ lang, badge }: { lang: Lang; badge: NonNullable<GraphNode['skipBadge']> }) {
  return <RouteEffectBadge lang={lang} effect={badge === 'ui_untrigger' ? 'untrigger' : 'skipped'} />
}

export function RouteEffectBadge({
  lang,
  effect,
  label,
}: {
  lang: Lang
  effect: RouteEffect | 'skipped'
  label?: string
}) {
  const variant = effect === 'skipped' ? 'untrigger' : effect
  const Icon = { enter: Plus, exit: Minus, untrigger: Circle }[variant]
  const describe = { enter: m.ui_enter, exit: m.ui_exit, untrigger: m.ui_untrigger, skipped: m.ui_includes_skipped }[
    effect
  ]
  const description = describe({}, { locale: lang })
  return (
    <Badge
      variant={variant}
      icon="leading"
      size="compact"
      className="max-w-full wrap-anywhere whitespace-normal"
      title={label && label !== description ? description + localeSeparator(lang) + label : description}
    >
      <Icon size={variant === 'untrigger' ? 8 : 10} strokeWidth={variant === 'untrigger' ? 2.4 : 2.6} aria-hidden />
      <span>{label || description}</span>
    </Badge>
  )
}

const actionStyles = {
  save: 'save-point-pill border-amber-300 bg-amber-100 text-amber-900',
  source: 'node-source border-[#e5cd90] bg-[#fdf4db] text-[#7a5110] enabled:hover:bg-[#f9e8bc]',
  note: 'comment border-[#c2ddf4] bg-[#eaf4fc] text-[#1f5c96] enabled:hover:bg-[#dcecfb]',
  jump: 'node-jump border-violet-200 bg-violet-50 text-violet-900 enabled:hover:bg-violet-100',
}
const darkAction = 'border-[#fff8e0]/32 bg-white/15 text-[#fffaf0] enabled:hover:bg-white/25'

function CardPill({
  kind,
  dark,
  tabIndex,
  onClick,
  accessibleLabel,
  children,
}: {
  kind: keyof typeof actionStyles
  dark?: boolean
  tabIndex?: number
  onClick?: () => void
  accessibleLabel: string
  children: ReactNode
}) {
  const icon = kind === 'source' || kind === 'jump' ? 'trailing' : 'leading'
  const classes = cn(
    badgeVariants({ variant: 'plain', size: 'compact', icon }),
    'whitespace-normal',
    actionStyles[kind],
    dark && darkAction,
  )
  return onClick ? (
    <button type="button" tabIndex={tabIndex} className={classes} aria-label={accessibleLabel} onClick={onClick}>
      {children}
    </button>
  ) : (
    <span className={classes}>{children}</span>
  )
}

export function SavePointPill({ lang, label: slot }: { lang: Lang; label?: string }) {
  const label = slot ?? m.ui_save_pill({}, { locale: lang })
  return (
    <CardPill kind="save" accessibleLabel={label}>
      <Bookmark size={11} aria-hidden />
      {label}
    </CardPill>
  )
}

export function NotePill({
  tabIndex,
  lang,
  dark,
  onComment,
  label,
}: {
  label?: string
  tabIndex?: number
  lang: Lang
  dark?: boolean
  onComment?: () => void
}) {
  return (
    <CardPill
      tabIndex={tabIndex}
      kind="note"
      dark={dark}
      accessibleLabel={m.ui_open_comment({}, { locale: lang })}
      onClick={onComment}
    >
      <MessageSquareText size={11} strokeWidth={2} aria-hidden />
      <span>{label ?? m.ui_note_short({}, { locale: lang })}</span>
    </CardPill>
  )
}

type LinkPillProps = { tabIndex?: number; lang: Lang; label: string; onJump?: () => void }

function LinkPill({
  tabIndex,
  lang,
  label,
  onJump,
  kind,
  dark,
}: LinkPillProps & { kind: 'source' | 'jump'; dark?: boolean }) {
  return (
    <CardPill
      tabIndex={tabIndex}
      kind={kind}
      dark={dark}
      onClick={onJump}
      accessibleLabel={m.ui_jump_to_page({ target: label }, { locale: lang })}
    >
      <span>{label}</span>
      <ArrowUpRight size={11} strokeWidth={2.2} aria-hidden />
    </CardPill>
  )
}

export function SourcePill(props: LinkPillProps) {
  return <LinkPill {...props} kind="source" />
}

export function JumpPill(props: LinkPillProps & { dark?: boolean }) {
  return <LinkPill {...props} kind="jump" />
}

export function TrapBadge({ lang }: { lang: Lang }) {
  return (
    <Badge variant="trap" size="compact">
      {m.ui_plan_trap({}, { locale: lang })}
    </Badge>
  )
}

export function ReplayMark({ placement }: { placement?: 'inline' | 'title' }) {
  return <RotateCcw size={13} className={cn('shrink-0 text-violet-700', placement === 'title' && 'mt-1')} aria-hidden />
}

export function ProgressMark({ lang, dark }: { lang: Lang; dark?: boolean }) {
  return (
    <span
      className={cn(
        'node-met-mark inline-flex h-[17px] w-[17px] items-center justify-center rounded-full border',
        dark ? 'border-[#f2cc7b]/55 bg-[#f2cc7b]/22 text-[#fff7e2]' : 'border-[#dfb155] bg-[#fdf0cc] text-[#8a580e]',
      )}
      role="img"
      title={m.ui_progress_met({}, { locale: lang })}
      aria-label={m.ui_progress_met({}, { locale: lang })}
    >
      <BadgeCheck size={13} strokeWidth={2.3} aria-hidden="true" />
    </span>
  )
}

export function EventBadge({
  lang,
  mark,
  dark,
  full,
  compact,
}: {
  lang: Lang
  mark: string
  dark?: boolean
  full?: boolean
  compact?: { label: string; fullLabel: string }
}) {
  const label = compact?.fullLabel ?? coreValue(lang, 'event.' + mark + '.label', mark)
  return (
    <Badge
      variant="plain"
      size="compact"
      icon="leading"
      className={cn(
        'node-event rounded-md whitespace-normal',
        dark ? 'border-[#f2cc7b]/40 bg-[#f2cc7b]/18 text-[#fff6e0]' : 'border-[#e7d4a2] bg-[#fff9e8] text-[#634712]',
      )}
      title={label}
      aria-label={label}
      role="img"
    >
      <EventIcon mark={mark} active size={13} className="shrink-0" />
      <span>{compact ? compact.label : full ? label : shortEventLabel(label)}</span>
    </Badge>
  )
}

/**
 * The visual card for one flowchart node. Chart layout, zoom and navigation
 * decisions stay in `chart.tsx`; this component only renders the supplied
 * view model and calls back for interaction.
 */
export const FlowchartNodeCard = memo(function FlowchartNodeCard({
  slots: { title, badges, actions, endingKind },
  kind,
  lang,
  positiveEnding,
  dateExit = false,
  visited = false,
  met = false,
  focused = false,
  expanded,
  tabIndex,
  focusSeq,
  planner,
  replay,
  onJump,
  onPrimary,
  onComment,
  onMouseEnter,
  onMouseLeave,
  style,
  data,
}: FlowchartNodeCardProps) {
  const isDarkSurface = kind === 'date' || kind === 'quit'
  const isPositiveEnding = kind === 'quit' && (positiveEnding ?? endingKind !== 'bad')
  return (
    <div
      data-card-kind={kind}
      data-node={data?.node}
      data-planner-node={planner}
      data-layer={data?.layer}
      data-order={data?.order}
      data-component={data?.component}
      data-met={data?.met ? 'true' : undefined}
      onMouseEnter={onMouseEnter}
      onMouseLeave={onMouseLeave}
      onClick={(event) => {
        if ((event.target as Element).closest('button')) return
        onPrimary()
      }}
      className={cn(
        nodeCardVariants({
          kind,
          dateExit: kind === 'date' && dateExit,
          visited,
        }),
        isPositiveEnding && [positiveSurface, 'shadow-[0_3px_12px_rgba(27,82,69,0.24)]'],
        kind,
        dateExit && 'date-exit',
        focused && 'focused opacity-100!',
        planner === 'critical' && [criticalSurface, 'ring-2 ring-[#257a55]/40'],
        planner === 'path' && 'outline-2 outline-dotted outline-[#31745b] outline-offset-1',
        planner === 'trap' && trapOutline,
        visited && 'visited',
        met && 'met',
      )}
      style={style}
    >
      {focused && <span key={focusSeq} className="arrival motion-reduce:hidden" aria-hidden="true" />}
      <button
        type="button"
        className="node-main flex w-full cursor-pointer flex-col justify-center gap-[5px] border-0 bg-transparent p-0 text-left text-inherit hover:bg-transparent focus-visible:rounded-[6px] focus-visible:outline-[2.5px] focus-visible:outline-offset-2 focus-visible:outline-[var(--focus-ring)] focus-visible:shadow-[0_0_0_2px_var(--focus-halo)]"
        tabIndex={tabIndex}
        aria-current={focused ? 'true' : undefined}
        aria-expanded={expanded}
        onClick={onPrimary}
      >
        <span className={cn('flex w-full gap-1.5', kind === 'date' ? 'items-center' : 'items-start')}>
          {replay ? (
            <ReplayMark placement="title" />
          ) : (
            <CardKindPill iconOnly lang={lang} kind={kind} title={title} positiveEnding={isPositiveEnding} />
          )}
          <strong
            className={cn(
              'flex-1 text-[14px] leading-[1.38] tracking-[-0.005em] wrap-anywhere',
              kind === 'condition_branch' ? 'font-medium' : 'font-semibold',
            )}
          >
            {title}
          </strong>
          {dateExit && (
            <span className="ml-auto inline-flex shrink-0 items-center self-center text-[#f3ca6b]" aria-hidden="true">
              <ArrowRight size={14} strokeWidth={2.2} />
            </span>
          )}
          {(met || visited) && (
            <span className="ml-auto mt-px inline-flex shrink-0 items-center gap-1 self-start">
              {met && <ProgressMark lang={lang} dark={isDarkSurface} />}
              {visited && (
                <span
                  className={cn(
                    'inline-flex shrink-0 items-center',
                    isDarkSurface ? 'text-[#b7e8cb]' : 'text-[#2b7a52]',
                  )}
                  role="img"
                  title={m.ui_visited({}, { locale: lang })}
                  aria-label={m.ui_visited({}, { locale: lang })}
                >
                  <Check size={13} strokeWidth={2.5} />
                </span>
              )}
            </span>
          )}
        </span>
        {planner === 'critical' && <KeyChoiceBadge lang={lang} placement="corner" />}
        {planner === 'path' && <PathBadge lang={lang} placement="corner" />}
        {planner === 'trap' && <span className="sr-only">{m.ui_plan_trap({}, { locale: lang })}</span>}
        {badges.length > 0 && (
          <span className="node-badges flex flex-wrap gap-1">
            {badges.map((badge, index) => {
              if (badge.kind === 'event')
                return <EventBadge key={index} mark={badge.mark} compact={badge} lang={lang} dark={isDarkSurface} />
              if (badge.kind === 'count')
                return (
                  <Badge
                    variant="plain"
                    size="compact"
                    key={index}
                    className="event-count rounded-md border-[#e7d4a2] bg-[#fff9e8] px-1.5 text-[#634712]"
                  >
                    {badge.label}
                  </Badge>
                )
              if (badge.kind === 'safeTag')
                return (
                  <EndingSafeTagBadge key={index} dark={isDarkSurface}>
                    {badge.label}
                  </EndingSafeTagBadge>
                )
              return (
                <RouteEffectBadge
                  key={index}
                  lang={lang}
                  effect={badge.skipped ? 'skipped' : badge.kind}
                  label={badge.label}
                />
              )
            })}
          </span>
        )}
      </button>
      {actions.length > 0 && (
        <span className="node-actions mt-px flex flex-wrap gap-[5px]">
          {actions.map((action, index) => {
            const props = { tabIndex, lang, label: action.label }
            switch (action.kind) {
              case 'save':
                return <SavePointPill key={index} lang={lang} label={action.label} />
              case 'note':
                return <NotePill key={index} {...props} dark={isDarkSurface} onComment={onComment} />
              case 'source':
                return <SourcePill key={index} {...props} onJump={() => onJump?.(action.ref)} />
              case 'jump':
                return <JumpPill key={index} {...props} dark={isDarkSurface} onJump={() => onJump?.(action.target)} />
            }
          })}
        </span>
      )}
    </div>
  )
})
