import { cardKinds } from './node-schema'
import { Button } from '@/components/ui/button'
import { Card } from '@/components/ui/card'
import { Separator } from '@/components/ui/separator'
import { Tabs, TabsContent, TabsList, TabsTrigger } from '@/components/ui/tabs'
import { useAtomValue } from 'jotai'
import { SiteFooter } from './SiteShell'
import { guidePanelAtom } from './state'
import { Link } from '@tanstack/react-router'
import { useState, type ReactNode } from 'react'
import {
  EventBadge,
  FlowchartNodeCard,
  JumpPill,
  KeyChoiceBadge,
  NotePill,
  SavePointPill,
  ProgressMark,
  ReplayMark,
  RouteEffectBadge,
  SourcePill,
  TrapBadge,
} from './flowchart-node-card'
import { Dialog, DialogTrigger, DialogContent, DialogHeader, DialogTitle } from '@/components/ui/dialog'
import { EventIcon } from './icons'
import { coreValue, LANG_KEY, m, type Lang } from './i18n'
import { manifest, sectionLink } from './manifest'

const preview = {
  style: { position: 'relative', width: '100%', cursor: 'default', userSelect: 'text' },
  onPrimary: () => {},
} as const

const emptySlots = { hasIcon: true as const, actions: [], badges: [] }

function CardExample({ lang }: { lang: Lang }) {
  const fullLabel = coreValue(lang, 'event.Basketball.label', 'Basketball')
  const locale = { locale: lang }
  return (
    <div className="grid items-center gap-6 sm:grid-cols-2 sm:gap-8">
      <div inert className="chart-canvas-bg rounded-2xl border border-[var(--border-soft)] px-3 py-7 sm:py-10">
        <div className="mx-auto max-w-[224px]">
          <FlowchartNodeCard
            {...preview}
            lang={lang}
            kind="selection"
            slots={{
              ...emptySlots,
              title: m.ui_anatomy_sample_branch({}, locale),
              actions: [{ kind: 'note', label: m.ui_note_short({}, locale) }],
              badges: [{ kind: 'event', mark: 'Basketball', fullLabel, label: fullLabel.split(' / ')[0] }],
            }}
          />
        </div>
        <svg className="h-11 w-full" viewBox="0 0 300 44" preserveAspectRatio="none" aria-hidden>
          <path
            d="M150 0V20 M72 40V26Q72 20 78 20H222Q228 20 228 26V40"
            fill="none"
            stroke="var(--ink-muted)"
            strokeWidth="1.5"
          />
          <path d="M68 37h8l-4 7z M224 37h8l-4 7z" fill="var(--ink-muted)" />
        </svg>
        <div className="grid grid-cols-2 gap-3">
          {[m.ui_anatomy_sample_opt1, m.ui_anatomy_sample_opt2].map((option, index) => (
            <FlowchartNodeCard
              {...preview}
              key={option({}, locale)}
              lang={lang}
              kind="option"
              slots={{
                ...emptySlots,
                title: option({}, locale),
                badges: index === 1 ? [{ kind: 'enter', label: m.ui_anatomy_sample_badge({}, locale) }] : [],
              }}
            />
          ))}
        </div>
      </div>
      <ol className="grid gap-5 text-sm leading-relaxed text-[var(--ink-secondary)]">
        {[m.ui_anatomy_header, m.ui_anatomy_call_badge, m.ui_anatomy_drawer].map((line, index) => (
          <li key={index} className="flex gap-3">
            <span className="text-xl leading-6 text-[var(--accent-sky-deep)]">{'①②③'[index]}</span>
            {line({}, locale)}
          </li>
        ))}
      </ol>
    </div>
  )
}

function CardTypes({ lang }: { lang: Lang }) {
  const locale = { locale: lang }
  const types = [
    ['date', m.ui_kinds_date, m.ui_guide_node_date],
    [cardKinds['choice-menu'], m.ui_detail_menu, m.ui_guide_node_selection],
    [cardKinds['choice-option'], m.ui_kinds_option, m.ui_guide_node_option],
    [cardKinds.event, m.ui_kinds_event, m.ui_guide_node_event],
    ['orb', m.ui_kinds_orb, m.ui_guide_node_orb],
    [cardKinds.condition, m.ui_detail_condition, m.ui_guide_node_condition],
    [cardKinds['condition-branch'], m.ui_condition_branch_of, m.ui_prior_desc],
    ['jump', m.ui_kinds_jump, m.ui_jump_desc],
    [cardKinds.ending, m.ui_positive_ending, m.ui_positive_desc, true],
    [cardKinds.ending, m.ui_guide_negative, m.ui_guide_node_quit, false],
  ] as const
  return (
    <dl className="grid gap-x-6 gap-y-3 sm:grid-cols-2">
      {types.map(([kind, name, description, positiveEnding]) => (
        <div key={name({}, locale)} className="min-w-0">
          <dt>
            <span className="sr-only">{name({}, locale)}</span>
            <div inert>
              <FlowchartNodeCard
                {...preview}
                lang={lang}
                kind={kind}
                slots={{ ...emptySlots, title: name({}, locale) }}
                positiveEnding={positiveEnding}
              />
            </div>
          </dt>
          <dd className="mt-1 px-1 text-[13px] leading-5 text-muted-foreground">{description({}, locale)}</dd>
        </div>
      ))}
    </dl>
  )
}

function BadgeGroup({ title, rows }: { title: string; rows: [ReactNode, string][] }) {
  return (
    <section>
      <h3 className="mb-3 text-sm font-semibold text-[var(--accent-sky-deep)]">{title}</h3>
      <dl className="grid grid-cols-[minmax(5.5rem,max-content)_1fr] items-center gap-x-3 gap-y-1.5 text-[13px] leading-snug">
        {rows.map(([sample, description]) => (
          <div key={description} className="contents">
            <dt className="flex min-h-6 max-w-[8rem] items-center justify-start">{sample}</dt>
            <dd className="text-[var(--ink-secondary)]">{description}</dd>
          </div>
        ))}
      </dl>
    </section>
  )
}

function BadgeLegend({ lang }: { lang: Lang }) {
  const locale = { locale: lang }
  return (
    <div className="grid gap-4">
      <div className="grid gap-6 sm:grid-cols-2">
        <BadgeGroup
          title={m.ui_guide_routes_title({}, locale)}
          rows={[
            [<RouteEffectBadge lang={lang} effect="enter" />, m.ui_badge_enter_desc({}, locale)],
            [<RouteEffectBadge lang={lang} effect="exit" />, m.ui_badge_exit_desc({}, locale)],
            [<KeyChoiceBadge lang={lang} />, m.ui_key_choice_desc({}, locale)],
            [<TrapBadge lang={lang} />, m.ui_avoid_desc({}, locale)],
            [<RouteEffectBadge lang={lang} effect="untrigger" />, m.ui_badge_untrigger_desc({}, locale)],
            [<RouteEffectBadge lang={lang} effect="skipped" />, m.ui_skipped_desc({}, locale)],
          ]}
        />
        <BadgeGroup
          title={m.ui_guide_status_title({}, locale)}
          rows={[
            [<SourcePill lang={lang} label={m.ui_condition_source_short({}, locale)} />, m.ui_source_desc({}, locale)],
            [<JumpPill lang={lang} label={m.ui_kinds_jump({}, locale)} />, m.ui_jump_desc({}, locale)],
            [<SavePointPill lang={lang} />, m.ui_save_description({}, locale)],
            [<NotePill lang={lang} />, m.ui_guide_note_desc({}, locale)],
            [<EventBadge lang={lang} mark="Basketball" />, m.ui_guide_event_pill_desc({}, locale)],
            [<ProgressMark lang={lang} />, m.ui_progress_met({}, locale)],
            [<ReplayMark />, m.ui_chapter_return({}, locale)],
          ]}
        />
      </div>
      <Separator />
      <section>
        <h3 className="mb-3 text-sm font-semibold text-[var(--accent-sky-deep)]">
          {m.ui_guide_events_title({}, locale)}
        </h3>
        <ul className="event-legend grid gap-2 text-[13px] leading-snug sm:grid-cols-2">
          {manifest.assets?.eventMarks?.map((mark) => (
            <li
              key={mark}
              className="flex items-center gap-2.5 rounded-lg border border-[var(--border-soft)] bg-[var(--bg-sidebar)] px-3 py-1.5"
            >
              <EventIcon mark={mark} active size={18} className="shrink-0" />
              {coreValue(lang, 'event.' + mark + '.legendLabel', mark)}
            </li>
          ))}
        </ul>
      </section>
    </div>
  )
}

function IntroCard({ title, children }: { title: string; children: ReactNode }) {
  return (
    <Card className="p-4 text-[var(--ink-secondary)] sm:p-6">
      <h2 className="mb-3 text-lg font-semibold text-[var(--ink-primary)]">{title}</h2>
      {children}
    </Card>
  )
}

export function GuideIntro({ lang }: { lang: Lang }) {
  const locale = { locale: lang }
  const panel = useAtomValue(guidePanelAtom)
  return (
    <article className="guide-intro relative min-h-0 flex-1 overflow-auto bg-[var(--bg-page)] text-sm leading-relaxed text-[var(--ink-secondary)]">
      <div className="mx-auto grid max-w-4xl gap-4 px-3 py-4 sm:gap-5 sm:px-8 sm:py-6">
        <IntroCard title={m.ui_intro_flow({}, locale)}>
          <p>{m.ui_intro_routes({}, locale)}</p>
          <p className="mt-2">{m.ui_intro_orbs({}, locale)}</p>
        </IntroCard>
        <IntroCard title={m.ui_guide_example({}, locale)}>
          <p className="mb-4">{m.ui_quick_menu({}, locale)}</p>
          <p className="mb-4">{m.ui_quick_shield({}, locale)}</p>
          <CardExample lang={lang} />
        </IntroCard>
        <IntroCard title={m.ui_guide_nodes_title({}, locale)}>
          <CardTypes lang={lang} />
        </IntroCard>
        <IntroCard title={m.ui_guide_badges_title({}, locale)}>
          <BadgeLegend lang={lang} />
        </IntroCard>
        <IntroCard title={m.ui_companion_title({}, locale)}>
          <p>{m.ui_quick_plan({}, locale)}</p>
          <p className="mt-2">{m.ui_quick_save({}, locale)}</p>
        </IntroCard>
        <Button
          asChild
          variant="default"
          className="min-h-10 h-auto max-w-full justify-self-start px-4 text-center font-semibold whitespace-normal"
        >
          <Link {...sectionLink('public/apr-14', lang)}>{m.ui_intro_start({}, locale)} →</Link>
        </Button>
      </div>
      {panel !== 'menu' && <SiteFooter lang={lang} variant="default" className="mt-8 guide-wide:hidden" />}
    </article>
  )
}

export function GuideDialog({
  children,
  open,
  onOpenChange,
  lang,
}: {
  children: React.ReactElement
  open: boolean
  onOpenChange: (open: boolean) => void
  lang: Lang
}) {
  const locale = { locale: lang }
  const [active, setActive] = useState('0')
  const tabs = [
    [m.ui_guide_example, CardExample],
    [m.ui_guide_nodes_title, CardTypes],
    [m.ui_guide_badges_title, BadgeLegend],
  ] as const
  return (
    <Dialog open={open} onOpenChange={onOpenChange}>
      <DialogTrigger asChild>{children}</DialogTrigger>
      <DialogContent
        className="guide-dialog w-[min(780px,calc(100vw-2rem))]"
        aria-describedby={undefined}
        closeLabel={m.ui_guide_overlay_close({}, locale)}
      >
        <DialogHeader>
          <DialogTitle>{m.ui_manual_title({}, locale)}</DialogTitle>
        </DialogHeader>
        <Tabs value={active} onValueChange={setActive} className="min-h-0">
          <TabsList aria-label={m.ui_manual_title({}, locale)} className="mx-4 mt-3">
            {tabs.map(([label], index) => (
              <TabsTrigger key={index} value={String(index)} className="px-1 py-2 text-xs sm:text-sm">
                {label({}, locale)}
              </TabsTrigger>
            ))}
          </TabsList>
          {tabs.map(([, Panel], index) => (
            <TabsContent
              key={index}
              value={String(index)}
              className="h-[min(476px,65dvh)] min-h-0 overflow-auto overscroll-contain p-4 sm:px-6"
            >
              <div className="grid min-h-full content-center">
                <Panel lang={lang} />
              </div>
            </TabsContent>
          ))}
        </Tabs>
        <Separator />
        <Link
          to="/$lang/guide/intro"
          params={{ lang: LANG_KEY[lang] }}
          onClick={() => onOpenChange(false)}
          className="px-5 py-3 text-center text-sm font-semibold text-[var(--accent-sky-deep)] hover:underline"
        >
          {m.ui_intro_link({}, locale)}
        </Link>
      </DialogContent>
    </Dialog>
  )
}
