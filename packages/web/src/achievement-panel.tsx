import { useMemo } from 'react'
import { Alert } from '@/components/ui/alert'
import { Badge } from '@/components/ui/badge'
import { Button } from '@/components/ui/button'
import { Card } from '@/components/ui/card'
import { Progress } from '@/components/ui/progress'
import { Check, Trophy } from 'lucide-react'
import { cn } from '@/lib/utils'
import { m, routeLabel } from './i18n'
import { ReferenceLink } from './comment-body'
import { FUKO_ENDINGS } from '@clannad/core/save'
import { linkClass, pivotClass, type PlannerControls, type PlannerTabProps } from './companion-model'
import { routeOf, targetRow } from './planner-shared'
import {
  STEAM_ACHIEVEMENTS,
  achievementKey,
  otherAchievementsProgress,
  presentAchievement,
  unlockedAchievementCount,
  type SteamAchievement,
} from './steam-achievements'

type AchievementProps = { model: PlannerTabProps['model']; item: SteamAchievement }

function achievementProgress(item: SteamAchievement, model: AchievementProps['model']) {
  if (item.kind === 'orbs') return [Math.min(model.orbCount, item.requiredOrbs), item.requiredOrbs]
  if (item.kind === 'all-achievements')
    return [otherAchievementsProgress(model.progress), STEAM_ACHIEVEMENTS.length - 1]
}

function AchievementMeter({ value, max, label }: { value: number; max: number; label: string }) {
  return (
    <div className="flex items-center gap-2 text-xs font-semibold tabular-nums">
      <Trophy size={15} aria-hidden="true" className="shrink-0 text-[#946617]" />
      <Progress tone="gold" value={value} max={max} aria-label={label} />
      <span className="shrink-0 whitespace-nowrap">
        {value}/{max}
      </span>
    </div>
  )
}

export function filterAchievements(
  model: Pick<AchievementProps['model'], 'progress' | 'lang' | 'displayTitle' | 'domain'>,
  query: string,
  incomplete: boolean,
  remaining = false,
) {
  const { progress, lang, displayTitle, domain } = model
  const items = STEAM_ACHIEVEMENTS.map((item) => ({ item, ...presentAchievement(item, lang, progress) }))
  const needle = query.trim().toLocaleLowerCase(lang)
  return items.filter(({ item, unlocked, title, description }) => {
    if (remaining && item.kind === 'all-achievements') return false
    if ((remaining || incomplete) && unlocked) return false
    const labels = [title, description, item.id]
    if (item.kind === 'target')
      labels.push(displayTitle(item.targetId), routeLabel(lang, routeOf(domain!, item.targetId)))
    return labels.some((label) => label.toLocaleLowerCase(lang).includes(needle))
  })
}

export function AchievementList({
  model,
  query = '',
  incomplete = false,
  remaining = false,
}: {
  model: AchievementProps['model']
  query?: string
  incomplete?: boolean
  remaining?: boolean
}) {
  const { progress, lang, choose } = model
  const locale = { locale: lang }
  const visible = filterAchievements(model, query, incomplete, remaining)
  return (
    <div className="grid gap-1.5">
      {!remaining && (
        <>
          <AchievementMeter
            value={unlockedAchievementCount(progress)}
            max={STEAM_ACHIEVEMENTS.length}
            label={m.ui_steam({}, locale)}
          />
          {!visible.length && <p>{m.ui_plan_no_results({}, locale)}</p>}
        </>
      )}
      {visible.map(({ item, unlocked, title, description }) => {
        const meter = achievementProgress(item, model)
        return (
          <button
            type="button"
            key={item.id}
            className={targetRow}
            data-pick-target={item.id}
            onClick={() => choose(item.id)}
          >
            <Trophy size={16} aria-hidden="true" className="shrink-0 text-[#946617]" />
            <span className="min-w-0 flex-1 wrap-anywhere">
              <strong className="block text-sm">{title}</strong>
              <span className="block text-xs text-[var(--ink-muted)]">{description}</span>
            </span>
            {unlocked ? (
              <Badge variant="leaf" aria-label={m.ui_plan_collected({}, locale)}>
                <Check size={13} aria-hidden="true" />
              </Badge>
            ) : (
              meter && <Badge className="tabular-nums">{meter.join('/')}</Badge>
            )}
          </button>
        )
      })}
    </div>
  )
}

export function AchievementSummary({ model, item }: AchievementProps) {
  const { plannerTargets } = model.domain!
  const { lang, progress, displayTitle, browse, onToggle } = model
  const locale = { locale: lang }
  const { unlocked, title, description } = presentAchievement(item, lang, progress)
  const shared = item.kind === 'target' && FUKO_ENDINGS.has(item.targetId)
  const context =
    item.kind === 'target' &&
    (shared
      ? m.ui_steam_fuko({}, locale)
      : plannerTargets.some((target) => target.id === item.targetId && target.kind === 'achievement' && target.routes)
        ? m.ui_steam_jet({}, locale)
        : displayTitle(item.targetId))
  const manual = progress.includes(achievementKey(item.id))
  const canToggle =
    item.kind === 'target'
      ? !(shared && progress.some((key) => FUKO_ENDINGS.has(key)))
      : item.kind === 'prologue' || (item.kind === 'orbs' && (manual || !unlocked))
  return (
    <div className="space-y-1" data-achievement-summary>
      <div className="flex items-center justify-between gap-1">
        <Badge icon="leading" variant="gold">
          <Trophy size={13} aria-hidden="true" />
          {m.ui_steam({}, locale)}
        </Badge>
        <Button
          type="button"
          data-change-target
          variant="ghost"
          size="sm"
          className="h-7 px-2 text-xs"
          onClick={() => browse()}
        >
          {m.ui_companion_change_target({}, locale)}
        </Button>
      </div>
      <strong className="block text-sm">{title}</strong>
      <div className="text-xs">{description}</div>
      {context && <div className="text-xs text-[var(--ink-muted)]">{context}</div>}
      {canToggle && (
        <button
          type="button"
          data-plan-completion
          aria-pressed={unlocked}
          className={cn(linkClass, 'text-xs')}
          onClick={() => onToggle(item.id)}
        >
          {(unlocked ? m.ui_plan_undo_done : m.ui_plan_mark_done)({}, locale)}
        </button>
      )}
    </div>
  )
}

export function AchievementOverviewView({
  model,
  item,
  school,
}: AchievementProps & { school: PlannerControls['history']['school'] }) {
  const { nextOrbs, pathPlanner } = model.domain!
  const { lang, progress, displayTitle, choose } = model
  const locale = { locale: lang }
  const { unlocked, title } = presentAchievement(item, lang, progress)
  const meter = achievementProgress(item, model)
  const orbs = useMemo(
    () => (item.kind === 'orbs' && !unlocked ? nextOrbs(progress, school) : []),
    [item.kind, unlocked, nextOrbs, progress, school],
  )
  return (
    <>
      <Card variant="muted" className="p-2.5">
        <AchievementSummary model={model} item={item} />
      </Card>
      <Alert live="polite" variant={unlocked ? 'success' : 'info'} className="space-y-2 text-xs">
        <strong>{(unlocked ? m.ui_plan_collected : m.ui_plan_incomplete)({}, locale)}</strong>
        {meter && <AchievementMeter value={meter[0]} max={meter[1]} label={title} />}
        {item.kind === 'prologue' && <div>{m.ui_steam_prologue({}, locale)}</div>}
        {item.kind === 'all-achievements' && <div>{m.ui_steam_meta({}, locale)}</div>}
      </Alert>
      {item.kind === 'prologue' && (
        <ReferenceLink
          lang={lang}
          reference={{ kind: 'node', sectionId: pathPlanner.sectionOf(item.nodeId), nodeId: item.nodeId }}
        >
          {displayTitle(item.nodeId)}
        </ReferenceLink>
      )}
      {item.kind === 'all-achievements' && <AchievementList model={model} remaining />}
      {orbs.map((orb) => (
        <button
          type="button"
          key={orb.id}
          data-plan-pivot={orb.id}
          className={targetRow}
          onClick={() => choose(orb.id)}
        >
          <span className="text-sm">{displayTitle(orb.id)}</span>
          <span className={pivotClass}>
            {(orb.kind === 'orb' ? m.ui_companion_get_orb : m.ui_plan_action)({}, locale)} →
          </span>
        </button>
      ))}
    </>
  )
}
