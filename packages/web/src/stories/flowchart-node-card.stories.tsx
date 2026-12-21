import type { Meta, StoryObj } from '@storybook/react-vite'
import { visibleBadge, visibleText } from '../visibility'
import { FlowchartNodeCard, type FlowchartNodeCardProps } from '../flowchart-node-card'
import { m, coreValue } from '../i18n'
import { jumpTargetTitle } from '../manifest'
import { cardSlots } from '../card-slots'
import { displayKinds } from '../presentation'
import { loadExamples, type Example } from './node-example-loader'
import { cardStoryExamples } from './node-examples'
import { storyLocale } from './story-locale'

export default { title: 'Guide/FlowchartNodeCard' } satisfies Meta

type State = Pick<FlowchartNodeCardProps, 'visited' | 'met' | 'planner' | 'focused'> & { savePoint?: boolean }
const states: State[] = [
  {},
  { visited: true },
  { met: true },
  { met: true, visited: true },
  { planner: 'path' },
  { planner: 'critical' },
  { planner: 'trap' },
  { focused: true },
]

function SampleCard({
  example,
  state,
  shield,
  compare,
}: {
  example: Example
  state: State
  shield: boolean
  compare: boolean
}) {
  const { node, data, lang, attribution } = example
  const locale = { locale: lang }
  const onJump = () => {}
  const hidden = m.ui_spoiler_hidden({}, { locale: lang })
  const slots = cardSlots(data, node, attribution, {
    title: visibleText(node, shield, hidden),
    save: Boolean(state.savePoint),
    ui: (key) => m[key]({}, locale),
    badge: (badge) => visibleBadge(badge, shield, hidden),
    event: (mark) => coreValue(lang, 'event.' + mark + '.label', mark),
    count: (count) => m.ui_event_count({ count }, locale),
    sectionTitle: (id) => jumpTargetTitle(id, lang),
  })
  return (
    <div className="grid gap-4 rounded-xl border border-border bg-[var(--bg-canvas)] p-4">
      <code className="text-xs text-muted-foreground">
        {node.id}
        {compare && ' · ' + (shield ? m.ui_spoiler_shield_on : m.ui_spoiler_shield_off)({}, locale)}{' '}
        {Object.values(state).length > 0 &&
          Object.entries(state)
            .map(([key, value]) => (value === true ? key : value))
            .join(' + ')}
      </code>
      <FlowchartNodeCard
        {...state}
        style={{ position: 'relative' }}
        lang={lang}
        onPrimary={onJump}
        slots={slots}
        kind={displayKinds(data).get(node.id)!}
        dateExit={node.dateRole === 'exit'}
        replay={node.returnsToReducedMenu || node.jumps.some((j) => j.kind === 'menuReturn')}
        onComment={onJump}
        onJump={onJump}
      />
    </div>
  )
}

function cards(name: keyof typeof cardStoryExamples): StoryObj {
  return {
    loaders: [
      async ({ globals }) => ({
        examples: await loadExamples(cardStoryExamples[name], storyLocale(globals)),
      }),
    ],
    render: (_, { loaded }) => (
      <div className="flex flex-wrap items-start gap-3">
        {(loaded.examples as Example[]).flatMap((example) => {
          const { node } = example
          const compare = Boolean(node.spoiler || node.routeBadges.some((badge) => badge.spoiler))
          const variants = name === 'States' ? states : [{ savePoint: name === 'SavePoints' }]
          return variants.flatMap((state, i) =>
            (compare ? [true, false] : [true]).map((shield) => (
              <SampleCard
                key={node.id + i + shield}
                example={example}
                state={state}
                shield={shield}
                compare={compare}
              />
            )),
          )
        })}
      </div>
    ),
  }
}

export const AllKinds = cards('AllKinds')
export const SavePoints = cards('SavePoints')
export const States = cards('States')
export const BadgesAndActions = cards('BadgesAndActions')
export const DateExit = cards('DateExit')
export const LongTitle = cards('LongTitle')
export const MisaeCards = cards('MisaeCards')
export const BranchSourceAndSkipped = cards('BranchSourceAndSkipped')
