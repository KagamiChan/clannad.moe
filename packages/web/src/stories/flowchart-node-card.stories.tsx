import type { Meta, StoryObj } from '@storybook/react-vite'
import { FlowchartNodeCard, type FlowchartNodeCardProps } from '../flowchart-node-card'
import { m, coreValue } from '../i18n'
import { jumpTargetTitle } from '../manifest'
import { cardSlots, type SaveBadge } from '../card-slots'
import { isReplay } from '../node-schema'
import { displayKinds } from '../presentation'
import { loadExamples, type Example } from './node-example-loader'
import { cardStoryExamples } from './node-examples'
import { storyLocale } from './story-locale'

export default { title: 'Guide/FlowchartNodeCard' } satisfies Meta

type State = Pick<FlowchartNodeCardProps, 'visited' | 'met' | 'planner' | 'focused'> & {
  savePoint?: SaveBadge
}
const states: State[] = [
  {},
  { visited: true },
  { met: true },
  { met: true, visited: true },
  { planner: 'path' },
  { planner: 'critical' },
  { planner: 'free' },
  { planner: 'trap' },
  { focused: true },
]

function SampleCard({ example, state }: { example: Example; state: State }) {
  const { node, data, lang, attribution } = example
  const locale = { locale: lang }
  const onJump = () => {}
  const slots = cardSlots(data, node, attribution, {
    save: state.savePoint,
    steamMenus: example.steamMenus,
    ui: (key) => m[key]({}, locale),
    event: (mark) => coreValue(lang, 'event.' + mark + '.label', mark),
    count: (count) => m.ui_event_count({ count }, locale),
    sectionTitle: (id) => jumpTargetTitle(id, lang),
    lang,
  })
  return (
    <div className="grid gap-4 rounded-xl border border-border bg-[var(--bg-canvas)] p-4">
      <code className="text-xs text-muted-foreground">
        {node.id}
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
        replay={isReplay(node)}
        onComment={onJump}
        onJump={onJump}
      />
    </div>
  )
}

const plannerStates: State[] = [{ planner: 'path' }, { planner: 'critical' }, { planner: 'free' }, { planner: 'trap' }]

function cards(name: keyof typeof cardStoryExamples, variantsOverride?: State[]): StoryObj {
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
          const variants = variantsOverride ?? (name === 'States' ? states : [{}])
          return variants.map((state, i) => <SampleCard key={node.id + i} example={example} state={state} />)
        })}
      </div>
    ),
  }
}

export const AllKinds = cards('AllKinds')
export const SavePoints = cards('SavePoints', [{ savePoint: 'save' }])
export const ReturnCheckpoint = cards('ReturnCheckpoint', [{ savePoint: 'return' }])
export const States = cards('States')
export const PlannerStates = cards('States', plannerStates)
export const BadgesAndActions = cards('BadgesAndActions')
export const DateExit = cards('DateExit')
export const LongTitle = cards('LongTitle')
export const MisaeCards = cards('MisaeCards')
export const BranchSourceAndSkipped = cards('BranchSourceAndSkipped')
