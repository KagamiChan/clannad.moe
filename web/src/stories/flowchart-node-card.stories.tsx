import type { Meta, StoryObj } from '@storybook/react-vite'
import { maskedBadgeLabel } from '../ending-meta'
import { FlowchartNodeCard, type FlowchartNodeCardProps } from '../flowchart-node-card'
import { m } from '../i18n'
import { jumpTargetTitle } from '../manifest'
import { hasRemainingCommentBody } from '../option-events'
import { displayKinds } from '../presentation'
import { showAdditionalSkipBadge } from '../types'
import { loadExamples, type Example } from './node-example-loader'
import { cardStoryExamples } from './node-examples'
import { storyLocale } from './story-locale'

export default { title: 'Guide/FlowchartNodeCard' } satisfies Meta

type State = Pick<FlowchartNodeCardProps, 'savePoint' | 'visited' | 'met' | 'planner' | 'focused'>
const states: State[] = [
  {}, { visited: true }, { met: true }, { met: true, visited: true },
  { planner: 'path' }, { planner: 'critical' }, { planner: 'trap' }, { focused: true },
]

function SampleCard({ example, state }: { example: Example; state: State }) {
  const { node, data, lang, attribution, nodeIndex } = example
  const locale = { locale: lang }
  const source = node.conditionRef
  const onJump = () => {}
  return (
    <div className="grid gap-4 rounded-xl border border-border bg-[var(--bg-canvas)] p-4">
      <code className="text-xs text-muted-foreground">{node.id} {Object.values(state).length > 0 &&
        Object.entries(state).map(([key, value]) => value === true ? key : value).join(' + ')}</code>
      <FlowchartNodeCard {...state} style={{ position: 'relative' }} lang={lang} onPrimary={onJump}
        title={node.text} kind={displayKinds(data).get(node.id)!}
        dateExit={node.dateRole === 'exit'} replay={node.returnsToReducedMenu || node.jumps.some(j => j.kind === 'menuReturn')}
        badges={node.routeBadges.map(badge => ({
          ...badge, label: maskedBadgeLabel(badge.key, true, m.ui_spoiler_hidden_character({}, locale)) ?? badge.label,
        }))} includesSkipped={showAdditionalSkipBadge(node)}
        events={attribution.eventMarksByNode.get(node.id)}
        hasComment={hasRemainingCommentBody(node, attribution.pathGroupsByParent.get(node.id) ?? [])}
        onComment={onJump}
        sourceLink={source && {
          label: m.ui_condition_source_short({}, locale) +
            (source.sectionId === data.sectionId ? '' : ' · ' + jumpTargetTitle(source.sectionId, lang)),
          onJump,
        }}
        jumps={[...(node.returnsToReducedMenu ? [{ label: m.ui_reduced_return({}, locale), onJump }] : []), ...node.jumps.map(({ kind, target }) => ({
          label: kind === 'menuReturn' ? m.ui_chapter_return({}, locale)
            : kind === 'retry' ? nodeIndex.get(target.nodeId)!.text : jumpTargetTitle(target.sectionId, lang),
          onJump,
        }))]} />
    </div>
  )
}

function cards(name: keyof typeof cardStoryExamples): StoryObj {
  return {
    loaders: [async ({ globals }) => ({
      examples: await loadExamples(cardStoryExamples[name], storyLocale(globals)),
    })],
    render: (_, { loaded }) => (
      <div className="flex flex-wrap items-start gap-3">
        {(loaded.examples as Example[]).flatMap(example => (name === 'States' ? states : [{ savePoint: name === 'SavePoints' }]).map((state, i) =>
          <SampleCard key={example.node.id + i} example={example} state={state} />))}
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
