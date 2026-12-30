import { resolveSavePointForMenu } from '../save-points'
import { loadPlannerDomain, type PlannerDomain } from '../planner-domain'
import type { Meta, StoryObj } from '@storybook/react-vite'
import { RouterContextProvider } from '@tanstack/react-router'
import { plannerState } from '../node-schema'
import { displayKinds } from '../presentation'
import { NodeDetailPanel } from '../node-detail-panel'
import { loadExamples, storyRouter, type Example } from './node-example-loader'
import { detailStoryExamples, saveMenus } from './node-examples'
import { storyLocale } from './story-locale'

export default {
  title: 'Guide/NodeDetailPanel',
  component: NodeDetailPanel,
  parameters: { controls: { disable: true } },
} satisfies Meta<typeof NodeDetailPanel>

function gallery(kind: keyof typeof detailStoryExamples, ids = detailStoryExamples[kind], target?: string): StoryObj {
  return {
    loaders: [
      async ({ globals }) => {
        const [panels, domain] = await Promise.all([loadExamples(ids, storyLocale(globals)), loadPlannerDomain()])
        return { panels, domain, plan: target ? domain.buildActivePlan(target, [], {}, false) : undefined }
      },
    ],
    render: (_, { loaded }) => (
      <RouterContextProvider router={storyRouter}>
        <div className="flex flex-wrap items-start gap-5">
          {(loaded.panels as Example[]).map((props) => {
            const { node, lang } = props
            return (
              <section key={node.id} className="w-[min(372px,100%)]">
                <h3 className="mb-2 text-sm font-semibold">{node.id}</h3>
                <div className="drawer rounded-xl border border-border bg-white p-5">
                  <NodeDetailPanel
                    {...props}
                    navigateNode={() => {}}
                    jumpToNode={() => {}}
                    savePoint={resolveSavePointForMenu(
                      (loaded.domain as PlannerDomain).savePointsForGuide(
                        new Set(),
                        props.nodeIndex,
                        lang,
                        loaded.plan && { plan: loaded.plan, full: true, replay: false },
                      ),
                      node.id,
                    )}
                    planner={plannerState(displayKinds(props.data).get(node.id)!, node.id, loaded.plan?.overlay)}
                    plan={loaded.plan}
                  />
                </div>
              </section>
            )
          })}
        </div>
      </RouterContextProvider>
    ),
  }
}

export const ReadingRoute = gallery(
  'choice-menu',
  ['apr18_0290', 'apr18_0360', 'apr18_0380', 'apr18_0390'],
  'kotomi_0950',
)
export const ReturnCheckpoint = gallery('choice-menu', ['apr21_0080'], 'tomoyo_0940')
export const SavePoints = gallery('choice-menu', saveMenus)
export const ChoiceMenu = gallery('choice-menu')
export const ChoiceOption = gallery('choice-option')
export const Condition = gallery('condition')
export const ConditionBranch = gallery('condition-branch')
export const Ending = gallery('ending')
export const Event = gallery('event')
