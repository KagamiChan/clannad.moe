import { savePointsForGuide } from '../planner-domain'
import type { Meta, StoryObj } from '@storybook/react-vite'
import { RouterContextProvider } from '@tanstack/react-router'
import { isSpoilerMaskedTitle, maskedBadgeLabel } from '../ending-meta'
import { m } from '../i18n'
import { NodeDetailPanel } from '../node-detail-panel'
import { loadExamples, storyRouter, type Example } from './node-example-loader'
import { detailStoryExamples, saveMenus } from './node-examples'
import { storyLocale } from './story-locale'

export default {
  title: 'Guide/NodeDetailPanel',
  component: NodeDetailPanel,
  parameters: { controls: { disable: true } },
} satisfies Meta<typeof NodeDetailPanel>

function gallery(kind: keyof typeof detailStoryExamples, ids = detailStoryExamples[kind]): StoryObj {
  return {
    loaders: [
      async ({ globals }) => ({
        panels: await loadExamples(ids, storyLocale(globals)),
      }),
    ],
    render: (_, { loaded }) => (
      <RouterContextProvider router={storyRouter}>
        <div className="flex flex-wrap items-start gap-5">
          {(loaded.panels as Example[]).flatMap((props) => {
            const { node, lang } = props
            const compare =
              isSpoilerMaskedTitle(node.id, true) ||
              node.id === 'after_story_1680' ||
              node.routeBadges.some((badge) =>
                maskedBadgeLabel(
                  badge.key,
                  true,
                  m.ui_spoiler_hidden_character({}, { locale: lang }),
                  props.data.sectionId,
                ),
              )
            return (compare ? [true, false] : [true]).map((shield) => (
              <section key={node.id + shield} className="w-[min(372px,100%)]">
                <h3 className="mb-2 text-sm font-semibold">
                  {node.id}
                  {compare && ' · ' + (shield ? m.ui_spoiler_shield_on : m.ui_spoiler_shield_off)({}, { locale: lang })}
                </h3>
                <div className="drawer rounded-xl border border-border bg-white p-5">
                  <NodeDetailPanel
                    {...props}
                    spoilerShield={shield}
                    navigateNode={() => {}}
                    jumpToNode={() => {}}
                    savePoint={savePointsForGuide(new Set(), props.nodeIndex, lang, shield).get(node.id)}
                    planFromHere={node.id === 'apr24_0780' ? () => {} : undefined}
                  />
                </div>
              </section>
            ))
          })}
        </div>
      </RouterContextProvider>
    ),
  }
}

export const SavePoints = gallery('choice-menu', saveMenus)
export const ChoiceMenu = gallery('choice-menu')
export const ChoiceOption = gallery('choice-option')
export const Condition = gallery('condition')
export const ConditionBranch = gallery('condition-branch')
export const Ending = gallery('ending')
export const Event = gallery('event')
