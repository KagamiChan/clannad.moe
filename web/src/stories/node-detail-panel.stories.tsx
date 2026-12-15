import type { Meta, StoryObj } from '@storybook/react-vite'
import { createMemoryHistory, createRootRoute, createRouter, RouterContextProvider } from '@tanstack/react-router'
import { loadChapter } from '../chapter-content'
import { loadNodeIndex, loadSteamMenus } from '../data'
import type { Lang } from '../i18n'
import { jumpTargetTitle } from '../manifest'
import { buildOptionAttribution } from '../option-events'
import { NodeDetailPanel } from '../node-detail-panel'
import { storyLocale } from './story-locale'

const examples = {
  AttributedWithCaution: 'apr23_0250',
  MenuWithAside: 'misae_0060',
  OptionWithAside: 'misae_0040',
  PlainMenu: 'apr18_0520',
  LiveChoiceWithNote: 'apr24_0780',
  Variants: 'apr22_0850',
  RetryAndExit: 'fuuko_0190',
  MultiStepChoicePath: 'nagisa_0300',
  RouteBadges: 'apr18_0530',
  OptionWithEventBadges: 'apr19_0150',
  RetryMenuOption: 'fuuko_0410',
  SingleSource: 'apr21_0530',
  Formula: 'apr21_0560',
  StructuredRules: 'kotomi_0650',
  FormulaWithoutManualNote: 'apr23_0011',
  FormulaWithoutComment: 'apr18_0200',
  OrbRequirement: 'after_story_0460',
  SingleChoiceSource: 'apr21_0540',
  IncludesSkipped: 'apr21_0550',
  YesOrNo: 'apr21_0570',
  ParentSource: 'kotomi_0200',
  EndingCard: 'after_story_1860',
  StateRecord: 'apr20_0810',
  Narrative: 'apr22_0090',
  Transition: 'apr14_0110',
}
type Example = keyof typeof examples

// Comment paths use the same router links as the live drawer.
const router = createRouter({ routeTree: createRootRoute(), history: createMemoryHistory() })

async function loadExample(name: Example, lang: Lang) {
  const id = examples[name]
  const nodeIndex = await loadNodeIndex(lang)
  const sectionId = nodeIndex.get(id)!.sectionId
  const [chapter, steamMenus] = await Promise.all([loadChapter(sectionId, lang), loadSteamMenus(id, lang)])
  if (!chapter) throw new Error('Missing chapter ' + sectionId)
  return {
    name,
    props: {
      attribution: buildOptionAttribution(chapter.section), data: chapter.section, chapterHeading: jumpTargetTitle(sectionId, lang),
      node: chapter.section.nodes.find(node => node.id === id)!, lang, steamMenus, nodeIndex,
    },
  }
}

const meta = {
  title: 'Guide/NodeDetailPanel',
  component: NodeDetailPanel,
  parameters: { controls: { disable: true } },
} satisfies Meta<typeof NodeDetailPanel>
export default meta

function gallery(...names: Example[]): StoryObj {
  return {
    loaders: [async ({ globals }) => ({
      panels: await Promise.all(names.map(name => loadExample(name, storyLocale(globals)))),
    })],
    render: (_, { loaded }) => {
      const panels: Awaited<ReturnType<typeof loadExample>>[] = loaded.panels
      return (
        <RouterContextProvider router={router}>
          <div className="flex flex-wrap items-start gap-5">
            {panels.flatMap(({ name, props }) =>
              (name === 'EndingCard' ? [true, false] : [true]).map(shield => (
                <section key={name + shield} className="w-[min(372px,100%)]">
                  <h3 className="mb-2 text-sm font-semibold">
                    {name}{name === 'EndingCard' && (shield ? ' · Shield on' : ' · Shield off')}
                  </h3>
                  <div className="drawer rounded-xl border bg-white p-5">
                    <NodeDetailPanel {...props} spoilerShield={shield}
                      navigateNode={() => {}} jumpToNode={() => {}}
                      planFromHere={name === 'LiveChoiceWithNote' ? () => {} : undefined} />
                  </div>
                </section>
              )))}
          </div>
        </RouterContextProvider>
      )
    },
  }
}

export const Catalog = gallery(...Object.keys(examples) as Example[])
export const ChoiceMenu = gallery('PlainMenu', 'MenuWithAside', 'LiveChoiceWithNote', 'Variants', 'RetryAndExit', 'MultiStepChoicePath')
export const ChoiceOption = gallery('RouteBadges', 'AttributedWithCaution', 'OptionWithAside', 'OptionWithEventBadges', 'RetryMenuOption')
export const Condition = gallery('SingleSource', 'Formula', 'StructuredRules', 'FormulaWithoutManualNote', 'FormulaWithoutComment', 'OrbRequirement')
export const ConditionBranch = gallery('SingleChoiceSource', 'IncludesSkipped', 'YesOrNo', 'ParentSource')
export const Ending = gallery('EndingCard')
export const Event = gallery('StateRecord', 'Narrative', 'Transition')
