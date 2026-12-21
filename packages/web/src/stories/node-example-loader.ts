import { createMemoryHistory, createRootRoute, createRouter } from '@tanstack/react-router'
import { loadChapter } from '../chapter-content'
import { loadNodeIndex, loadMenuTable } from '../data'
import type { Lang } from '../i18n'
import { eventMarks, jumpTargetTitle } from '../manifest'
import { buildOptionAttribution } from '@clannad/core/option-events'

export const storyRouter = createRouter({ routeTree: createRootRoute(), history: createMemoryHistory() })

export async function loadExamples(ids: string[], lang: Lang) {
  const nodeIndex = await loadNodeIndex(lang)
  return Promise.all(
    ids.map(async (id) => {
      const sectionId = nodeIndex.get(id)!.sectionId
      const [chapter, steamMenus] = await Promise.all([loadChapter(sectionId, lang), loadMenuTable(lang)])
      if (!chapter) throw new Error('Missing chapter ' + sectionId)
      const data = chapter.section
      return {
        attribution: buildOptionAttribution(data, eventMarks),
        data,
        chapterHeading: jumpTargetTitle(sectionId, lang),
        node: data.nodes.find((node) => node.id === id)!,
        lang,
        steamMenus,
        nodeIndex,
      }
    }),
  )
}

export type Example = Awaited<ReturnType<typeof loadExamples>>[number]
