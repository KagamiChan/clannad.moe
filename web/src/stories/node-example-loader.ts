import { createMemoryHistory, createRootRoute, createRouter } from '@tanstack/react-router'
import { loadChapter } from '../chapter-content'
import { loadNodeIndex, loadSteamMenus } from '../data'
import type { Lang } from '../i18n'
import { jumpTargetTitle } from '../manifest'
import { buildOptionAttribution } from '../option-events'

export const storyRouter = createRouter({ routeTree: createRootRoute(), history: createMemoryHistory() })

export async function loadExamples(ids: string[], lang: Lang) {
  const nodeIndex = await loadNodeIndex(lang)
  return Promise.all(ids.map(async id => {
    const sectionId = nodeIndex.get(id)!.sectionId
    const [chapter, steamMenus] = await Promise.all([loadChapter(sectionId, lang), loadSteamMenus(id, lang)])
    if (!chapter) throw new Error('Missing chapter ' + sectionId)
    const data = chapter.section
    return {
      attribution: buildOptionAttribution(data), data, chapterHeading: jumpTargetTitle(sectionId, lang),
      node: data.nodes.find(node => node.id === id)!, lang, steamMenus, nodeIndex,
    }
  }))
}

export type Example = Awaited<ReturnType<typeof loadExamples>>[number]
