import { formatEndingSummary } from '@clannad/core/ending-projection'
import type { EndingSummaryProjection } from '@clannad/core/planner-types'
import type { LangKey } from '@clannad/core/language'
import type { loadGuide } from './guide-loader.ts'

/** Format each projection once. Chapters, the companion and search share the resulting labels. */
export function localizedNodeIndexes(
  guide: ReturnType<typeof loadGuide>,
  summaries: readonly EndingSummaryProjection[],
) {
  function localize(lang: LangKey) {
    const index = { ...guide.buildNodeIndex(lang) }
    const menus = guide.chunkValues(lang, 'menus')
    const variantNotes = new Map(
      guide.menuTable.bindings.flatMap((binding) =>
        binding.variantNoteId ? [[binding.parentId, menus[binding.variantNoteId]] as const] : [],
      ),
    )
    const labels = new Map(
      Object.entries(index).map(([id, entry]) => {
        const { kind, conditionFormula, conditionRef, choiceRef } = guide.nodeIndex.get(id)!.node
        return [id, { ...entry, kind, conditionFormula, conditionRef, choiceRef, variantNote: variantNotes.get(id) }]
      }),
    )
    const core = guide.chunkValues(lang, 'core')
    for (const summary of summaries) {
      const entry = index[summary.id]
      if (!entry?.endingMeta) throw new Error('Missing ending label for ' + summary.id)
      const { text, segments } = formatEndingSummary(summary, summaries, lang, labels, core)
      index[summary.id] = {
        ...entry,
        endingMeta: { safeTag: entry.endingMeta.safeTag, guideNote: text, guideNoteSegments: segments },
      }
    }
    return index
  }
  return { zh: localize('zh'), en: localize('en'), ja: localize('ja') }
}
