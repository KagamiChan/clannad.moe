import { expect, type Page } from '@playwright/test'
import { formatEndingSummary } from '@clannad/core/ending-projection'
import type { LangKey } from '@clannad/core/language'
import type { EndingSummaryProjection } from '@clannad/core/planner-types'
import type { NodeIndexEntry } from '@clannad/core/types'
import { generatePlanner } from '../scripts/planner/generate-planner.ts'
import { loadGuide } from '../scripts/planner/guide-loader.ts'

export async function waitForHydration(page: Page) {
  await expect(page.locator('.lang select')).toBeEnabled()
}

let guide: ReturnType<typeof loadGuide> | undefined
let summaryById: Map<string, EndingSummaryProjection> | undefined
const nodeIndices = new Map<LangKey, Record<string, NodeIndexEntry>>()

export function nodeIndex(locale: LangKey): Record<string, NodeIndexEntry> {
  const cached = nodeIndices.get(locale)
  if (cached) return cached
  const loaded = (guide ??= loadGuide())
  const summaries = (summaryById ??= new Map(
    (generatePlanner(loaded).endingSummaries ?? []).map((summary) => [summary.id, summary]),
  ))
  const baseIndex = loaded.buildNodeIndex(locale)
  const indexMap = new Map(Object.entries(baseIndex))
  const core = loaded.chunkValues(locale, 'core')
  const enriched: Record<string, NodeIndexEntry> = {}
  for (const [id, entry] of Object.entries(baseIndex)) {
    const summary = summaries.get(id)
    if (summary && entry.endingMeta) {
      const formatted = formatEndingSummary(summary, locale, indexMap, core)
      enriched[id] = {
        ...entry,
        endingMeta: {
          safeTag: entry.endingMeta.safeTag,
          guideNote: formatted.text,
          guideNoteSegments: formatted.segments,
        },
      }
    } else {
      enriched[id] = entry
    }
  }
  nodeIndices.set(locale, enriched)
  return enriched
}
