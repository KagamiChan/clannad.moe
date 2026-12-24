import fs from 'node:fs'
import path from 'node:path'
import { expect, type Page } from '@playwright/test'
import type { NodeIndexEntry } from '@clannad/core/types'
import { hydrateNodeIndex } from '../packages/web/src/data-codec.ts'

export async function waitForHydration(page: Page) {
  await expect(page.locator('.lang select')).toBeEnabled()
}

const nodeIndices = new Map<string, Record<string, NodeIndexEntry>>()
export function nodeIndex(locale: string): Record<string, NodeIndexEntry> {
  let cached = nodeIndices.get(locale)
  if (!cached) {
    const file = path.resolve(import.meta.dirname, `../packages/web/src/generated/node-index-${locale}.json`)
    const compact = JSON.parse(fs.readFileSync(file, 'utf8'))
    cached = Object.fromEntries(hydrateNodeIndex(compact))
    nodeIndices.set(locale, cached)
  }
  return cached
}
