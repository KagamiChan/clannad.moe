import fs from 'node:fs'
import path from 'node:path'
import type { Locator, Page } from '@playwright/test'
import { AFTER_STORY_CLEAR_FLAGS } from '@clannad/core/save'
import type { SaveReport } from '@clannad/core/save'
import { syntheticGlobal, syntheticSlot } from '../scripts/test/save-fixture.ts'
import { expect } from './fixtures.ts'
import type { CompanionPanel } from './pages/companion.ts'
import type { GuidePage } from './pages/guide.ts'

declare global {
  interface Window {
    __arrayBufferCalls: number
    releaseSaveRead: () => void
  }
}

export interface Language {
  prefix: 'zh' | 'en' | 'ja'
  orbLabel: string
  met: string
}

export const LANGS: Language[] = [
  { prefix: 'zh', orbLabel: '当前光玉数', met: '游玩进度已确认' },
  { prefix: 'en', orbLabel: 'Current Light Orbs', met: 'Confirmed by your progress' },
  { prefix: 'ja', orbLabel: '現在の光の玉の数', met: 'プレイ記録で確認済み' },
]

export const FULL_ORBS = Array.from({ length: 13 }, (_, index) => 'orb:' + (index + 1))

export async function gotoSection(
  guide: GuidePage,
  companion: CompanionPanel,
  sectionId: string,
  lang: Language,
  orbs: number,
  node = '',
): Promise<void> {
  await guide.gotoChapter(lang.prefix, sectionId, node)
  await companion.open('progress')
  await expect(companion.orbSummary, `localized orb summary in ${lang.prefix}`).toContainText(lang.orbLabel)
  await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', String(orbs))
  await companion.close()
  await expect(companion.panel).toBeHidden()
}

export async function assertNodeMet(page: Page, nodeId: string, expected: boolean, metLabel: string): Promise<void> {
  const node = page.locator(`.node[data-node="${nodeId}"]`)
  await expect(node).toBeVisible()
  if (expected) await expect(node).toHaveAttribute('data-met', 'true')
  else await expect(node).not.toHaveAttribute('data-met')
  if (expected) {
    await expect(node.locator('.node-met-mark'), `localized met indicator on ${nodeId}`).toHaveAttribute(
      'aria-label',
      metLabel,
    )
  } else {
    await expect(node.locator('.node-met-mark')).toHaveCount(0)
  }
}

export async function assertFacts(result: Locator, report: SaveReport): Promise<void> {
  for (const fact of report.facts) {
    await expect(result.locator(`[data-fact="${fact.key}"]`), `verified ${fact.key} value`).toHaveAttribute(
      'data-value',
      fact.value,
    )
  }
}

export async function instrumentArrayBuffer(page: Page): Promise<void> {
  await page.evaluate(() => {
    const original = File.prototype.arrayBuffer
    window.__arrayBufferCalls = 0
    File.prototype.arrayBuffer = function arrayBuffer() {
      window.__arrayBufferCalls += 1
      return original.call(this)
    }
  })
}

export function sampleGlobalFields() {
  const fields = new Array<number>(123).fill(0)
  fields[0] = 11
  for (const flag of [...AFTER_STORY_CLEAR_FLAGS, 35, 42, 113, 120, 122, 56, 62]) fields[flag] = 1
  return fields
}

export function populateSteamSaves(saves: string) {
  const fields = sampleGlobalFields()
  fs.writeFileSync(path.join(saves, 'global.sav'), syntheticGlobal(fields))
  fs.writeFileSync(path.join(saves, '0000.sav'), syntheticSlot(0, 0, 'seen3415', '４月１５日（周二）'))
  const recent = syntheticSlot(0, 0, 'seen0420')
  new DataView(recent.buffer).setInt32(28, 45, true)
  for (const name of ['0001.sav', '0002.sav', '0003.sav']) fs.writeFileSync(path.join(saves, name), recent)
  return { fields, recent }
}
