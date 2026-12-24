import type { Page } from '@playwright/test'
import { expect } from './fixtures.ts'

export async function assertCentered(page: Page, id: string, horizontal = false) {
  await expect(page.locator(`.node.focused[data-node="${id}"]`)).toBeVisible()
  await page.evaluate(() => document.fonts.ready)
  await page.waitForFunction(
    ({ nodeId, horizontal }) => {
      const pane = document.querySelector<HTMLElement>('.viewport')!
      const card = pane.querySelector(`.node.focused[data-node="${nodeId}"]`)!.getBoundingClientRect()
      const bounds = pane.getBoundingClientRect()
      const sheet = document.querySelector('.drawer')
      const bottom =
        sheet && innerWidth <= 760 ? Math.min(bounds.bottom, sheet.getBoundingClientRect().top) : bounds.bottom
      const right = sheet && innerWidth > 760 ? sheet.getBoundingClientRect().left : bounds.right
      const x = card.left + card.width / 2
      const y = card.top + card.height / 2
      return (
        Math.abs(y - (bounds.top + bottom) / 2) < 3 &&
        (!horizontal || Math.abs(x - (bounds.left + right) / 2) < 2) &&
        x > bounds.left &&
        x < right &&
        Boolean(document.elementFromPoint(x, y)?.closest(`.node.focused[data-node="${nodeId}"]`))
      )
    },
    { nodeId: id, horizontal },
  )
  expect(await page.evaluate(() => document.documentElement.scrollHeight)).toBe(await page.evaluate(() => innerHeight))
}
