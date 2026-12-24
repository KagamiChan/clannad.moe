import type { Page } from '@playwright/test'
import { expect } from './fixtures.ts'

export async function assertCentered(page: Page, id: string, horizontal = false) {
  await expect(page.locator('.node.focused[data-node="' + id + '"]')).toBeVisible()
  await page.evaluate(() => document.fonts.ready)
  await page.waitForFunction((horizontal) => {
    const pane = document.querySelector<HTMLElement>('.viewport')!
    const card = pane.querySelector('.node.focused')!.getBoundingClientRect()
    const bounds = pane.getBoundingClientRect()
    const bottom = Math.min(
      bounds.bottom,
      innerWidth <= 760 ? document.querySelector('.drawer')!.getBoundingClientRect().top : innerHeight,
    )
    const right = innerWidth > 760 ? document.querySelector('.drawer')!.getBoundingClientRect().left : bounds.right
    const x = card.left + card.width / 2
    const y = card.top + card.height / 2
    return (
      Math.abs(y - (bounds.top + bottom) / 2) < 3 &&
      (!horizontal || Math.abs(x - (bounds.left + right) / 2) < 2) &&
      x > bounds.left &&
      x < bounds.right &&
      document.elementFromPoint(x, y)?.closest('.node.focused')
    )
  }, horizontal)
  expect(await page.evaluate(() => document.documentElement.scrollHeight)).toBe(await page.evaluate(() => innerHeight))
}
