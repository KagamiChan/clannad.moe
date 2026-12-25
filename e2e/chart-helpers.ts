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
      const sheet = document.querySelector('.guide-sheets[data-inline=false]:not([hidden])')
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

export async function checkMinimap(page: Page, touch: boolean) {
  const minimap = page.locator('.minimap')
  if (touch) {
    await expect(minimap).toBeHidden()
    await page.locator('.zoom button[aria-pressed=false]').click()
  }
  await expect(minimap).toBeVisible()
  const viewport = page.locator('.viewport')
  const scroll = () => viewport.evaluate((el) => ({ left: el.scrollLeft, top: el.scrollTop }))
  const room = await viewport.evaluate((el) => ({
    left: el.scrollWidth - el.clientWidth,
    top: el.scrollHeight - el.clientHeight,
  }))
  expect(room.top).toBeGreaterThan(1)
  const box = await minimap.boundingBox()
  if (!box) throw new Error('Missing minimap bounds')
  const before = await scroll()
  // Tap opposite the current position to avoid clamping to the same corner.
  const fraction = (position: number, max: number) => (max <= 1 ? 0.5 : position > max / 2 ? 0.18 : 0.82)
  const x = box.x + box.width * fraction(before.left, room.left)
  const y = box.y + box.height * fraction(before.top, room.top)
  if (touch) await page.touchscreen.tap(x, y)
  else await page.mouse.click(x, y)
  await expect
    .poll(async () => {
      const after = await scroll()
      return Math.max(Math.abs(after.left - before.left), Math.abs(after.top - before.top))
    })
    .toBeGreaterThan(1)
  await minimap.press('Home')
  await expect.poll(scroll).toEqual({ left: 0, top: 0 })
  await minimap.press('ArrowDown')
  await expect.poll(async () => (await scroll()).top).toBeGreaterThanOrEqual(room.top > 1 ? 1 : 0)
  if (!touch) {
    await minimap.press('Home')
    await expect.poll(scroll).toEqual({ left: 0, top: 0 })
    await page.mouse.move(box.x + box.width * 0.25, box.y + box.height * 0.25)
    await page.mouse.down()
    await page.mouse.move(box.x + box.width * 0.65, box.y + box.height * 0.65, { steps: 6 })
    await page.mouse.up()
    await expect
      .poll(async () => {
        const { left, top } = await scroll()
        return Math.max(left, top)
      })
      .toBeGreaterThan(1)
  }
}
