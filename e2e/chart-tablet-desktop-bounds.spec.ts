import { test, expect } from './fixtures.ts'
import { waitForHydration } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('the desktop drawer leaves chart cards stationary at 960px', async ({ page, guide }) => {
  await page.setViewportSize({ width: 960, height: 768 })
  await guide.gotoChapter('en', 'public/apr-14')
  await page.evaluate(() => document.fonts.ready)
  const card = guide.chartCard('apr14_0020')
  const before = await card.boundingBox()
  await guide.openNode('apr14_0020')
  expect(await card.boundingBox()).toEqual(before)
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  expect(await card.boundingBox()).toEqual(before)
})

test('cards stay inside the rail and drawer bounds', async ({ page }) => {
  // Real viewport bounds include the navigation rail and the open detail drawer.
  for (const [chapter, width, height, ids] of [
    ['public/apr-17', 1550, 950, ['apr17_0270', 'apr17_0280']],
    ['fuuko?node=fuuko_0190', 1440, 920, ['fuuko_0190']],
  ] as const) {
    await page.setViewportSize({ width, height })
    await page.goto('/zh/guide/' + chapter)
    await waitForHydration(page)
    const viewport = page.locator('.viewport')
    if (chapter.startsWith('public'))
      await viewport.evaluate((el) => {
        el.scrollTop = 1850
      })
    await page.waitForFunction((ids) => {
      const bounds = document.querySelector('.viewport')!.getBoundingClientRect()
      return ids.every((id) => {
        const card = document.querySelector('[data-node="' + id + '"]')!.getBoundingClientRect()
        return (
          card.width === 224 &&
          card.left >= bounds.left + 28 &&
          card.right <= bounds.right &&
          card.top >= bounds.top &&
          card.bottom <= bounds.bottom
        )
      })
    }, ids)
  }
})

test.describe('tablet overlay drawer', () => {
  test.use({ viewport: { width: 820, height: 1180 } })

  test('switching cards preserves scale and Escape restores the original pointer target', async ({ page, guide }) => {
    await guide.gotoChapter('en', 'public/apr-24')
    await page.evaluate(async () => {
      await document.fonts.ready
      await new Promise<void>((resolve) => requestAnimationFrame(() => requestAnimationFrame(() => resolve())))
    })
    const neighbor = guide.chartCard('apr24_0020').locator('.node-main')
    const before = (await neighbor.boundingBox())!
    const zoom = page.locator('.zoom-reset')
    const initial = await zoom.innerText()
    const left = () => page.locator('.viewport').evaluate((el) => el.scrollLeft)
    const originalLeft = await left()
    for (const id of ['apr24_0030', 'apr24_0040']) {
      await guide.openNode(id)
      await expect(guide.chartCard(id)).toHaveClass(/focused/)
      await expect(zoom).toHaveText(initial)
      expect(await neighbor.boundingBox()).toEqual(before)
    }
    expect(await left()).toBe(originalLeft)
    await page.keyboard.press('Escape')
    await expect(guide.drawer).not.toBeAttached()
    expect(await neighbor.boundingBox()).toEqual(before)
    await page.mouse.click(before.x + before.width / 2, before.y + before.height / 2)
    await expect(guide.chartCard('apr24_0020')).toHaveClass(/focused/)
  })

  test('closing a deep link keeps the same card grid', async ({ page, guide }) => {
    const id = 'misae_0060'
    await guide.gotoChapter('en', 'misae', id)
    await expect(guide.drawer).toBeFocused()
    await page.evaluate(() => document.fonts.ready)
    const card = guide.chartCard(id)
    await expect(card).toBeInViewport({ ratio: 1 })
    const grid = () =>
      card.evaluate((el: HTMLElement) => [el.offsetLeft, el.offsetTop, el.offsetWidth, el.offsetHeight])
    const before = await grid()
    await page.keyboard.press('Escape')
    await expect(guide.drawer).not.toBeAttached()
    expect(await grid()).toEqual(before)
    await expect(card).toBeInViewport({ ratio: 1 })
  })
})
