import { test, expect } from './fixtures.ts'
import { assertCentered } from './chart-helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test.describe(() => {
  test.use({ viewport: { width: 1280, height: 720 } })

  test('Escape restores deep-link focus and arrows follow graph edges', async ({ page, guide }) => {
    await guide.gotoChapter('zh', 'public/apr-15', 'apr15_0020')
    await page.reload()
    await expect(guide.drawer).toBeFocused()
    await page.keyboard.press('Escape')
    await expect(page.locator('[data-node=apr15_0020] .node-main:focus[tabindex="0"]')).toBeVisible()
    await guide.gotoChapter('zh', 'public/apr-24')
    await page.evaluate(() => {
      location.hash = 'apr24_0690'
    })
    await expect(page).toHaveURL('/zh/guide/public/apr-24?node=apr24_0690')
    await expect(guide.drawer).toBeFocused()
    await page.keyboard.press('Escape')
    await expect(guide.drawer).toBeHidden()
    await expect(guide.chartCard('apr24_0690').locator('.node-main')).toBeFocused()
    const focused = () => page.locator('[data-node]:has(.node-main:focus)').getAttribute('data-node')
    await page.keyboard.press('ArrowDown')
    const options = ['apr24_0700', 'apr24_0710', 'apr24_0720', 'apr24_0730']
    const start = options.indexOf((await focused())!)
    expect(start >= 0, 'Down follows the prank menu edge').toBeTruthy()
    for (let i = start; i > 0; i--) await page.keyboard.press('ArrowLeft')
    expect(await focused()).toBe(options[0])
    for (const id of options.slice(1)) {
      await page.keyboard.press('ArrowRight')
      expect(await focused()).toBe(id)
    }
    await page.keyboard.press('ArrowLeft')
    expect(await focused()).toBe(options[2])
    await page.keyboard.press('ArrowUp')
    expect(await focused()).toBe('apr24_0690')
  })
})

test('keyboard focus, drawers and panels leave every chart top unchanged', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-15')
  const viewport = page.locator('.viewport')
  const first = guide.chartCard('apr15_0010').locator('.node-main')
  const neighbor = guide.chartCard('apr15_0020').locator('.node-main')
  await expect(first).toBeInViewport()
  const tops = () =>
    page.locator('.viewport, .viewport .node').evaluateAll(async (elements) => {
      await document.fonts.ready
      await new Promise((resolve) => requestAnimationFrame(() => requestAnimationFrame(resolve)))
      return elements.map((element) => element.getBoundingClientRect().top)
    })
  const initial = await tops()
  await viewport.focus()
  await page.keyboard.press('Tab')
  await expect(first).toBeFocused()
  await expect(page.locator('.node-main:focus-visible')).toBeVisible()
  const hint = page.locator('.chart-keyboard-hint')
  await expect(hint).toHaveCSS('pointer-events', 'none')
  expect(await hint.evaluate((element) => element.getBoundingClientRect().bottom)).toBeLessThanOrEqual(
    await guide.chartCard('apr15_0010').evaluate((element) => element.getBoundingClientRect().top),
  )
  expect(await tops()).toEqual(initial)
  await page.keyboard.press('Enter')
  await expect(guide.drawer).toBeFocused()
  expect(await tops()).toEqual(initial)
  await page.keyboard.press('Escape')
  await expect(first).toBeFocused()
  const afterEscape = await page
    .locator('.viewport, .viewport .node')
    .evaluateAll((elements) => elements.map((element) => element.getBoundingClientRect().top))
  expect(afterEscape).toEqual(initial)
  const box = (await neighbor.boundingBox())!
  await page.mouse.click(box.x + box.width / 2, box.y + box.height / 2)
  await expect(guide.drawer).toBeVisible()
  await expect(guide.chartCard('apr15_0020')).toHaveClass(/focused/)
  const sheetWidth = '372px' // --sheet-width at 1440px
  await expect(guide.drawer).toHaveCSS('width', sheetWidth)
  expect(await tops()).toEqual(initial)
  await guide.closeDrawer()
  await expect(guide.drawer).not.toBeAttached()
  expect(await tops()).toEqual(initial)
  await companion.open()
  await expect(companion.panel).toBeVisible()
  await expect(page.locator('.guide-sidebar')).toHaveCSS('width', '320px')
  expect(await tops()).toEqual(initial)
  await page.keyboard.press('Escape')
  await expect(companion.panel).toBeVisible()
  await expect(guide.drawer).not.toBeAttached()
  expect(await tops()).toEqual(initial)
  await guide.openChapterReading()
  await expect(guide.reading).toHaveJSProperty('open', true)
  expect(await tops()).toEqual(initial)
  await page.keyboard.press('Escape')
  await expect(guide.reading).toHaveJSProperty('open', false)
  expect(await tops()).toEqual(initial)
})

test('warmed reading leaves graph fragments to the drawer and restores summary focus', async ({ page, guide }) => {
  // Client navigation starts without SSR chapter content and warms it on idle.
  await guide.gotoChapter('en', 'intro')
  await page.locator('.nav a[href="/en/guide/public/apr-18"]').click()
  await expect(guide.chartCard('apr18_0310')).toBeAttached()
  const target = guide.reading.locator('#apr18_0310')
  const heading = guide.reading.locator('li:has(> a[data-chart][href="#apr18_0310"]) > h2')
  await expect(heading).toHaveText(/\S/)
  await expect(guide.reading.locator('li[id]')).toHaveCount(0)
  await page.evaluate(() => {
    location.hash = 'apr18_0310'
  })
  await expect(guide.drawer).toBeFocused()
  await expect(guide.reading).toHaveJSProperty('open', false)
  await expect(page).toHaveURL('/en/guide/public/apr-18?node=apr18_0310')
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  await expect(guide.chartCard('apr18_0310').locator('.node-main')).toBeFocused()
  await guide.openChapterReading()
  await guide.reading.locator('#apr18_0290 a[href$="#apr18_0310"]').first().click()
  await expect(target).toBeFocused()
  await page.keyboard.press('Escape')
  await expect(guide.reading).toHaveJSProperty('open', false)
  await expect(guide.reading.locator('summary')).toBeFocused()
  await expect(target).not.toBeAttached()
  await expect(heading).toHaveText(/\S/)
})

test('desktop selection and Escape preserve chart coordinates', async ({ page, guide }) => {
  await guide.gotoChapter('zh', 'nagisa')
  const targets = ['nagisa_0390', 'nagisa_0690', 'nagisa_0800']
  const ids = ['nagisa_0490', ...targets]
  const geometry = () =>
    page.locator('.canvas').evaluate(async (canvas, ids) => {
      await document.fonts.ready
      await new Promise((resolve) => requestAnimationFrame(() => requestAnimationFrame(resolve)))
      return ids.map((id) => {
        const card = canvas.querySelector<HTMLElement>(`[data-node="${id}"]`)!
        return { id, x: card.offsetLeft, y: card.offsetTop, width: card.offsetWidth, height: card.offsetHeight }
      })
    }, ids)
  const initial = await geometry()
  expect(initial.map((card) => card.width)).toEqual(ids.map(() => 224))
  for (const id of targets) {
    await guide.openNode(id)
    await expect(guide.chartCard(id)).toHaveClass(/focused/)
    expect(await geometry()).toEqual(initial)
    await expect(guide.chartCard(id)).toBeInViewport({ ratio: 1 })
  }
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  expect(await geometry()).toEqual(initial)
})

test('rail popover fits beneath the heading and restores focus', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'public/apr-18', 'apr18_0290')
  await expect(page.locator('.menu-alternative')).toHaveCount(3)
  await guide.closeDrawer()
  await page.locator('.sidebar-collapse-btn').click()
  await page.locator('.rail-public-btn').click()
  await expect(page.locator('.rail-public-popover a').first().and(page.locator(':focus'))).toBeVisible()
  const popover = await page.locator('.rail-public-popover').boundingBox()
  const heading = await page.locator('.chapter h1').boundingBox()
  expect(popover && heading && popover.y >= heading.y + heading.height).toBeTruthy()
  await page.keyboard.press('Escape')
  await expect(page.locator('.rail-public-btn:focus[aria-expanded=false]')).toBeVisible()
  await page.locator('.sidebar-collapse-btn').click()
})

for (const [width, height] of [
  [1440, 900],
  [390, 844],
]) {
  test(`Escape keeps the next pointer target stationary at ${width}px`, async ({ page, guide }) => {
    await page.setViewportSize({ width, height })
    await guide.gotoChapter('en', 'fujibayashi')
    await page.evaluate(() => document.fonts.ready)
    const next = guide.chartCard('fujibayashi_0040').locator('.node-main')
    await guide.openNode('fujibayashi_0030')
    await expect(guide.drawer).toBeFocused()
    await page.mouse.move(0, 0)
    const top = (await next.boundingBox())!.y
    await page.keyboard.press('Escape')
    await expect(guide.drawer).not.toBeAttached()
    const box = (await next.boundingBox())!
    expect(box.y).toBe(top)
    // The bottom sheet can pan the neighboring card partly beyond the right edge.
    await page.mouse.click((box.x + Math.min(width, box.x + box.width)) / 2, box.y + box.height / 2)
    await expect(guide.drawer).toBeVisible()
    await expect(guide.chartCard('fujibayashi_0040')).toHaveClass(/focused/)
  })
}

for (const [section, opener, neighbor] of [
  ['misae', 'misae_0020', 'misae_0060'],
  ['public/apr-14', 'apr14_0020', 'apr14_0040'],
  ['kotomi', 'kotomi_0020', 'kotomi_0060'],
]) {
  test(`Escape restores the original pointer target in ${section}`, async ({ page, guide }) => {
    await guide.gotoChapter('en', section)
    await page.evaluate(() => document.fonts.ready)
    const card = guide.chartCard(neighbor).locator('.node-main')
    const before = (await card.boundingBox())!
    const x = before.x + 12
    const y = before.y + before.height / 2
    await page.mouse.move(x, y)
    await guide.openNode(opener)
    await expect(guide.drawer).toBeFocused()
    await page.mouse.move(x, y)
    const open = await card.boundingBox()
    expect(open).toEqual(before)
    await page.keyboard.press('Escape')
    await expect(guide.drawer).not.toBeAttached()
    await expect(guide.chartCard(opener).locator('.node-main')).toBeFocused()
    expect(await card.boundingBox()).toEqual(open)
    await page.mouse.click(x, y)
    await expect(guide.chartCard(neighbor)).toHaveClass(/focused/)
  })
}

test('Escape returns to the link that opened a chart card from reading', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'public/apr-25')
  await guide.openChapterReading()
  const opener = guide.reading.locator('a[data-chart][href="#apr25_0012"]')
  await opener.click()
  await expect(guide.drawer).toBeFocused()
  await page.keyboard.press('Escape')
  await expect(opener).toBeFocused()
  await expect(opener).toBeInViewport()
})

test('Escape closes the native date picker before the desktop drawer', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'tomoyo', 'tomoyo_0950')
  await expect(guide.drawer).toBeFocused()
  const picker = page.locator('.zoom select')
  await picker.click()
  await expect(page.locator('.zoom select:open')).toBeVisible()
  await page.keyboard.press('Escape')
  await expect(page.locator('.zoom select:not(:open)')).toBeVisible()
  await expect(picker).toBeFocused()
  await expect(guide.drawer).toBeVisible()
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
})

test('Escape preserves a pan into the overlay range until the chart scrolls back', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'public/apr-14')
  await page.evaluate(() => document.fonts.ready)
  const viewport = page.locator('.viewport')
  const range = () => viewport.evaluate((el) => el.scrollWidth - el.clientWidth)
  const left = () => viewport.evaluate((el) => el.scrollLeft)
  const card = guide.chartCard('apr14_0020')
  expect(await range()).toBe(0)
  const original = await card.boundingBox()
  await guide.openNode('apr14_0020')
  await viewport.evaluate((el) => el.scrollTo(240, 0))
  await expect.poll(left).toBe(240)
  await expect(card).toBeInViewport({ ratio: 1 })
  const panned = await card.boundingBox()
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  expect(await left()).toBe(240)
  expect(await card.boundingBox()).toEqual(panned)
  await viewport.evaluate((el) => el.scrollTo(0, 0))
  await expect.poll(range).toBe(0)
  expect(await card.boundingBox()).toEqual(original)
})

test('Escape preserves manual scrolling with the drawer open', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'misae')
  await guide.openNode('misae_0020')
  const viewport = page.locator('.viewport')
  const top = () => viewport.evaluate((el) => el.scrollTop)
  await viewport.hover()
  await page.mouse.wheel(0, 500)
  await expect.poll(top).toBe(500)
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  expect(await top()).toBe(500)
})

test('Back discards the reading opener before the same card is selected again', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'public/apr-25')
  await guide.openChapterReading()
  await guide.reading.locator('a[data-chart][href="#apr25_0012"]').click()
  await expect(guide.drawer).toBeFocused()
  await page.goBack()
  await expect(guide.drawer).not.toBeAttached()
  await guide.openNode('apr25_0012')
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  await expect(guide.chartCard('apr25_0012').locator('.node-main')).toBeFocused()
  await expect(guide.reading).toHaveJSProperty('open', false)
})

test('Escape retains the Locate position after a chart selection', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'nagisa')
  const id = 'nagisa_0690'
  const card = guide.chartCard(id)
  await card.evaluate((el) => el.scrollIntoView({ block: 'start' }))
  const top = () => page.locator('.viewport').evaluate((el) => el.scrollTop)
  const before = await top()
  await guide.openNode(id)
  await guide.drawer.getByRole('button', { name: 'Scroll into view' }).click()
  await assertCentered(page, id, true)
  const located = await top()
  expect(located).not.toBe(before)
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  expect(await top()).toBe(located)
})
