import { test, expect } from './fixtures.ts'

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
    expect(start, 'Down follows the prank menu edge').toBeGreaterThanOrEqual(0)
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

test('rail popover fits beneath the heading and restores focus', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'public/apr-18', 'apr18_0290')
  await expect(page.locator('.menu-alternative')).toHaveCount(3)
  await guide.closeDrawer()
  await page.locator('.sidebar-collapse-btn').click()
  await page.locator('.rail-public-btn').click()
  await expect(page.locator('.rail-public-popover a').first().and(page.locator(':focus'))).toBeVisible()
  const popover = await page.locator('.rail-public-popover').boundingBox()
  const heading = await page.locator('.chapter h1').boundingBox()
  expect(popover).not.toBeNull()
  expect(heading).not.toBeNull()
  expect(popover!.y).toBeGreaterThanOrEqual(heading!.y + heading!.height)
  await page.keyboard.press('Escape')
  await expect(page.locator('.rail-public-btn:focus[aria-expanded=false]')).toBeVisible()
  await page.locator('.sidebar-collapse-btn').click()
})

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
