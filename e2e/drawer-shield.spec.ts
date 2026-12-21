import { test, expect } from './fixtures.ts'
import { waitForHydration } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test.describe(() => {
  test.use({ serviceWorkers: 'block' })

  test('Save-Data defers menus and indexes until requested', async ({ page, guide }) => {
    await page.addInitScript(() => Object.defineProperty(navigator, 'connection', { value: { saveData: true } }))
    let release = () => {}
    const held = new Promise<void>((resolve) => {
      release = resolve
    })
    const requests: string[] = []
    await page.route(/\/assets\/(menus|node-index)-.*\.js$/, async (route) => {
      requests.push(route.request().url())
      await held
      await route.continue()
    })
    try {
      await page.goto('/en/guide/intro')
      await waitForHydration(page)
      await page.locator('.nav a[href="/en/guide/public/apr-14"]').click()
      const card = page.locator('[data-node=apr14_0020] .node-main')
      await expect(card).toBeVisible()
      expect(requests).toEqual([])
      await card.click()
      await expect(page.locator('.drawer-title')).toBeVisible()
      await expect(guide.drawer.locator('[data-slot=skeleton]').first()).toBeVisible()
      await guide.closeDrawer()
      await guide.openChapterReading()
      await expect(page.locator('.chapter-reading[open] [data-slot=skeleton]').first()).toBeVisible()
      release()
      await expect(page.locator('.chapter-reading #apr14_0020 h2')).toBeVisible()
      await page.locator('.chapter-reading header button').click()
      await card.click()
      await expect(page.locator('.game-menu.current .menu-prompt')).toBeVisible()
    } finally {
      release()
    }
  })
})

test('skip causes, referenced choices, variants and advice focus their destinations', async ({ page, guide }) => {
  async function focused(id: string) {
    await expect(page).toHaveURL((url) => url.searchParams.get('node') === id)
    await expect(guide.chartCard(id)).toHaveClass(/focused/)
    await expect(guide.drawer).toBeFocused()
  }
  await guide.gotoChapter('zh', 'public/apr-24', 'apr24_0650')
  const cause = guide.drawer.locator('[data-skip-cause]')
  await expect(cause.locator('a[href$="node=apr22_0710"]')).toHaveCount(0)
  const earlier = cause.locator('li').filter({ has: page.locator('a[href$="node=apr22_0640"]') })
  await expect(earlier.locator('b')).toBeVisible()
  const chip = await earlier.locator('b').innerText()
  expect(await earlier.innerText()).toContain(chip + ' · ')
  await earlier.locator('a').last().click()
  await focused('apr22_0640')

  // Qualify automatic outcomes while keeping the link on the branch itself.
  await guide.gotoChapter('zh', 'after-story', 'after_story_0560')
  await guide.drawer.getByRole('button', { name: /尚未获得秋生的光玉 → 是/ }).click()
  await expect(page.locator('[data-node="after_story_0542"].focused')).toBeVisible()

  await guide.gotoChapter('zh', 'fuuko', 'fuuko_0090')
  await page.locator('.game-menu.referenced .menu-actions button').first().click()
  await focused('fuuko_0200')

  await guide.gotoChapter('zh', 'nagisa', 'nagisa_1630')
  await guide.drawer.locator('.menu-variants ol button').first().click()
  await focused('nagisa_1640')

  await guide.gotoChapter('zh', 'public/apr-21', 'apr21_0560')
  await guide.drawer.locator('.token-ref[href*="node=apr18_0600"]').click()
  await focused('apr18_0600')
})

test('drawer history follows a source option and discards stale forward entries', async ({ page, guide }) => {
  const detail = guide.drawer
  await guide.gotoChapter('zh', 'public/apr-21', 'apr21_0540')
  await expect(page.locator('.node').first()).toBeVisible()
  const back = guide.back
  const forward = guide.forward
  await expect(back).toHaveAccessibleName('后退')
  await expect(forward).toHaveAccessibleName('前进')
  await expect(back).toBeDisabled()
  await expect(forward).toBeDisabled()
  const source = detail.getByRole('button', { name: /来源选项/ })
  await expect(source).toHaveCount(1)
  await source.click()
  await expect(page).toHaveURL((url) => url.href.endsWith('/public/apr-20?node=apr20_0290'))
  await expect(detail.locator('[data-semantic-kind="choice-option"]')).toBeVisible()
  await expect(forward).toBeDisabled()
  await back.click()
  await expect(page).toHaveURL((url) => url.href.endsWith('/public/apr-21?node=apr21_0540'))
  await expect(source).toBeVisible()
  await expect(back).toBeDisabled()
  await forward.click()
  await expect(page).toHaveURL((url) => url.href.endsWith('/public/apr-20?node=apr20_0290'))
  await expect(detail.locator('[data-semantic-kind="choice-option"]')).toBeVisible()
  await back.click()
  await detail.getByRole('button', { name: /所属条件/ }).click()
  await expect(page).toHaveURL(/node=apr21_0530/)
  await expect(detail.locator('[data-condition-basis]')).toBeVisible()
  await expect(forward).toBeDisabled()
  await back.click()
  await expect(source).toBeVisible()
})

test('Escape restores focus after a historical menu jump', async ({ page, guide }) => {
  await guide.gotoChapter('zh', 'public/apr-25', 'apr25_0050')
  await expect(guide.drawer).toBeFocused()
  await page.locator('.game-menu.historical summary').click()
  await page.locator('.game-menu.historical .menu-actions button').first().click()
  await expect(page).toHaveURL(/node=apr25_0060/)
  await expect(guide.drawer).toBeFocused()
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  await expect(guide.chartCard('apr25_0060').locator('.node-main')).toBeFocused()
})

test('a reused historical menu links back to its live choices', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'fuuko', 'fuuko_1690')
  const history = guide.drawer.locator('.game-menu.historical')
  await history.locator('summary').click()
  await expect(history.locator('.menu-prompt').first()).toBeVisible()
  const first = history.locator('.menu-choice').first()
  const label = await first.locator('.menu-choice-text > span').first().innerText()
  await first.getByRole('button').click()
  await expect(page).toHaveURL((url) => url.pathname.endsWith('/public/apr-23'))
  await expect(guide.drawer.locator('.drawer-title')).toHaveText(label)
})

test('retry and continue show resolved menu labels', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'public/apr-20')
  await guide.openNode('apr20_0410')
  await expect(page).toHaveURL(/node=apr20_0410/)
  await expect(guide.drawer.locator('.replay')).toBeVisible()
  await expect(guide.drawer.locator('[aria-busy="true"]')).not.toBeAttached()
  await expect(guide.drawer.locator('.replay')).toHaveText(/^1 Retry · Waiting for Yukino at the gate$/, {
    useInnerText: true,
  })
  await expect(guide.drawer.locator('.continue')).toHaveText(/^2 Give up · Continue to.*April 21/, {
    useInnerText: true,
  })
  await guide.drawer.locator('.continue').click()
  await expect(page).toHaveURL(/node=apr20_0800/)

  await guide.gotoChapter('zh', 'fuuko', 'fuuko_0410')
  await expect(page.locator('.node').first()).toBeVisible()
  await expect(guide.drawer.locator('.retry-parent')).toBeVisible()
  await expect(guide.drawer.locator('.jump')).toHaveCount(0)
  await guide.drawer.locator('.retry-parent').click()
  await expect(page).toHaveURL(/node=fuuko_0190/)
})

test.describe(() => {
  test.use({ serviceWorkers: 'block', expectedConsoleError: /ERR_FAILED|Failed to fetch dynamically imported module/ })

  test('pending return actions fall back after menu failure', async ({ page, guide }) => {
    await page.addInitScript(() => Object.defineProperty(navigator, 'connection', { value: { saveData: true } }))
    let release = () => {}
    const held = new Promise<void>((resolve) => {
      release = resolve
    })
    try {
      await page.goto('/en/guide/public/apr-20')
      await waitForHydration(page)
      await page.route(/\/assets\/menus-.*\.js$/, async (route) => {
        await held
        await route.abort('failed')
      })
      await guide.openNode('apr20_0410')
      await expect(guide.drawer.locator('[aria-busy="true"]')).toBeVisible()
      await expect(guide.drawer.locator('.replay, .continue')).toHaveCount(0)
      release()
      await expect(guide.drawer.locator('.load-error')).toBeVisible()
      await expect(guide.drawer.locator('.replay')).toHaveText(/^Replay from · Waiting for Yukino at the gate$/, {
        useInnerText: true,
      })
      await expect(guide.drawer.locator('.continue')).toHaveText(/^Continue to.*April 21/, { useInnerText: true })
    } finally {
      release()
    }
  })
})

test.describe(() => {
  test.use({ serviceWorkers: 'block', expectedConsoleError: /ERR_FAILED|Failed to fetch dynamically imported module/ })

  test('retrying a failed index preserves the node URL', async ({ page, guide }) => {
    await guide.gotoChapter('zh', 'public/apr-20')
    await expect(page.locator('.node').first()).toBeVisible()
    let failed = false
    const nodeIndexChunk = /\/assets\/node-index-[^/]+\.js/
    await page.route(nodeIndexChunk, async (route) => {
      if (failed) return route.continue()
      failed = true
      await route.abort('failed')
    })
    await guide.openNode('apr20_0360')
    await expect(page.locator('.load-error')).toBeVisible()
    expect(failed, 'The node index chunk must fail once').toBeTruthy()
    const failedUrl = page.url()
    expect(failedUrl).toMatch(/node=apr20_0360/)
    await expect(page.locator('.load-error')).toHaveText(/载入失败/, { useInnerText: true })
    await page.unroute(nodeIndexChunk)
    await page.locator('.load-error button').click()
    await expect(page.getByRole('heading', { name: '心跳☆高中' })).toBeVisible()
    await expect(page).toHaveURL(failedUrl)
    await expect(page.locator('.load-error')).toHaveCount(0)
  })
})

test('Spoiler Shield masks and reveals chart, reading, drawer, search and progress together', async ({
  page,
  guide,
  search,
  companion,
}) => {
  await guide.gotoChapter('en', 'after-story', 'after_story_0810')
  const badgeCard = guide.chartCard('after_story_0810')
  await expect(badgeCard).toBeVisible()
  await expect(guide.drawer).toBeVisible()
  await expect(guide.shield).toHaveAttribute('aria-pressed', 'true')
  for (const area of [badgeCard, guide.drawer]) {
    expect((await area.textContent())?.match(/Spoiler hidden/g)?.length).toBeGreaterThanOrEqual(2)
    await expect(area).not.toContainText(/Naoyuki|Ushio|直幸|汐/)
  }
  const shielded = page.locator('.node, .drawer')
  expect((await shielded.allTextContents()).join(' ')).not.toMatch(/Ushio|汐/)
  await expect(shielded.locator('[title*="Ushio"], [title*="Naoyuki"], [title*="Birth arc"]')).toHaveCount(0)
  const birth = page.locator('[data-node="after_story_1610"] .node-main strong')
  await expect(birth).toHaveText('Spoiler hidden', { useInnerText: true })
  expect((await shielded.allTextContents()).join(' ')).not.toMatch(/Birth arc/)
  const branchLink = page.locator('.chapter-reading #after_story_1720 a[href$="#after_story_1750"]')
  await guide.closeDrawer()
  const field = page.getByRole('combobox', { name: 'Search the guide' })
  const options = search.options
  for (const revealed of [false, true]) {
    if (revealed) await page.locator('.spoiler-banner button').click()
    await expect(guide.shield).toHaveAttribute('aria-pressed', String(!revealed))
    const title = revealed ? 'Birth arc' : 'Spoiler hidden'
    await expect(birth).toHaveText(title)
    await guide.openChapterReading()
    await expect(guide.reading.locator('#after_story_1610 h2')).toHaveText(title)
    await expect(branchLink).toHaveText(revealed ? 'Ushio' : 'Spoiler hidden')
    if (!revealed) {
      await expect(guide.reading).toContainText('Spoiler hidden')
      await expect(guide.reading).not.toContainText(/Ushio|汐|Birth arc|Naoyuki|直幸/)
      await expect(guide.reading.locator('[title*="Ushio"], [title*="Naoyuki"], [title*="Birth arc"]')).toHaveCount(0)
    }
    await page.keyboard.press('Escape')
    await expect(badgeCard).toContainText(revealed ? 'Ushio' : 'Spoiler hidden')
    if (revealed) {
      await guide.openNode('after_story_0810')
      for (const area of [badgeCard, guide.drawer]) {
        await expect(area).toContainText('Naoyuki')
        await expect(area).toContainText('Ushio')
      }
      await guide.closeDrawer()
    }
    await guide.openNode('after_story_0640')
    const ending = revealed ? 'Ushio Ending' : 'Spoiler hidden'
    await expect(guide.drawer.locator('a[href*="after_story_1860"]')).toHaveText(ending)
    await guide.closeDrawer()
    await search.open()
    await field.fill(ending)
    await expect(options.locator('.result-text').filter({ hasText: ending }).first()).toBeVisible()
    if (!revealed) {
      await expect(options.locator('.result-snippet').filter({ hasText: 'Spoiler hidden' }).first()).toBeVisible()
      await field.fill('Late game · Orb check')
      await expect(options.first().locator('.result-text')).toHaveText('Spoiler hidden')
      expect((await options.allTextContents()).join(' ')).not.toMatch(/(?:Naoyuki|Fuko|Kouko)’s Light Orb|Ushio/)
      await page.getByRole('button', { name: 'Group by route' }).click()
      await page.getByLabel('Sort results').selectOption('story')
      for (const term of ['Ushio', 'Naoyuki', 'Birth arc', '汐', '直幸']) {
        await field.fill(term)
        await expect(options.first()).not.toBeAttached()
      }
    }
    await field.press('Escape')
    await field.press('Escape')
  }
  await guide.toggleSpoilerShield()
  await expect(badgeCard).not.toContainText('Ushio')
  await companion.open('progress')
  const orbList = companion.panel.locator('details').filter({ has: page.locator('[data-orb-source]') })
  await orbList.locator('summary').click()
  await expect(orbList).toContainText('Spoiler hidden')
  await expect(orbList).not.toContainText('Fuko’s Light Orb')
  await guide.toggleSpoilerShield()
  await expect(orbList).toContainText('Fuko’s Light Orb')
  await guide.toggleSpoilerShield()
  await expect(orbList).not.toContainText('Fuko’s Light Orb')

  await guide.gotoChapter('en', 'fuuko', 'fuuko_0120')
  const readingCard = guide.reading.locator('#fuuko_0120')
  for (const area of [guide.chartCard('fuuko_0120'), guide.drawer, readingCard]) {
    if (area === readingCard) await guide.openChapterReading()
    await expect(area).toContainText('Fuko')
    await expect(area).not.toContainText('Spoiler hidden')
  }
  await guide.gotoChapter('en', 'misae', 'misae_0140')
  await expect(guide.drawer.locator('.ending-note-box')).toBeVisible()
  await guide.gotoChapter('en', 'after-story', 'after_story_1740')
  await expect(guide.drawer).toBeVisible()
  await expect(guide.drawer.locator('.ending-note-box')).toHaveCount(0)
  await guide.toggleSpoilerShield()
  await expect(guide.drawer.locator('.ending-note-box')).toBeVisible()
  await guide.toggleSpoilerShield()
  await expect(guide.drawer.locator('.ending-note-box')).toHaveCount(0)
})

test('the shield protects late conditions, endings and recaps only in AFTER STORY', async ({ guide, companion }) => {
  await guide.gotoChapter('en', 'fujibayashi', 'fujibayashi_0490')
  await expect(guide.drawer.locator('.ending-note-box')).toBeVisible()
  const titles = [
    ['after_story_1650', 'Previously reached Nagisa’s True Ending'],
    ['after_story_1740', 'Nagisa’s True Ending'],
    ['after_story_1770', 'School Life: spent a Light Orb for Fuko'],
  ]
  await guide.gotoChapter('en', 'after-story')
  for (const protectedMode of [true, false]) {
    if (!protectedMode) await guide.toggleSpoilerShield()
    for (const [id, title] of titles) {
      const expected = protectedMode ? 'Spoiler hidden' : title
      await expect(guide.chartCard(id).locator('strong')).toHaveText(expected)
      await guide.openNode(id)
      await expect(guide.drawer.locator('.drawer-title')).toContainText(expected)
      if (protectedMode) await expect(guide.drawer).not.toContainText(title)
      await guide.closeDrawer()
    }
    for (const id of ['0590', '1180', '1740', '1860']) {
      await guide.openNode('after_story_' + id)
      await expect(guide.drawer.locator('.ending-note-box')).toHaveCount(protectedMode ? 0 : 1)
      await guide.closeDrawer()
    }
    await guide.openChapterReading()
    for (const [id, title] of titles) {
      await expect(guide.reading.locator('#' + id + ' h2')).toHaveText(protectedMode ? 'Spoiler hidden' : title)
      if (protectedMode) await expect(guide.reading).not.toContainText(title)
    }
    await guide.openChapterReading()
    await companion.open('plan')
    await expect(companion.target('after_story_1740')).toContainText(protectedMode ? 'Spoiler hidden' : titles[1][1])
    if (protectedMode) for (const [, title] of titles) await expect(companion.panel).not.toContainText(title)
    await guide.closeDrawer()
  }
})
