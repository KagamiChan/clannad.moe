import messages from '../packages/web/messages/en.json' with { type: 'json' }
import { loadGuide } from '../scripts/planner/guide-loader.ts'
import { test, expect } from './fixtures.ts'
import { nodeIndex, waitForHydration } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

for (const width of [390, 1024, 1440]) {
  test(`My Guide retains progress while inspecting a card at ${width}px`, async ({ page, guide, companion }) => {
    await page.setViewportSize({ width, height: 844 })
    await guide.gotoChapter('zh', 'public/apr-18')
    await companion.open('progress')
    const list = companion.panel.locator('[data-orb-list]')
    await list.locator('summary').click()
    await guide.openNode('apr18_0010')
    const detail = page.locator('[data-node-sheet]')
    await expect(detail).toBeVisible()
    if (width < 1280) await expect(companion.panel).toBeHidden()
    else {
      await expect(companion.panel).toBeVisible()
      const a = await page.locator('.guide-sidebar').boundingBox()
      const b = await detail.boundingBox()
      expect(b!.x - (a!.x + a!.width)).toBeGreaterThanOrEqual(600)
      const map = await page.locator('.minimap').boundingBox()
      const zoom = await page.locator('.zoom').boundingBox()
      expect(zoom!.x + zoom!.width <= map!.x || map!.y + map!.height <= zoom!.y).toBeTruthy()
    }
    await detail.locator('.close').click()
    await expect(detail).not.toBeAttached()
    if (width === 390) {
      await expect(companion.panel).toBeHidden()
      await companion.open('progress')
    }
    await expect(list.getByRole('listitem').first()).toBeInViewport()
    if (width === 1440) {
      await guide.openNode('apr18_0010')
      await companion.tab('progress').press('Escape')
      await expect(detail).not.toBeAttached()
      await expect(list.getByRole('listitem').first()).toBeInViewport()
      await guide.openNode('apr18_0010')
      await companion.close()
      await expect(detail).toBeVisible()
      await page.locator('a[href="/zh/guide/public/apr-19"]:visible').first().click()
      await expect(page).toHaveURL(/apr-19$/)
      await expect(detail).not.toBeAttached()
      await companion.open('progress')
      await expect(list.getByRole('listitem').first()).toBeInViewport()
      await page.goBack()
      await expect(detail).toBeVisible()
      await expect(list.getByRole('listitem').first()).toBeInViewport()
    }
  })
}

test('date and selection pills have the same height in the drawer', async ({ guide }) => {
  await guide.gotoChapter('en', 'public/apr-14', 'apr14_0010')
  const date = await guide.drawer.locator('[data-card-kind="date"]').evaluate((el) => el.getBoundingClientRect().height)
  await guide.closeDrawer()
  await guide.openNode('apr14_0020')
  const selection = await guide.drawer
    .locator('[data-card-kind="selection"]')
    .evaluate((el) => el.getBoundingClientRect().height)
  expect(Math.abs(date - selection)).toBeLessThanOrEqual(1)
})

test('reused conditions identify their distinct destinations in the drawer', async ({ guide }) => {
  await guide.gotoChapter('en', 'gunfight')
  const titles = new Set<string>()
  for (const id of ['gunfight_0700', 'gunfight_0710']) {
    await guide.openNode(id)
    const title = guide.drawer.locator('.drawer-title')
    await expect(title).toHaveText(/\S+ · \S+/)
    titles.add(await title.innerText())
    await guide.closeDrawer()
  }
  expect(titles.size).toBe(2)
})

test.describe(() => {
  test.use({ serviceWorkers: 'block' })

  test('Save-Data defers menus and indexes until requested', async ({ page, guide }) => {
    await page.addInitScript(() => Object.defineProperty(navigator, 'connection', { value: { saveData: true } }))
    let release = () => {}
    const held = new Promise<void>((resolve) => {
      release = resolve
    })
    const requests: string[] = []
    await page.route(/\/assets\/(menus|node-index)-.*\.(?:js|json)$/, async (route) => {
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

  test('SSR deep links load the full node index only when save hints open', async ({ page, guide, companion }) => {
    const indexRequests: string[] = []
    page.on('request', (request) => {
      if (/\/assets\/node-index-.*\.(?:js|json)$/.test(new URL(request.url()).pathname))
        indexRequests.push(request.url())
    })

    await page.goto('/en/guide/nagisa?node=nagisa_0010')
    await waitForHydration(page)
    await expect(guide.drawer).toBeVisible()
    expect(indexRequests).toEqual([])

    await page.locator('.save-hints-btn').click()
    await expect(page.locator('.save-hints-btn')).toHaveAttribute('aria-pressed', 'true')
    await expect.poll(() => indexRequests.length).toBeGreaterThan(0)
    await expect(page.locator('.nav [data-save-count]').first()).toBeVisible()

    await companion.open()
    await expect(companion.panel).toBeVisible()
    await companion.openCatalog()
    await page.locator('[data-category=event]').click()
    await expect(page.locator('[data-pick-target]')).toHaveCount(14)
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
  await guide.drawer.locator('[data-target=after_story_0542]').click()
  await expect(page.locator('[data-node="after_story_0542"].focused')).toBeVisible()

  await guide.gotoChapter('zh', 'fuuko', 'fuuko_0090')
  await page.locator('.game-menu.referenced .menu-actions button').first().click()
  await focused('fuuko_0200')

  await guide.gotoChapter('zh', 'nagisa', 'nagisa_1630')
  await guide.drawer.locator('.menu-variants summary').click()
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
  await expect(back).toHaveAccessibleName(/\S/)
  await expect(forward).toHaveAccessibleName(/\S/)
  await expect(back).toBeDisabled()
  await expect(forward).toBeDisabled()
  const source = detail.locator('[data-target=apr20_0290]')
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
  await detail.locator('[data-target=apr21_0530]').click()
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
  const data = loadGuide()
  const nodes = data.buildNodeIndex('en')
  const menu = data.menuTable.menus[data.menuTable.nodes.apr20_0410.returnMenuId!]
  const labels = data.chunkValues('en', 'menus')
  const [retry, giveUp] = menu.choices.map((choice) => labels[choice.textId!])
  await expect(guide.drawer.locator('.replay')).toHaveAccessibleName(`1 ${retry} · ${nodes.apr20_0370.text}`)
  await expect(guide.drawer.locator('.continue')).toHaveAccessibleName(
    `2 ${giveUp} · ${messages.ui_continue_to} · ${nodes.apr20_0800.text}`,
  )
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
      await expect(guide.drawer.locator('.replay')).toHaveAccessibleName(/^\D/)
      await expect(guide.drawer.locator('.continue')).toHaveAttribute('data-target', 'apr20_0800')
    } finally {
      release()
    }
  })
})

test.describe(() => {
  test.use({ serviceWorkers: 'block', expectedConsoleError: /ERR_FAILED|Failed to fetch/ })

  test('retrying a failed index preserves the node URL', async ({ page, guide }) => {
    await guide.gotoChapter('zh', 'public/apr-20')
    await expect(page.locator('.node').first()).toBeVisible()
    let failed = false
    const nodeIndexChunk = /\/assets\/node-index-[^/]+\.(?:js|json)/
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
    await page.unroute(nodeIndexChunk)
    await page.locator('.load-error button').click()
    await expect(guide.drawer.locator('.drawer-title')).toHaveText(/\S/)
    await expect(page).toHaveURL(failedUrl)
    await expect(page.locator('.load-error')).toHaveCount(0)
  })
})

test('AFTER STORY badges and references link to named targets', async ({ page, guide, search, companion }) => {
  await guide.gotoChapter('en', 'after-story', 'after_story_0810')
  const badgeCard = guide.chartCard('after_story_0810')
  await expect(badgeCard).toBeVisible()
  await expect(guide.drawer).toBeVisible()
  const birth = page.locator('[data-node="after_story_1610"] .node-main strong')
  const branchLink = page.locator('.chapter-reading #after_story_1720 a[href$="#after_story_1750"]')
  await guide.closeDrawer()
  const field = page.getByRole('combobox', { name: 'Search the guide' })
  const options = search.options
  await expect(birth).toHaveText(/\S/)
  const title = await birth.innerText()
  await guide.openChapterReading()
  await expect(guide.reading.locator('#after_story_1610 h2')).toHaveText(title)
  await expect(branchLink).toHaveAccessibleName(/\S/)
  await page.keyboard.press('Escape')
  await guide.openNode('after_story_0810')
  const badges = badgeCard.locator('.node-badges [title] > span')
  await expect(badges).toHaveCount(4)
  await expect(guide.drawer.locator('.drawer-title + div [title] > span')).toHaveText(await badges.allInnerTexts())
  await guide.closeDrawer()
  await guide.openNode('after_story_0640')
  const link = guide.drawer.locator('a[href*="after_story_1860"]')
  await expect(link).toHaveAccessibleName(/\S/)
  const ending = await link.innerText()
  await guide.closeDrawer()
  await search.open()
  await field.fill(ending)
  await expect(options.locator('.result-text').filter({ hasText: ending }).first()).toBeVisible()
  await field.press('Escape')
  await field.press('Escape')
  await companion.open('progress')
  const orbList = companion.panel.locator('[data-orb-list]')
  await orbList.locator('summary').click()
  await expect(orbList.getByRole('listitem')).toHaveCount(14)
  await expect(orbList.getByRole('checkbox')).toHaveCount(0)
  await expect(orbList.getByRole('button').first()).toBeVisible()

  await guide.gotoChapter('en', 'fuuko', 'fuuko_0120')
  const choice = nodeIndex('en').fuuko_0120.text
  await expect(guide.chartCard('fuuko_0120').locator('strong:visible')).toContainText(choice, { useInnerText: true })
  await expect(guide.drawer.locator('.drawer-title:visible')).toContainText(choice, { useInnerText: true })
  await guide.openChapterReading()
  await expect(guide.reading.locator('#fuuko_0120 h2:visible')).toContainText(choice, { useInnerText: true })
  await guide.gotoChapter('en', 'misae', 'misae_0140')
  await expect(guide.drawer.locator('.ending-note-box')).toBeVisible()
  await guide.gotoChapter('en', 'after-story', 'after_story_1740')
  await expect(guide.drawer).toBeVisible()
  await expect(guide.drawer.locator('.ending-note-box')).toBeVisible()
})

test('AFTER STORY shows late conditions, ending notes and recaps', async ({ guide, companion }) => {
  await guide.gotoChapter('en', 'fujibayashi', 'fujibayashi_0490')
  await expect(guide.drawer.locator('.ending-note-box')).toBeVisible()
  const titles = new Map<string, string>()
  await guide.gotoChapter('en', 'after-story')
  for (const id of ['after_story_1650', 'after_story_1740', 'after_story_1770']) {
    const heading = guide.chartCard(id).locator('strong')
    await expect(heading).toHaveText(/\S/)
    const title = await heading.innerText()
    titles.set(id, title)
    await guide.openNode(id)
    await expect(guide.drawer.locator('.drawer-title')).toContainText(title)
    await guide.closeDrawer()
  }
  for (const id of ['0590', '1180', '1740', '1860']) {
    await guide.openNode('after_story_' + id)
    await expect(guide.drawer.locator('.ending-note-box')).toHaveCount(1)
    await guide.closeDrawer()
  }
  await guide.openChapterReading()
  for (const [id, title] of titles) {
    await expect(guide.reading.locator('#' + id + ' h2')).toHaveText(title)
  }
  await guide.openChapterReading()
  await companion.open('plan')
  await companion.openCatalog()
  await expect(companion.target('after_story_1740')).toContainText(titles.get('after_story_1740')!)
  await guide.closeDrawer()
})

test('Shift+Tab keeps focused controls unobstructed in chapter reading and My Guide drawer', async ({
  page,
  guide,
  companion,
}) => {
  test.slow()
  const OUTLINE_MARGIN = 4

  async function assertReverseTabUnobstructed(
    headerSelector: string,
    bodySelector: string,
    maxSteps: number,
  ): Promise<string[]> {
    const visited: string[] = []
    const violations: string[] = []

    for (let step = 0; step < maxSteps; step++) {
      await page.keyboard.press('Shift+Tab')
      const state = await page.evaluate(
        ({ headerSel, bodySel, margin }) => {
          const active = document.activeElement
          const header = document.querySelector(headerSel)
          const body = document.querySelector(bodySel)
          if (!active || !header || !body) return { inside: false }
          if (!body.contains(active)) return { inside: false }
          const aRect = active.getBoundingClientRect()
          const hRect = header.getBoundingClientRect()
          const bRect = body.getBoundingClientRect()
          const label = (active.textContent ?? '').trim().slice(0, 60)
          return {
            inside: true,
            label,
            tag: active.tagName.toLowerCase(),
            aTop: aRect.top,
            aBottom: aRect.bottom,
            hBottom: hRect.bottom,
            bTop: bRect.top,
            bBottom: bRect.bottom,
            obscuredByHeader: aRect.top - margin < hRect.bottom - 0.5,
            clippedBottom: aRect.height <= bRect.height && aRect.bottom > bRect.bottom + 0.5,
          }
        },
        { headerSel: headerSelector, bodySel: bodySelector, margin: OUTLINE_MARGIN },
      )
      if (!state.inside) break
      visited.push(`${state.tag}:${state.label}`)
      if (state.obscuredByHeader || state.clippedBottom) {
        violations.push(JSON.stringify(state))
      }
    }

    expect(visited.length).toBeGreaterThan(0)
    expect(violations).toEqual([])
    return visited
  }

  // 1. ChapterReading on /en/guide/public/apr-20
  await guide.gotoChapter('en', 'public/apr-20')
  await guide.openChapterReading()
  const readingBody = page.locator('.chapter-reading .chapter-reading-body')
  await expect(readingBody).toBeVisible()
  const lastLink = readingBody.locator('a[href]').last()
  await lastLink.scrollIntoViewIfNeeded()
  await lastLink.focus()
  const readingVisited = await assertReverseTabUnobstructed(
    '.chapter-reading header',
    '.chapter-reading .chapter-reading-body',
    60,
  )
  expect(readingVisited.length).toBeGreaterThan(10)

  // Local fragment click scrolls target <li> below fixed header without hiding heading
  const localFragment = readingBody.locator('a[href^="#"]:not([data-chart])').first()
  const fragmentHref = await localFragment.getAttribute('href')
  expect(fragmentHref).toBeTruthy()
  await localFragment.click()
  const targetId = fragmentHref!.slice(1)
  const fragmentCheck = await page.evaluate((id) => {
    const header = document.querySelector('.chapter-reading header')!
    const li = document.getElementById(id)!
    const h2 = li.querySelector('h2')!
    const hRect = header.getBoundingClientRect()
    const liRect = li.getBoundingClientRect()
    const h2Rect = h2.getBoundingClientRect()
    return {
      focused: document.activeElement === li,
      liBelowHeader: liRect.top >= hRect.bottom - 0.5,
      h2BelowHeader: h2Rect.top >= hRect.bottom - 0.5,
    }
  }, targetId)
  expect(fragmentCheck).toEqual({ focused: true, liBelowHeader: true, h2BelowHeader: true })
  await page.locator('.chapter-reading header button').click()

  // 2. My Guide drawer: Plan tab & Progress tab
  await companion.open('plan')
  await companion.openCatalog()
  const sheetBodySelector = '.companion-panel .overflow-auto'
  const tabHeaderSelector = '.companion-panel > div:first-child'
  await expect(companion.panel.locator('[data-pick-target]').first()).toBeVisible()

  const lastPlanControl = page.locator(sheetBodySelector).locator('button, a, input, select, summary').last()
  await lastPlanControl.scrollIntoViewIfNeeded()
  await lastPlanControl.focus()
  const planVisited = await assertReverseTabUnobstructed(tabHeaderSelector, sheetBodySelector, 80)
  expect(planVisited.length).toBeGreaterThan(5)

  // Verify programmatic scroll reset via companionBody when switching tabs
  await page.locator(sheetBodySelector).evaluate((el) => {
    el.scrollTop = 240
  })
  expect(await page.locator(sheetBodySelector).evaluate((el) => el.scrollTop)).toBeGreaterThan(0)
  await companion.tab('progress').click()
  await expect(companion.orbSummary).toBeVisible()
  expect(await page.locator(sheetBodySelector).evaluate((el) => el.scrollTop)).toBe(0)

  // Exercise reverse tabbing across the expanded collection.
  await companion.panel.locator('[data-orb-list] summary').click()
  const lastProgressControl = page.locator(sheetBodySelector).locator('button, a, input, select, summary').last()
  await lastProgressControl.scrollIntoViewIfNeeded()
  await lastProgressControl.focus()
  const progressVisited = await assertReverseTabUnobstructed(tabHeaderSelector, sheetBodySelector, 80)
  expect(progressVisited.length).toBeGreaterThan(14)

  // 3. 200% browser zoom check (via CSS zoom = 2) on both ChapterReading and My Guide drawer
  await page.evaluate(() => {
    document.documentElement.style.zoom = '2'
  })
  const zoomScroll = await page.locator(sheetBodySelector).evaluate((el) => ({
    scrollHeight: el.scrollHeight,
    clientHeight: el.clientHeight,
  }))
  expect(zoomScroll.scrollHeight).toBeGreaterThan(zoomScroll.clientHeight)
  await lastProgressControl.scrollIntoViewIfNeeded()
  await lastProgressControl.focus()
  await assertReverseTabUnobstructed(tabHeaderSelector, sheetBodySelector, 40)

  await guide.closeDrawer()
  await guide.openChapterReading()
  await lastLink.scrollIntoViewIfNeeded()
  await lastLink.focus()
  await assertReverseTabUnobstructed('.chapter-reading header', '.chapter-reading .chapter-reading-body', 30)
  await page.locator('.chapter-reading header button').click()

  // Reset zoom and verify mobile viewport (<= 760px)
  await page.evaluate(() => {
    document.documentElement.style.zoom = ''
  })
  await page.setViewportSize({ width: 390, height: 844 })
  await companion.open('plan')
  await companion.openCatalog()
  await expect(companion.panel.locator('[data-pick-target]').first()).toBeVisible()
  const mobileScroll = await page.locator(sheetBodySelector).evaluate((el) => ({
    scrollHeight: el.scrollHeight,
    clientHeight: el.clientHeight,
  }))
  expect(mobileScroll.clientHeight).toBeGreaterThan(100)
  expect(mobileScroll.scrollHeight).toBeGreaterThan(mobileScroll.clientHeight)
  const lastMobilePlan = page.locator(sheetBodySelector).locator('button, a, input, select, summary').last()
  await lastMobilePlan.scrollIntoViewIfNeeded()
  await lastMobilePlan.focus()
  await assertReverseTabUnobstructed(tabHeaderSelector, sheetBodySelector, 40)
})
