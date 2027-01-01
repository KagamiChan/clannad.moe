import { test, expect } from './fixtures.ts'
import { nodeIndex } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('route notes expand and navigate to the selected condition', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-14')
  await companion.open()
  await companion.panel.locator('[data-recommend-target=misae_0140]').click()
  await expect(companion.active).toHaveAttribute('data-active-target', 'misae_0140')
  const notes = companion.notes
  await expect(notes).not.toHaveAttribute('open')
  await notes.locator('summary').click()
  await expect(notes).toHaveAttribute('open')
  const link = notes.locator('a').first()
  const destination = new URL(await link.evaluate((anchor) => (anchor as HTMLAnchorElement).href))
  await link.click()
  await expect(page).toHaveURL(destination.href)
  await expect(guide.chartCard(destination.searchParams.get('node')!)).toHaveClass(/focused/)
})

test('a reading bookmark survives a language and goal change without recording an answer', async ({
  page,
  guide,
  companion,
}) => {
  await page.setViewportSize({ width: 390, height: 844 })
  const id = 'apr18_0290'
  await guide.gotoChapter('zh', 'public/apr-18', id)
  const pin = guide.drawer.locator('[data-reading-bookmark]')
  await expect(pin).toHaveAttribute('aria-pressed', 'false')
  await pin.press('Enter')
  await expect(pin).toHaveAttribute('aria-pressed', 'true')
  await guide.gotoChapter('en', 'misae')
  await companion.open()
  const resume = companion.panel.locator('[data-open-bookmark]')
  await expect(resume).toContainText(nodeIndex('en')[id].text)
  await companion.pickTarget('kotomi_0950')
  await expect(companion.active.locator('[data-route-start]')).toBeVisible()
  const state = () =>
    page.evaluate(() =>
      ['plannerHistory', 'progress', 'plannerChecklist', 'plannerTarget'].map((name) =>
        localStorage.getItem('clannad:' + name),
      ),
    )
  const before = await state()
  await resume.click()
  await expect(companion.panel).not.toBeVisible()
  await expect(guide.drawer).not.toBeVisible()
  await expect(guide.chartCard(id)).toHaveClass(/focused/)
  await expect(guide.chartCard(id)).toBeInViewport({ ratio: 1 })
  await guide.openNode(id)
  await expect(pin).toHaveAttribute('aria-pressed', 'true')
  await guide.closeDrawer()
  await companion.open()
  await companion.panel.locator('[data-clear-bookmark]').press('Enter')
  await expect(resume).not.toBeAttached()
  await expect(companion.change).toBeFocused()
  expect(await state()).toEqual(before)
  await page.reload()
  await companion.open()
  await expect(resume).not.toBeAttached()
})

for (const width of [390, 1280]) {
  test(`reading three decisions and checking a missing option keeps the chart at ${width}px`, async ({
    page,
    guide,
    companion,
  }) => {
    await page.setViewportSize({ width, height: 844 })
    await page.emulateMedia({ reducedMotion: 'reduce' })
    await guide.gotoChapter('zh', 'public/apr-18')
    const chart = page.locator('.viewport')
    const question = guide.chartCard('apr18_0290')
    const button = question.locator('.node-main')
    await button.focus()
    await expect(button).toHaveAttribute('tabindex', '0')
    await question.evaluate((el) => {
      el.scrollIntoView({ block: 'start', inline: 'center' })
      el.closest('.viewport')!.scrollBy(-110, -23)
    })
    const view = () =>
      chart.evaluate((el) => [el.scrollLeft, el.scrollTop, el.querySelector<HTMLElement>('.canvas')!.style.transform])
    const before = await view()
    await companion.open()
    await companion.pickTarget('kotomi_0950')
    const nearby = companion.active.locator('[data-plan-nearby]')
    const labels = nodeIndex('zh')
    for (const id of ['apr18_0300', 'apr18_0370', 'apr18_0380', 'apr18_0400']) {
      await expect(nearby).toContainText(labels[id].text)
    }
    await expect(nearby.locator('button').last()).toBeInViewport({ ratio: 1 })
    await expect(companion.active.locator('[data-plan-checklist]')).not.toHaveAttribute('open')
    const record = () =>
      page.evaluate(() =>
        ['plannerHistory', 'progress', 'plannerChecklist'].map((name) => localStorage.getItem('clannad:' + name)),
      )
    const initial = await record()
    if (width <= 760) await companion.active.locator('[data-view-chart]').click()
    else await guide.closeDrawer()
    for (const id of ['apr18_0370', 'apr18_0380']) {
      await expect(guide.chartCard(id)).toHaveAttribute('data-planner-node', 'free')
      await expect(page.locator(`[data-from=apr18_0360][data-to=${id}]`)).toHaveAttribute('data-planner-edge', 'path')
    }
    await guide.openNode('apr18_0290')
    await expect(guide.drawer.locator('[data-plan-answer=apr18_0300]').first()).toBeVisible()
    const tabs = guide.drawer.getByRole('tab')
    await tabs.nth(1).click()
    const menu = guide.drawer.locator('.menu-block.current:visible')
    await expect(menu.locator('[data-plan-answer], [data-plan-earlier]')).toHaveCount(0)
    await expect(menu.locator('a[href*="apr15_0160"]')).toBeVisible()
    await tabs.first().click()
    const help = menu.locator('[data-plan-earlier]')
    await expect(menu.locator('a[href*="apr15_0160"]')).toBeHidden()
    await help.locator('summary').click()
    await expect(menu.locator('a[href*="apr15_0160"]')).toHaveCount(1)
    await expect(help.locator('a[href*="apr17_0440"]')).toBeVisible()
    await expect(help.locator('a[href*="apr17_0240"]')).toBeInViewport({ ratio: 1 })
    await help.locator('a[href*="apr15_0160"]').click()
    await expect(guide.drawer.locator('[aria-current]').first()).toBeVisible()
    await guide.back.click()
    await expect(help).toBeVisible()
    await guide.closeDrawer()
    await expect.poll(view).toEqual(before)
    await guide.openNode('apr18_0360')
    await expect(guide.drawer.locator('[data-plan-answer]')).toHaveCount(2)
    expect(await record()).toEqual(initial)
  })
}

test('chart overlay follows the target and can be hidden and restored', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-14')
  await companion.open()
  const active = companion.active
  const changeTarget = companion.change
  const overlayToggle = active.locator('[data-planner-overlay-toggle]')
  const pill = page.locator('.planner-target-pill')
  await companion.pickTarget('fuuko_1700')
  await companion.openChecklist()
  await expect(active.locator('[data-plan-step] [data-plan-node=apr23_0940]')).toBeVisible()
  await expect(active.locator('[data-plan-node=fuuko_0200], [data-plan-node=fuuko_0500]')).toHaveCount(0)
  await active.locator('[data-plan-step] [data-plan-node=apr18_0350]').click()
  const keyCard = page.locator('.node.focused[data-node=apr18_0350][data-planner-node=critical]')
  await expect(keyCard.locator('.lucide-key-round')).toBeVisible()
  const pathCard = page.locator('[data-node=apr18_0330][data-planner-node=path]')
  await expect(pathCard).toBeVisible()
  await expect(pathCard.locator('.lucide-route')).toBeVisible()
  await expect(pathCard).toHaveCSS('outline-style', 'dotted')
  await expect(page.locator('[data-planner-node=critical]:not([data-card-kind=option])')).toHaveCount(0)
  await companion.body.evaluate((el) => el.scrollTo(0, el.scrollHeight))
  expect(await companion.body.evaluate((el) => el.scrollTop)).toBeGreaterThan(0)
  await pill.locator('button').first().click()
  await expect(companion.body).toHaveJSProperty('scrollTop', 0)
  await expect(overlayToggle).toHaveAttribute('aria-pressed', 'true')
  await overlayToggle.click()
  await expect(pill).toHaveCount(0)
  await expect(page.locator('[data-planner-node], [data-planner-edge]')).toHaveCount(0)
  await overlayToggle.click()
  await expect(pill).toBeVisible()
  await expect(keyCard).toBeVisible()
  await changeTarget.click()
  await companion.pickTarget('tomoyo_0470')
  await companion.openChecklist()
  await expect(page.locator('[data-plan-step] [data-plan-node=apr15_0120]')).toBeVisible()
  await changeTarget.click()
})

test('blocked target pivots to a conditional plan with linked route notes and beacon focus ring', async ({
  page,
  guide,
  companion,
}) => {
  await guide.gotoChapter('en', 'public/apr-14')
  await companion.open()
  const active = companion.active
  await companion.pickTarget('after_story_0590')
  await expect(page.locator('.planner-panel[data-plan-status=blocked]')).toBeVisible()
  const banner = companion.status
  await expect(banner).toHaveText(/\S/)
  await expect(page.locator('[data-plan-history], [data-plan-step]')).toHaveCount(0)
  await page.locator('[data-plan-unlock] summary').click()
  await expect(page.locator('[data-plan-pivot=nagisa_2010]')).toBeVisible()
  await page.locator('[data-plan-pivot=misae_0140]').click()
  await expect(active).toHaveAttribute('data-active-target', 'misae_0140')
  await expect(page.locator('.planner-panel[data-plan-status=conditional]')).toBeVisible()
  const decisions = companion.steps
  await expect(decisions).toHaveCount(31)
  await expect(banner).toContainText('31')
  const freeNote = active.locator('section:has([data-plan-step]) > p')
  await expect(freeNote).toHaveCount(0)
  await expect(page.locator('[data-plan-history]')).toHaveCount(0)
  await companion.openChecklist()
  const step = page.locator('[data-plan-step=critical] [data-plan-node=misae_0030]')
  const plannerLabels = nodeIndex('en')
  const notes = companion.notes
  await notes.locator('summary').click()
  await notes.locator('[data-plan-node=apr18_0260]').click()
  await expect(page.locator('.node.focused[data-node=apr18_0260]')).toBeVisible()
  await expect(companion.panel, 'Desktop keeps My Guide open when jumping to a step').toHaveCount(1)
  expect((await step.innerText()).trim()).toBe(plannerLabels.misae_0030.text)
  await expect(page.locator('[data-plan-target]')).toHaveCount(0)
  await expect(
    page.locator('.planner-panel [aria-pressed]:not([data-planner-overlay-toggle]):not([data-plan-completion])'),
  ).toHaveCount(0)
  await expect(active).toHaveAttribute('data-active-target', 'misae_0140')
  await expect(page.locator('[data-plan-step=free]')).toHaveCount(0)
  await expect(active.locator('[data-plan-step=recommended] [data-plan-node=apr14_0040]')).toBeVisible()
  await expect(active.locator('[data-plan-node=apr14_0050]')).toHaveCount(0)
  await expect(decisions.locator('[data-plan-node=misae_0040], strong')).toHaveCount(0)
  await expect(decisions.locator('a')).toHaveCount(await decisions.count())
  expect((await decisions.allInnerTexts()).join(' ')).not.toContain('✕')
  await step.click()
  await expect(page.locator('.node[data-node=misae_0040][data-planner-node=trap]')).toBeVisible()
  const trapButton = page.locator('[data-node=misae_0040][data-planner-node=trap] .node-main')
  await expect(trapButton.locator('.sr-only')).toHaveText(/\S/)
  await expect(trapButton).toContainText(plannerLabels.misae_0040.text, { useInnerText: true })
  await expect(page).toHaveURL('/en/guide/misae?node=misae_0030')
  await expect(page.locator('.node.focused[data-node=misae_0030][data-planner-node=critical]')).toBeVisible()
  await page.waitForFunction(() => {
    const card = document.querySelector('.node.focused')
    if (!card) return false
    const style = getComputedStyle(card)
    if (!style.getPropertyValue('--beacon').trim()) return false
    const probe = document.createElement('span')
    probe.style.color = 'var(--beacon)'
    card.append(probe)
    const beaconColor = getComputedStyle(probe).color
    probe.remove()
    return (
      style.opacity === '1' &&
      Number(style.zIndex) > 2 &&
      style.boxShadow.includes('rgb(255, 255, 255)') &&
      style.boxShadow.includes(beaconColor)
    )
  })
  // Opening a card keeps the ordinary detail. The chapter header still leads back to the plan.
  await guide.openNode('misae_0030')
  await expect(guide.drawer.locator('[data-start-plan], .back-to-companion')).toHaveCount(0)
  await expect(guide.drawer.locator('[data-plan-answer=misae_0030]').first()).toBeVisible()
  await page.locator('.planner-target-pill button').first().click()
  await expect(companion.panel).toBeVisible()
})

test('planner overlay edges clear without layout shift and fit tablet and mobile viewports', async ({
  page,
  guide,
  companion,
}) => {
  await guide.gotoChapter('en', 'public/apr-14')
  await companion.open()
  const active = companion.active
  const overlayToggle = active.locator('[data-planner-overlay-toggle]')
  const pill = page.locator('.planner-target-pill')
  await companion.pickTarget('misae_0140')
  await companion.openChecklist()
  await page.locator('[data-plan-step=critical] [data-plan-node=misae_0030]').click()
  await expect(page).toHaveURL('/en/guide/misae?node=misae_0030')
  const trapCard = guide.chartCard('misae_0040')
  const trapButton = page.locator('[data-node=misae_0040][data-planner-node=trap] .node-main')
  const pathEdge = page.locator('[data-planner-edge=path]').first()
  const trapEdge = page.locator('[data-planner-edge=trap]').first()
  await expect(active.locator('[data-view-chart]')).toBeHidden()
  await companion.close()
  await expect(companion.panel).toBeHidden()
  await expect(page.locator('[data-node-sheet]')).toHaveCount(0)
  await expect(page).toHaveURL('/en/guide/misae?node=misae_0030')
  await expect(trapButton).toBeVisible()
  await companion.open()
  await expect(pathEdge).toBeAttached()
  await expect(trapEdge).toBeAttached()
  await expect(pathEdge).toHaveAttribute('stroke-width', '2.8')
  await expect(trapEdge).toHaveAttribute('stroke-dasharray', '5 4')
  const trapLayout = () =>
    trapCard.evaluate((el: HTMLElement) => [el.offsetLeft, el.offsetTop, el.offsetWidth, el.offsetHeight])
  const highlightedLayout = await trapLayout()
  await overlayToggle.click()
  await expect(trapButton).toHaveCount(0)
  expect(await trapLayout()).toEqual(highlightedLayout)
  await expect(pill).toHaveCount(0)
  await expect(overlayToggle).toHaveAttribute('aria-pressed', 'false')
  await expect(page.locator('[data-planner-node], [data-planner-edge]')).toHaveCount(0)

  await expect(active, 'target survives cross-chapter navigation').toHaveAttribute('data-active-target', 'misae_0140')
  for (const [width, height] of [
    [820, 900],
    [390, 844],
  ]) {
    await page.setViewportSize({ width, height })
    await companion.open('plan')
    await expect(page.locator('.planner-panel')).toBeVisible()
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(width)
  }
})

test('leaving an on-route chapter for Introduction hides nearby choices and restores them on return', async ({
  page,
  guide,
  companion,
}) => {
  const nearby = companion.active.locator('[data-plan-nearby]')
  const routeStart = companion.active.locator('[data-route-start]')

  await guide.gotoChapter('en', 'intro')
  await companion.open()
  await companion.pickTarget('nagisa_1710')
  await expect(routeStart).toBeVisible()
  await expect(nearby).toHaveCount(0)

  await routeStart.click()
  await expect(page).toHaveURL(/\/en\/guide\/public\/apr-14\?node=/)
  await expect(nearby).toBeVisible()
  await expect(routeStart).toHaveCount(0)

  await page.goBack()
  await expect(page).toHaveURL(/\/en\/guide\/intro$/)
  await expect(routeStart).toBeVisible()
  await expect(nearby).toHaveCount(0)

  await page.goForward()
  await expect(page).toHaveURL(/\/en\/guide\/public\/apr-14\?node=/)
  await expect(nearby).toBeVisible()
  await expect(routeStart).toHaveCount(0)
})
