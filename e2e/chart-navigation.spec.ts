import type { Page } from '@playwright/test'
import { test, expect } from './fixtures.ts'
import { assertCentered } from './chart-helpers.ts'
import { waitForHydration } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('chart region, tab stops, keyboard pan and drawer focus', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'nagisa')
  const viewport = page.locator('.viewport')
  await expect(viewport).toHaveAttribute('role', 'region')
  await expect(viewport).toHaveAttribute('aria-label')
  expect(
    await viewport.evaluate((element) => {
      const id = element.getAttribute('aria-describedby')
      return id && document.getElementById(id)?.textContent?.trim()
    }),
    'The flowchart region describes keyboard navigation',
  ).toBeTruthy()
  expect(await page.evaluate(() => document.documentElement.scrollHeight)).toBe(await page.evaluate(() => innerHeight))
  const checkDrawer = async () => {
    await expect(page.locator('div.drawer[role=dialog]')).toBeVisible()
    await expect(page.locator('aside[role=dialog]')).toHaveCount(0)
    await expect(page.locator('header:not(article *, aside *, main *, nav *, section *)')).toHaveCount(1)
    await guide.closeDrawer()
    await expect(guide.drawer).not.toBeAttached()
  }
  await companion.open()
  await expect(companion.panel).toBeVisible()
  await checkDrawer()

  const tabStops = await viewport.locator('.node button').evaluateAll((buttons) => {
    const active = buttons.filter((button) => button.tabIndex === 0)
    return {
      cards: new Set(active.map((button) => button.closest('.node'))).size,
      count: active.length,
      skipped: buttons.filter((button) => button.tabIndex === -1).length,
    }
  })
  expect(tabStops.cards).toBe(1)
  expect(tabStops.count <= 4 && tabStops.skipped > 100).toBeTruthy()
  const activeCard = viewport.locator('.node-main[tabindex="0"]')
  const firstId = await viewport
    .locator('[data-node]')
    .filter({ has: page.locator('.node-main[tabindex="0"]') })
    .getAttribute('data-node')
  const firstCard = guide.chartCard(firstId!).locator('.node-main')
  await viewport.focus()
  await page.keyboard.press('Tab')
  await expect(firstCard).toBeFocused()
  expect(
    await viewport.evaluate((element) => {
      const hint = document.getElementById(element.getAttribute('aria-describedby')!)!
      const rect = hint.getBoundingClientRect()
      const zoom = document.querySelector('.zoom')!.getBoundingClientRect()
      return (
        rect.width > 1 &&
        rect.height > 1 &&
        getComputedStyle(hint).clip === 'auto' &&
        rect.bottom <= zoom.top &&
        document.documentElement.scrollHeight === innerHeight
      )
    }),
    'Tab reveals the keyboard hint without overlapping zoom controls or extending the page',
  ).toBeTruthy()
  await page.keyboard.press('ArrowDown')
  await expect(viewport.locator('.node-main[tabindex="0"]:focus')).toBeVisible()
  await expect(firstCard).toHaveJSProperty('tabIndex', -1)
  await page.keyboard.press('Home')
  await expect(firstCard).toBeFocused()
  await page.keyboard.press('Enter')
  await expect(page.locator('.drawer-title')).toBeVisible()
  await checkDrawer()

  await page.setViewportSize({ width: 600, height: 900 })
  await companion.open()
  await expect(companion.panel).toBeVisible()
  await expect(page.locator('.zoom')).toBeHidden()
  await activeCard.focus()
  for (const key of ['ArrowDown', 'Home', 'End']) {
    const previous = await activeCard.elementHandle()
    await page.keyboard.press(key)
    expect(await previous.evaluate((button) => button.tabIndex), key).toBe(-1)
    expect(
      await viewport.evaluate((element) => {
        const card = element.querySelector('.node:has(.node-main:focus)')!.getBoundingClientRect()
        const bounds = element.getBoundingClientRect()
        const sheet = document.querySelector('.drawer')!.getBoundingClientRect()
        return (
          card.top >= bounds.top &&
          card.bottom <= Math.min(bounds.bottom, sheet.top) &&
          document.documentElement.scrollHeight === innerHeight
        )
      }),
      key + ' keeps the focused card visible above the mobile drawer',
    ).toBeTruthy()
  }
  await guide.closeDrawer()
})

test('vertical arrows never fall back to a sideways step', async ({ page, guide }) => {
  for (const [section, id] of [
    ['fuuko', 'fuuko_1700'],
    ['gunfight', 'gunfight_0830'],
  ]) {
    await guide.gotoChapter('en', section)
    const button = guide.chartCard(id).locator('.node-main')
    await button.focus()
    await page.keyboard.press('ArrowDown')
    await expect(button).toBeFocused()
  }
})

test('minimap and zoom keep the chart center in the uncovered desktop area', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'nagisa', 'nagisa_0690')
  await expect(guide.drawer).toBeFocused()
  await page.locator('.minimap').click()
  const centerError = () =>
    page.evaluate(() => {
      const chart = document.querySelector('.canvas')!.getBoundingClientRect()
      const left = document.querySelector('.viewport')!.getBoundingClientRect().left
      const right = document.querySelector('.drawer')!.getBoundingClientRect().left
      return Math.abs(chart.left + chart.width / 2 - (left + right) / 2)
    })
  await expect.poll(centerError).toBeLessThan(1)
  for (const [name, scale] of [
    ['Zoom in', '125%'],
    ['Zoom out', '100%'],
  ]) {
    await page.getByRole('button', { name, exact: true }).click()
    await expect(page.locator('.zoom-reset')).toHaveText(scale)
    await expect.poll(centerError).toBeLessThan(1)
  }
})

for (const [width, height] of [
  [1440, 900],
  [390, 844],
]) {
  test(`locate centers the selected card in the visible chart at ${width}px`, async ({ page, guide }) => {
    await page.setViewportSize({ width, height })
    const id = 'nagisa_0690'
    await guide.gotoChapter('zh', 'nagisa', id)
    await assertCentered(page, id)
    const card = guide.chartCard(id)
    const url = page.url()
    const historyLength = await page.evaluate(() => history.length)
    const cardWidth = await card.evaluate((el) => el.getBoundingClientRect().width)
    await page.locator('.viewport').evaluate((el) => el.scrollTo(0, 0))
    await expect(card).not.toBeInViewport()
    const locate = guide.drawer.getByRole('button', { name: '在流程图中定位' })
    const arrival = await card.locator('.arrival').elementHandle()
    await locate.click()
    await assertCentered(page, id, true)
    await expect(locate).toBeFocused()
    await expect(page).toHaveURL(url)
    expect(await page.evaluate(() => history.length)).toBe(historyLength)
    expect(await card.evaluate((el) => el.getBoundingClientRect().width)).toBe(cardWidth)
    await expect.poll(() => arrival!.evaluate((el) => el.isConnected)).toBe(false)
    await expect(card.locator('.arrival')).toBeAttached()
    if (width < 760) return

    await guide.openNode('nagisa_0010')
    await locate.click()
    await assertCentered(page, 'nagisa_0010', true)
    await guide.openNode('nagisa_0490')
    await expect(guide.chartCard('nagisa_0490')).toHaveClass(/focused/)
    await locate.click()
    await assertCentered(page, 'nagisa_0490', true)

    const right = 'nagisa_0820'
    await guide.gotoChapter('zh', 'nagisa', right)
    await assertCentered(page, right)
    const pane = page.locator('.viewport')
    const scrollWidth = () => pane.evaluate((el) => el.scrollWidth)
    const originalWidth = await scrollWidth()
    await pane.evaluate((el) => el.scrollTo(0, 0))
    await locate.click()
    await assertCentered(page, right, true)
    expect(await scrollWidth()).toBeGreaterThan(originalWidth)

    const edge = guide.chartCard(right)
    const left = () => edge.evaluate((el) => el.getBoundingClientRect().left)
    const centered = await left()
    await edge.hover()
    await page.mouse.wheel(-400, 0)
    await expect.poll(scrollWidth).toBe(originalWidth)
    await expect.poll(left).toBeCloseTo(centered + 400, 0)
  })
}

test('reading follows chapter fragments without the previous query', async ({ page, guide }) => {
  // A pending cross-chapter fragment must not pick up the previous chapter's query.
  await guide.gotoChapter('en', 'public/apr-20', 'apr20_0360')
  const chapterShell = await page.locator('.app').elementHandle()
  await guide.openChapterReading()
  await expect(page.locator('.chapter-reading #apr20_0360 h2')).not.toHaveCSS('user-select', 'none')
  await page.locator('.chapter-reading a[href="/en/guide/kotomi#kotomi_0010"]').click()
  await expect(page).toHaveURL('/en/guide/kotomi?node=kotomi_0010')
  await expect(guide.drawer).toBeVisible()
  expect(await chapterShell.evaluate((el) => el.isConnected)).toBeTruthy()

  await guide.gotoChapter('zh', 'public/apr-21', 'apr21_0600')
  await expect(guide.drawer.locator('.jump')).toHaveText('继续前往 · 美佐枝线 4月21日', { useInnerText: true })
  await guide.openChapterReading()
  const misaeLink = page.locator('.chapter-reading #apr21_0600 a[href="/zh/guide/misae#misae_0010"]')
  await expect(misaeLink).toHaveText('美佐枝线 4月21日', { useInnerText: true })
})

test('gunfight return focuses the original menu', async ({ guide }) => {
  await guide.gotoChapter('en', 'gunfight', 'gunfight_0200')
  await guide.chartCard('gunfight_0200').locator('.node-jump').click()
  await expect(guide.chartCard('gunfight_0180')).toHaveClass(/focused/)
})

test.describe(() => {
  test.use({ viewport: { width: 900, height: 768 } })

  test('chapter reading handles links and native disclosure events', async ({ page, guide }) => {
    await guide.gotoChapter('en', 'public/apr-18')
    await expect(page.locator('.tools > :not(.chapter-reading)')).toHaveCount(0)
    await guide.openChapterReading()
    await page.locator('#apr18_0290 a[href$="#apr18_0310"]').first().click()
    await expect(page.locator('.chapter-reading[open] #apr18_0310:focus')).toBeVisible()
    await page.locator('.chapter-reading header button').click()
    await expect(page.locator('.chapter-reading:not([open])')).toBeVisible()
    // Simulate native find-in-page expansion without a summary click.
    const chapterReading = page.locator('details.chapter-reading')
    await chapterReading.evaluate(
      (panel: HTMLDetailsElement) =>
        new Promise<void>((resolve) => {
          panel.addEventListener('toggle', () => resolve(), { once: true })
          panel.open = true
        }),
    )
    await page.keyboard.press('Escape')
    await expect(page.locator('.chapter-reading:not([open])')).toBeVisible()
    await chapterReading.evaluate((panel: HTMLDetailsElement) => {
      panel.open = true
      // Close before the queued native toggle reaches React.
      panel.querySelector<HTMLButtonElement>('header button')!.click()
    })
    await expect(page.locator('.chapter-reading:not([open]) summary:focus')).toBeVisible()
  })
})

test('deep links center cards at saved zoom across locales and drawer widths', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'intro')
  await page.evaluate(() => localStorage.setItem('clannad:zoom', '1.25'))
  await guide.gotoChapter('en', 'public/apr-20', 'apr20_0360')
  await expect(guide.drawer.getByRole('button', { name: 'Scroll into view' })).toBeVisible()
  await expect(page.locator('.zoom-reset').filter({ hasText: '125%' })).toBeVisible()
  await assertCentered(page, 'apr20_0360')
  await page.locator('.zoom-reset').click()
  await assertCentered(page, 'apr20_0360')
  await guide.switchLanguage('ja')
  await expect(guide.drawer.getByRole('button', { name: 'フローチャートで表示' })).toBeVisible()
  await assertCentered(page, 'apr20_0360')
  const beforeClose = await page.locator('.viewport').evaluate((el) => el.scrollTop)
  expect(beforeClose > 300).toBeTruthy()
  await guide.closeDrawer()
  await expect(guide.drawer).not.toBeAttached()
  expect(Math.abs((await page.locator('.viewport').evaluate((el) => el.scrollTop)) - beforeClose) < 3).toBeTruthy()
  await guide.gotoChapter('en', 'public/apr-14', 'fuuko_0800')
  await expect(page).toHaveURL('/en/guide/fuuko?node=fuuko_0800')
  await assertCentered(page, 'fuuko_0800')
  await page.goto('/en/guide/fuuko#fuuko_0800')
  await expect(page).toHaveURL('/en/guide/fuuko?node=fuuko_0800')
  await assertCentered(page, 'fuuko_0800')
  await expect(page.locator('.chapter-reading:not([open])')).toBeVisible()
  await guide.openChapterReading()
  await page.locator('.chapter-reading #fuuko_0800 a[data-chart]').click()
  await assertCentered(page, 'fuuko_0800')
  for (const width of [760, 761, 960, 1440]) {
    await page.setViewportSize({ width, height: 900 })
    await assertCentered(page, 'fuuko_0800')
    expect(await guide.drawer.evaluate((el) => el.clientWidth === innerWidth), 'Bottom sheet ends at 760px').toBe(
      width === 760,
    )
    if (width > 760) {
      expect(
        await guide.drawer.evaluate((el) => {
          const sheet = el.getBoundingClientRect()
          const book = document.querySelector('.book')!.getBoundingClientRect()
          return (
            getComputedStyle(el).position !== 'fixed' &&
            sheet.right === book.right &&
            sheet.top === book.top &&
            sheet.bottom === book.bottom
          )
        }),
        'Drawer shares the book row at ' + width + 'px',
      ).toBeTruthy()
    }
  }
})

test('horizontal arrows stay on the same row across branches', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'after-story')
  await guide.chartCard('after_story_0080').locator('.node-main').focus()
  await page.keyboard.press('ArrowRight')
  await expect(guide.chartCard('after_story_0080').locator('.node-main')).toBeFocused()
  await guide.chartCard('after_story_0130').locator('.node-main').focus()
  await page.keyboard.press('ArrowRight')
  await expect(guide.chartCard('after_story_0130').locator('.node-main')).toBeFocused()
  const violations = await page.locator('.node').evaluateAll((cards) => {
    const errors = []
    for (const card of cards) {
      const button = card.querySelector<HTMLButtonElement>('.node-main')!
      for (const key of ['ArrowLeft', 'ArrowRight']) {
        button.focus({ preventScroll: true })
        button.dispatchEvent(new KeyboardEvent('keydown', { key, bubbles: true, cancelable: true }))
        const next = document.activeElement!.closest('.node')!
        if (card.getBoundingClientRect().top !== next.getBoundingClientRect().top) {
          errors.push([card.getAttribute('data-node'), key, next.getAttribute('data-node')])
        }
      }
    }
    return errors
  })
  expect(violations).toEqual([])
})

for (const touch of [false, true]) {
  test.describe(touch ? 'mobile minimap' : 'desktop minimap', () => {
    test.use({
      hasTouch: touch,
      isMobile: touch,
      viewport: touch ? { width: 390, height: 844 } : { width: 1440, height: 900 },
    })
    test('pointer and keyboard move the viewport', async ({ page, guide }) => {
      await guide.gotoChapter('en', 'after-story')
      await checkMinimap(page, touch)
    })
  })
}

async function checkMinimap(page: Page, touch: boolean) {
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

test('answer drawers identify the histories for each applicable menu', async ({ guide }) => {
  for (const [lang, date, answer, count] of [
    ['en', '18', 'apr18_0310', 2],
    ['ja', '22', 'apr22_0540', 2],
    ['zh', '18', 'apr18_0320', 3],
  ] as const) {
    await guide.gotoChapter(lang, 'public/apr-' + date, answer)
    const headings = guide.drawer.locator('.menu-alternative:has(+ ol [aria-current])')
    await expect(headings).toHaveCount(count)
    expect(new Set(await headings.allTextContents()).size).toBe(count)
  }
})

test('gamebook retry prompts identify the menu return', async ({ guide }) => {
  const pill = guide.drawer.locator('header [data-card-kind="event"]')
  const returnBadge = guide.drawer.locator('header [data-return-to-menu]')
  await guide.gotoChapter('en', 'public/apr-20', 'apr20_0810')
  await expect(pill).toHaveText('Story Event')
  await expect(returnBadge).toHaveCount(0)
  const eventHeight = (await pill.boundingBox())!.height
  await guide.gotoChapter('en', 'public/apr-20', 'apr20_0410')
  await expect(pill).toHaveText('Story Event')
  await expect(returnBadge).toHaveText('Return to menu')
  expect(await returnBadge.locator('svg.lucide-rotate-ccw').boundingBox()).toMatchObject({ width: 13, height: 13 })
  expect((await returnBadge.boundingBox())!.height).toBe(eventHeight)
})

test('scroll updates only minimap viewport and hover re-renders only edges', async ({ page, guide }) => {
  type Fiber = {
    stateNode?: unknown
    child?: Fiber | null
    sibling?: Fiber | null
  }
  type FiberRoot = { current?: Fiber | null }
  type RenderCounts = {
    cards: number
    edges: number
    zoom: number
    minimap: number
    minimapStaticPaths: number
    minimapStaticRects: number
    minimapView: number
  }
  type BenchWindow = Window & {
    __REACT_DEVTOOLS_GLOBAL_HOOK__?: {
      supportsFiber: boolean
      inject: () => number
      onCommitFiberRoot: (_id: number, root: FiberRoot) => void
      onCommitFiberUnmount: () => void
      onPostCommitFiberRoot: () => void
    }
    __lastFiberRoot?: FiberRoot
    __chartRenderTracker?: {
      counts: RenderCounts
      reset: () => void
      onCommit: (root: FiberRoot) => void
    }
  }

  await page.addInitScript(() => {
    const win = window as BenchWindow
    win.__REACT_DEVTOOLS_GLOBAL_HOOK__ = {
      supportsFiber: true,
      inject: () => 1,
      onCommitFiberRoot: (_id, root) => {
        win.__lastFiberRoot = root
        win.__chartRenderTracker?.onCommit(root)
      },
      onCommitFiberUnmount: () => {},
      onPostCommitFiberRoot: () => {},
    }
  })

  await guide.gotoChapter('en', 'nagisa')
  await expect(page.locator('.minimap .minimap-view')).toBeVisible()
  await page.evaluate(() => document.fonts.ready)
  await page.evaluate(() => new Promise((resolve) => requestAnimationFrame(() => requestAnimationFrame(resolve))))

  await page.evaluate(() => {
    const win = window as BenchWindow
    const edgesSvg = document.querySelector('.canvas > svg')
    const zoom = document.querySelector('.zoom')
    const minimap = document.querySelector('.minimap')
    const minimapView = document.querySelector('.minimap .minimap-view')
    const nodes = new Set(document.querySelectorAll('.canvas .node'))
    const miniPaths = new Set(document.querySelectorAll('.minimap svg path'))
    const miniRects = new Set(document.querySelectorAll('.minimap svg rect:not(.minimap-view)'))
    const prevByNode = new WeakMap<Element, Fiber>()

    function snapshot(rootFiber: Fiber | null | undefined) {
      const stack: Fiber[] = rootFiber ? [rootFiber] : []
      while (stack.length) {
        const fiber = stack.pop()!
        if (fiber.stateNode instanceof Element) prevByNode.set(fiber.stateNode, fiber)
        if (fiber.sibling) stack.push(fiber.sibling)
        if (fiber.child) stack.push(fiber.child)
      }
    }

    const counts: RenderCounts = {
      cards: 0,
      edges: 0,
      zoom: 0,
      minimap: 0,
      minimapStaticPaths: 0,
      minimapStaticRects: 0,
      minimapView: 0,
    }

    function reset() {
      counts.cards = 0
      counts.edges = 0
      counts.zoom = 0
      counts.minimap = 0
      counts.minimapStaticPaths = 0
      counts.minimapStaticRects = 0
      counts.minimapView = 0
      snapshot(win.__lastFiberRoot?.current)
    }

    function onCommit(root: FiberRoot) {
      const stack: Fiber[] = root.current ? [root.current] : []
      while (stack.length) {
        const fiber = stack.pop()!
        const el = fiber.stateNode
        if (el instanceof Element && prevByNode.get(el) !== fiber) {
          prevByNode.set(el, fiber)
          if (el === edgesSvg) counts.edges++
          else if (el === zoom) counts.zoom++
          else if (el === minimap) counts.minimap++
          else if (el === minimapView) counts.minimapView++
          else if (nodes.has(el)) counts.cards++
          else if (miniPaths.has(el)) counts.minimapStaticPaths++
          else if (miniRects.has(el)) counts.minimapStaticRects++
        }
        if (fiber.sibling) stack.push(fiber.sibling)
        if (fiber.child) stack.push(fiber.child)
      }
    }

    win.__chartRenderTracker = { counts, reset, onCommit }
    snapshot(win.__lastFiberRoot?.current)
  })

  const scroll = await page.evaluate(async () => {
    const win = window as BenchWindow
    const viewport = document.querySelector<HTMLElement>('.viewport')!
    const minimapView = document.querySelector('.minimap .minimap-view')!
    const yBefore = Number(minimapView.getAttribute('y'))
    win.__chartRenderTracker!.reset()
    for (let step = 1; step <= 4; step++) {
      viewport.scrollTop = step * 200
      await new Promise((resolve) => requestAnimationFrame(() => requestAnimationFrame(resolve)))
    }
    return {
      yBefore,
      yAfter: Number(minimapView.getAttribute('y')),
      counts: { ...win.__chartRenderTracker!.counts },
    }
  })

  expect(scroll.yAfter).toBeGreaterThan(scroll.yBefore)
  expect(scroll.counts.minimapView).toBeGreaterThan(0)
  expect(scroll.counts.cards).toBe(0)
  expect(scroll.counts.edges).toBe(0)
  expect(scroll.counts.zoom).toBe(0)
  expect(scroll.counts.minimapStaticPaths).toBe(0)
  expect(scroll.counts.minimapStaticRects).toBe(0)

  const card = page.locator('.canvas .node').first()
  const highlighted = page.locator('.edge-path.is-highlighted')
  await page.evaluate(() => (window as BenchWindow).__chartRenderTracker!.reset())
  await card.dispatchEvent('mouseover')
  await expect(highlighted).not.toHaveCount(0)
  await card.dispatchEvent('mouseout')
  await expect(highlighted).toHaveCount(0)
  const counts = await page.evaluate(() => (window as BenchWindow).__chartRenderTracker!.counts)
  expect(counts.edges).toBeGreaterThan(0)
  expect(counts.cards).toBe(0)
  expect(counts.zoom).toBe(0)
  expect(counts.minimap).toBe(0)
  expect(counts.minimapStaticPaths).toBe(0)
  expect(counts.minimapStaticRects).toBe(0)
  expect(counts.minimapView).toBe(0)
})

test.describe(() => {
  test.use({ viewport: { width: 390, height: 844 } })

  test('search opens a route and date navigation scrolls the chart', async ({ page, guide, search }) => {
    await guide.gotoChapter('zh', 'intro')
    await search.open()
    await search.query('智代线')
    const first = search.options.first()
    await first.click()
    await expect(page).toHaveURL('/zh/guide/tomoyo')
    for (const size of [
      { width: 390, height: 844 },
      { width: 1360, height: 920 },
    ]) {
      await page.setViewportSize(size)
      await expect(page.locator('.zoom-fit')).toBeVisible()
      const dates = page.getByLabel('跳转到日期', { exact: true })
      await dates.selectOption({ label: '5月11日' })
      await page.waitForFunction(() => {
        const pane = document.querySelector('.viewport')!.getBoundingClientRect()
        const card = document.querySelector('[data-node=tomoyo_0480]')!.getBoundingClientRect()
        return card.top >= pane.top && card.bottom <= pane.bottom && card.left >= pane.left && card.right <= pane.right
      })
      await page.reload()
      await waitForHydration(page)
    }
    await guide.gotoChapter('zh', 'public/apr-24', 'apr24_0800')
    const drawer = guide.drawer
    await expect(drawer.locator('li[aria-current=true]')).toBeVisible()
    await drawer.locator('[data-target=apr24_0780]').click()
    await expect(page).toHaveURL((url) => url.href.endsWith('/apr-24?node=apr24_0780'))
  })
})
