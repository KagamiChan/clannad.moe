import { auditGeometry } from '../scripts/web/geometry.ts'
import type { Page } from '@playwright/test'
import { readFileSync } from 'node:fs'
import { loadGuide } from '../scripts/planner/guide-loader.ts'
import { boundMenus } from '@clannad/core/menu-table'
import type { GuidePage } from './pages/guide.ts'
import { test, expect } from './fixtures.ts'

const saveHints = process.env.SAVE_HINTS === '1'
const { menuTable, owners, sections: graphs } = loadGuide()
const sections = [...graphs.keys()]
const stress = ['public/apr-14', 'public/apr-15', 'public/apr-24', 'misae', 'kotomi', 'nagisa', 'fuuko', 'after-story']
const menuOrders = boundMenus(menuTable).flatMap((menu) => {
  if (menu.role !== 'live-choice') return []
  const edges = graphs.get(owners.get(menu.parentId)!)!.edges
  const expected = [...menu.choices]
    .sort((a, b) => a.index - b.index)
    .flatMap((choice) => {
      if (choice.nodeId) return [choice.nodeId]
      if (choice.outcome?.kind !== 'exit') return []
      return edges
        .filter((edge) => edge.from === menu.parentId && !menu.choiceNodes.includes(edge.to))
        .map((edge) => edge.to)
    })
  if (expected.length < 2) return []
  return [{ parentId: menu.parentId, expected }]
})

const viewports: Array<{ name: string; width: number; height: number; touch: boolean }> = [
  { name: 'desktop', width: 1440, height: 900, touch: false },
  { name: 'tablet', width: 820, height: 1180, touch: true },
  { name: 'mobile', width: 390, height: 844, touch: true },
]

// With hints enabled every navigation also loads the planner and save-point data.
const batchSize = saveHints ? 6 : 12

for (const { name, width, height, touch } of viewports) {
  test.describe(name, () => {
    test.use({ viewport: { width, height }, hasTouch: touch, isMobile: touch, deviceScaleFactor: 1 })
    for (const lang of ['zh', 'en', 'ja']) {
      const chapters = process.env.FULL_CHART === '1' || (lang === 'zh' && name !== 'tablet') ? sections : stress
      for (let start = 0; start < chapters.length; start += batchSize) {
        const batch = chapters.slice(start, start + batchSize)
        const range = `${start + 1}–${start + batch.length}`
        test(`${lang} chapter layouts ${range}`, async ({ guide }) => {
          test.slow()
          await inspectChapters(guide, lang, batch, saveHints, !touch)
        })
        if (saveHints) continue
        test(`${lang} save-point chapter layouts ${range}`, async ({ guide, page }) => {
          test.slow()
          await guide.gotoChapter(lang, 'intro')
          await guide.toggleSaveHints()
          if (touch) await page.locator('.site-header .menu').click()
          const markers = page.locator('.nav a:has([data-save-count])')
          await expect(markers.first()).toBeAttached()
          const marked = await markers.evaluateAll((links) =>
            links.map((link) => (link as HTMLAnchorElement).pathname.split('/guide/')[1]),
          )
          await inspectChapters(
            guide,
            lang,
            batch.filter((id) => marked.includes(id)),
            true,
            !touch,
          )
        })
      }
    }
  })
}

async function inspectChapters(guide: GuidePage, lang: string, chapters: string[], hints: boolean, desktop: boolean) {
  const { page } = guide
  if (hints) await page.addInitScript(() => localStorage.setItem('clannad:saveHints', 'true'))
  for (const section of chapters) {
    await test.step(section + (hints ? ' + save hints' : ''), async () => {
      await guide.gotoChapter(lang, section)
      await expect(page.locator('.chart-shell[data-engine="custom"] .node').first()).toBeAttached()
      if (hints) {
        if (!desktop) await page.locator('.site-header .menu').click()
        await expect(page.locator('.nav [data-save-count]').first()).toBeAttached()
        const count = await page
          .locator('.nav [aria-current=page] [data-save-count]')
          .first()
          .evaluateAll((markers) => Number(markers[0]?.getAttribute('data-save-count') ?? 0))
        if (!desktop) await page.keyboard.press('Escape')
        await expect(page.locator('.node-actions .save-point-pill')).toHaveCount(count)
      }
      await page.evaluate(async () => {
        await document.fonts.ready
        await new Promise<void>((resolve) => requestAnimationFrame(() => requestAnimationFrame(() => resolve())))
      })
      await expect.poll(() => inspectChart(page, desktop, section)).toEqual([])
      if (!hints) {
        await guide.openChapterReading()
        await expect(guide.reading.locator('li[id]').first()).toBeAttached()
        await expect.poll(() => inspectReadingOrder(page)).toEqual([])
        if (desktop) await checkSkipBadges(guide, lang)
      }
    })
  }

  if (!hints) {
    await page.keyboard.press('Escape')
    await expect(guide.reading).toHaveJSProperty('open', false)
  }
  // Hit-test the opening card in each viewport and locale at its rendered coordinates.
  const entry = page.locator('.node:has(.node-main[tabindex="0"])')
  await entry.scrollIntoViewIfNeeded()
  const box = (await entry.locator('.node-main').boundingBox())!
  await page.mouse.click(box.x + box.width / 2, box.y + box.height / 2)
  await expect(entry).toHaveClass(/focused/)
  await expect(guide.drawer).toBeVisible()
}

// Reading headings are checked against the stored graph and Markdown by
// the HTTP suite. Compare compact badges to those same headings.
async function checkSkipBadges(guide: GuidePage, lang: string) {
  const ui = JSON.parse(readFileSync('packages/web/messages/' + (lang === 'zh' ? 'zh-CN' : lang) + '.json', 'utf8'))
  const labels: string[] = [ui.ui_includes_skipped, ui.ui_untrigger]
  const sep = lang === 'ja' ? '・' : ' · '
  const expected = await guide.reading.locator('li[id]').evaluateAll(
    (cards, { labels, sep }) =>
      cards.flatMap((card) => {
        const heading = card.querySelector('h2')!.textContent!
        return labels.filter((label) => heading.endsWith(sep + label)).map((label) => [card.id, label])
      }),
    { labels, sep },
  )
  const actual = await guide.page
    .locator('.node span[title]')
    .evaluateAll(
      (spans, labels) =>
        spans
          .filter((span) => labels.includes(span.getAttribute('title')!))
          .map((span) => [span.closest('[data-node]')!.getAttribute('data-node'), span.textContent]),
      labels,
    )
  expect(actual.sort()).toEqual(expected.sort())
}

async function inspectChart(page: Page, desktop: boolean, section: string) {
  const { cards, edges, issues } = await page.evaluate((desktop) => {
    const canvas = document.querySelector('.canvas')
    if (!canvas) throw new Error('Missing chart canvas')
    const origin = canvas.getBoundingClientRect()
    const scale = origin.width / (canvas as HTMLElement).offsetWidth
    function geometry(element: HTMLElement) {
      const rect = element.getBoundingClientRect()
      const slots = [...element.querySelectorAll('.node-badges > *, .node-actions > *')].map((slot) => {
        const box = slot.getBoundingClientRect()
        return {
          kind: slot.parentElement!.classList.contains('node-badges') ? ('badge' as const) : ('pill' as const),
          x: (box.left - rect.left) / scale,
          y: (box.top - rect.top) / scale,
          width: box.width / scale,
          height: box.height / scale,
        }
      })
      return {
        top: rect.top,
        bottom: rect.bottom,
        left: rect.left,
        right: rect.right,
        x: (rect.left - origin.left) / scale,
        y: (rect.top - origin.top) / scale,
        width: rect.width / scale,
        height: rect.height / scale,
        slots,
      }
    }
    function excessHeight(card: HTMLElement) {
      const style = getComputedStyle(card)
      const main = card.querySelector<HTMLElement>('.node-main')!
      const actions = card.querySelector<HTMLElement>('.node-actions')
      const padding = parseFloat(style.paddingTop) + parseFloat(style.paddingBottom)
      const extra = actions
        ? actions.offsetHeight + parseFloat(style.rowGap) + parseFloat(getComputedStyle(actions).marginTop)
        : 0
      return card.clientHeight - padding - main.offsetHeight - extra
    }
    const cards = [...document.querySelectorAll<HTMLElement>('.node')].map((element) => ({
      id: element.getAttribute('data-node') || '',
      kind: element.dataset.cardKind,
      ...geometry(element),
      excess: excessHeight(element),
      events: element.querySelectorAll('.node-event').length,
      summary: !!element.querySelector('.event-count'),
      layer: Number(element.getAttribute('data-layer')),
      component: Number(element.getAttribute('data-component')),
      scrollHeight: element.scrollHeight,
      clientHeight: element.clientHeight,
      scrollWidth: element.scrollWidth,
      clientWidth: element.clientWidth,
    }))
    const edges = [...document.querySelectorAll('svg path[data-points]')].map((element) => ({
      id: element.getAttribute('data-edge') || '',
      from: element.getAttribute('data-from') || '',
      to: element.getAttribute('data-to') || '',
      points: (element.getAttribute('data-points') || '')
        .split(';')
        .filter(Boolean)
        .map((pair) => {
          const [x, y] = pair.split(',').map(Number)
          return { x, y }
        }),
    }))

    const issues = []
    const viewport = canvas.closest('.viewport')!
    const bounds = viewport.getBoundingClientRect()
    const ordered = [...cards].sort((a, b) => a.y - b.y || a.x - b.x)
    const entry = ordered[0]
    const gate = ordered.find((card) => card.kind === 'condition')
    if (viewport.scrollTop !== 0 || entry.top < bounds.top || (gate && gate.top < bounds.top)) {
      issues.push({ kind: 'opening-top', detail: { scrollTop: viewport.scrollTop, entry: entry.id, gate: gate?.id } })
    }
    if (desktop) {
      const left = Math.min(...cards.map((card) => card.left)) + viewport.scrollLeft - bounds.left
      if (left < 28) issues.push({ kind: 'left-clipping', detail: 'Leftmost card inset ' + left + 'px' })
      if (
        entry.left < bounds.left + 28 ||
        entry.right > bounds.right ||
        entry.top < bounds.top ||
        entry.bottom > bounds.bottom
      ) {
        issues.push({ kind: 'entry-clipping', detail: entry })
      }
    } else {
      if (scale < 0.849) issues.push({ kind: 'unreadable-opening', detail: scale })
      const toolbar = document.querySelector('.zoom')!.getBoundingClientRect()
      if (toolbar.top < bounds.bottom) issues.push({ kind: 'toolbar-overlap', detail: toolbar.top - bounds.bottom })
      for (const card of cards) {
        const visibleBottom = Math.min(card.bottom, bounds.bottom)
        if (
          card.top < bounds.bottom &&
          visibleBottom > toolbar.top &&
          card.left < toolbar.right &&
          card.right > toolbar.left
        )
          issues.push({ kind: 'toolbar-occlusion', detail: card.id })
      }
      // Later menus can require scrolling at a readable zoom. Every card
      // must be reachable, including branches outside the initial frame.
      for (const card of ordered) {
        const x = card.left - bounds.left + viewport.scrollLeft
        const y = card.top - bounds.top + viewport.scrollTop
        if (
          x < 0 ||
          x + card.width * scale > viewport.scrollWidth ||
          y < 0 ||
          y + card.height * scale > viewport.scrollHeight
        )
          issues.push({ kind: 'unreachable-card', detail: card.id })
        if (
          card.top < bounds.bottom &&
          card.left < bounds.right &&
          card.right > bounds.left &&
          (card.left < bounds.left - 1 || card.right > bounds.right + 1)
        )
          issues.push({ kind: 'partial-opening-card', detail: [card.id, card.left, card.right] })
      }
      // The first playable menu can follow several automatic checks. Keep its
      // first option in view even when the rest of the row requires panning.
      const menu = ordered.find((card) => card.kind === 'selection')
      const firstChoice = ordered.find((card) => card.kind === 'option')
      const wideRow =
        matchMedia('(max-width: 760px)').matches &&
        ordered.find((card) =>
          cards.some(
            (peer) =>
              peer.component === card.component && peer.layer === card.layer && peer.right - card.left > bounds.width,
          ),
        )
      for (const card of [menu, firstChoice, wideRow]) {
        if (!card) continue
        const bottom = Math.min(bounds.bottom, toolbar.top)
        const fits = origin.top + (card.y + card.height) * 0.85 <= bottom
        if (fits && (card.left < bounds.left || card.right > bounds.right || card.bottom > bottom + 0.5)) {
          issues.push({ kind: 'first-choice-clipping', detail: [card.id, card.left, card.right, card.bottom] })
        }
      }
      const fork = ordered.find((card) => edges.filter((edge) => edge.from === card.id).length > 1)
      if (!fork) throw new Error('Missing first fork')
      const options = edges.filter((edge) => edge.from === fork.id).map((edge) => edge.to)
      for (const card of [ordered[0], fork, ...cards.filter((card) => options.includes(card.id))]) {
        if (card.left < bounds.left || card.right > bounds.right) {
          issues.push({ kind: 'opening-clipping', detail: card.id + ' at ' + card.left + '–' + card.right })
        }
      }
    }
    for (const card of cards) {
      if (
        ![
          card.x,
          card.y,
          card.width,
          card.height,
          card.left,
          card.right,
          card.top,
          card.bottom,
          card.excess,
          card.layer,
          card.component,
        ].every(Number.isFinite) ||
        card.width <= 0 ||
        card.height <= 0
      )
        issues.push({ kind: 'invalid-bounds', detail: card.id })
      if (card.events > 2 || (card.summary && (card.events !== 2 || card.height >= 260)))
        issues.push({ kind: 'dense-events', detail: card.id + ' height ' + card.height })

      // offsetHeight rounds each of the two child boxes to CSS pixels.
      if (card.excess > 2) issues.push({ kind: 'card-bloat', detail: card.id + ' excess ' + card.excess + 'px' })
      if (card.scrollHeight > card.clientHeight + 1)
        issues.push({
          kind: 'text-overflow-y',
          detail: card.id + ' ' + card.scrollHeight + ' > ' + card.clientHeight,
        })
      if (card.scrollWidth > card.clientWidth + 1)
        issues.push({
          kind: 'text-overflow-x',
          detail: card.id + ' ' + card.scrollWidth + ' > ' + card.clientWidth,
        })
    }

    return { issues, cards, edges }
  }, desktop)
  // The chart routes from offsetHeight, rounded to the nearest CSS pixel.
  return [...issues, ...auditGeometry(section, cards, edges, 0.51).issues]
}

async function inspectReadingOrder(page: Page) {
  return page.evaluate((menuOrders) => {
    const issues = []
    const ids = new Set([...document.querySelectorAll('.node')].map((node) => node.getAttribute('data-node')))
    for (const { parentId, expected } of menuOrders) {
      if (!ids.has(parentId)) continue
      const lists = document.querySelectorAll('#' + parentId + ' > div > ol')
      if (
        ![...lists].some((list) => {
          const links = [...list.querySelectorAll<HTMLAnchorElement>(':scope > li > a:first-child')]
          return links.length === expected.length && links.every((link, i) => link.hash === '#' + expected[i])
        })
      )
        issues.push({ kind: 'reading-order', detail: parentId })
    }
    return issues
  }, menuOrders)
}
