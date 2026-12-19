import type { Page } from '@playwright/test'
import { readFileSync } from 'node:fs'
import manifest from '../data/manifest.json' with { type: 'json' }
import { boundMenus, type MenuTable } from '../web/src/menu-table.ts'
import type { GuidePage } from './pages/guide.ts'
import { test, expect } from './fixtures.ts'

const sections = manifest.routes.flatMap(route => route.sections.map(section => section.sectionId))
const saveHints = process.env.SAVE_HINTS === '1'
const menuOrders: Array<{
  parentId: string
  choices: Array<{ nodeId: string; index: number }>
}> = []
const menuTable: MenuTable = JSON.parse(readFileSync('data/menus.json', 'utf8'))
for (const menu of boundMenus(menuTable)) {
  if (menu.role !== 'live-choice') continue
  const choices = (menu.choices ?? [])
    .filter(choice => choice.nodeId && typeof choice.index === 'number')
    .map(choice => ({ nodeId: choice.nodeId as string, index: choice.index as number }))
  if (choices.length >= 2) menuOrders.push({ parentId: menu.parentId, choices })
}
const viewports: Array<{ name: string; width: number; height: number; touch: boolean }> = [
  { name: 'desktop', width: 1440, height: 900, touch: false },
  { name: 'mobile', width: 390, height: 844, touch: true },
]

for (const { name, width, height, touch } of viewports) {
  test.describe(name, () => {
    test.use({ viewport: { width, height }, hasTouch: touch, isMobile: touch, deviceScaleFactor: 1 })
    for (const lang of ['zh', 'en', 'ja']) {
      for (const section of sections) {
        test(lang + ' / ' + section, async ({ guide, page }) => {
          if (saveHints) await page.addInitScript(() => localStorage.setItem('clannad:saveHints', 'true'))
          await guide.gotoChapter(lang, section)
          await expect(page.locator('.chart-shell[data-engine="custom"] .node').first()).toBeAttached()
          if (saveHints) await expect(page.locator('.nav [data-save-count]').first()).toBeAttached()
          await page.evaluate(async () => {
            await document.fonts.ready
            await new Promise<void>(resolve => requestAnimationFrame(() => requestAnimationFrame(() => resolve())))
          })
          await expect.poll(() => inspectChart(page, lang, !touch)).toEqual([])
          await checkMinimap(page, touch)
          if (!touch && !saveHints) await checkSkipBadges(guide, lang)
        })
      }
    }
  })
}

// Reading headings are checked against the stored graph and Markdown by
// the HTTP suite. Compare the compact and expanded UI to those same headings.
async function checkSkipBadges(guide: GuidePage, lang: string) {
  const ui = JSON.parse(readFileSync('web/messages/' + (lang === 'zh' ? 'zh-CN' : lang) + '.json', 'utf8'))
  const labels: string[] = [ui.ui_includes_skipped, ui.ui_untrigger]
  const expected = await guide.reading.locator('li[id]').evaluateAll((cards, labels) => cards.flatMap(card => {
    const heading = card.querySelector('h2')!.textContent!
    return labels.filter(label => heading.endsWith(' · ' + label)).map(label => [card.id, label])
  }), labels)
  const actual = await guide.page.locator('.node span[title]').evaluateAll((spans, labels) => spans
    .filter(span => labels.includes(span.getAttribute('title')!))
    .map(span => [span.closest('[data-node]')!.getAttribute('data-node'), span.textContent]), labels)
  expect(actual.sort()).toEqual(expected.sort())
  for (const [id, label] of expected) {
    await guide.openNode(id)
    await expect(guide.drawer.locator('header').getByTitle(label, { exact: true })).toHaveText(label)
    await expect(guide.drawer.locator('[data-skip-cause] li').first()).toBeVisible()
    await guide.closeDrawer()
  }
}

async function checkMinimap(page: Page, touch: boolean) {
  const minimap = page.locator('.minimap')
  if (touch) {
    await expect(minimap).toBeHidden()
    await page.locator('.zoom button[aria-pressed=false]').click()
  }
  await expect(minimap).toBeVisible()
  const viewport = page.locator('.viewport')
  const scroll = () => viewport.evaluate(el => ({ left: el.scrollLeft, top: el.scrollTop }))
  const room = await viewport.evaluate(el => ({ left: el.scrollWidth - el.clientWidth, top: el.scrollHeight - el.clientHeight }))
  if (room.left <= 1 && room.top <= 1) return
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

function inspectChart(page: Page, lang: string, desktop: boolean) {
  return page.evaluate(
    ({ menuOrders, noteLabel, desktop }) => {
      const canvas = document.querySelector('.canvas')
      if (!canvas) throw new Error('Missing chart canvas')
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
      const cards = [...document.querySelectorAll<HTMLElement>('.node')].map(element => ({
        id: element.getAttribute('data-node') || '',
        kind: element.dataset.cardKind,
        top: element.getBoundingClientRect().top,
        bottom: element.getBoundingClientRect().bottom,
        left: element.getBoundingClientRect().left,
        right: element.getBoundingClientRect().right,
        x: element.offsetLeft,
        y: element.offsetTop,
        w: element.offsetWidth,
        h: element.offsetHeight,
        excess: excessHeight(element),
        events: element.querySelectorAll('.node-event').length,
        summary: !!element.querySelector('.event-count'),
        layer: Number(element.getAttribute('data-layer')),
        note: element.querySelector('.comment')?.textContent,
        component: Number(element.getAttribute('data-component')),
        scrollHeight: element.scrollHeight,
        clientHeight: element.clientHeight,
        scrollWidth: element.scrollWidth,
        clientWidth: element.clientWidth,
      }))
      const edges = [...document.querySelectorAll('svg path[data-points]')].map(element => ({
        id: element.getAttribute('data-edge') || '',
        from: element.getAttribute('data-from') || '',
        to: element.getAttribute('data-to') || '',
        kind: element.getAttribute('data-kind') || '',
        points: (element.getAttribute('data-points') || '')
          .split(';')
          .filter(Boolean)
          .map(pair => {
            const [x, y] = pair.split(',').map(Number)
            return { x, y }
          }),
      }))

      const issues = []
      const viewport = canvas.closest('.viewport')!
      const bounds = viewport.getBoundingClientRect()
      const ordered = [...cards].sort((a, b) => a.y - b.y || a.x - b.x)
      if (desktop) {
        const left = Math.min(...cards.map(card => card.left)) + viewport.scrollLeft - bounds.left
        if (left < 28) issues.push({ kind: 'left-clipping', detail: 'Leftmost card inset ' + left + 'px' })
        const entry = ordered[0]
        if (entry.left < bounds.left + 28 || entry.right > bounds.right || entry.top < bounds.top || entry.bottom > bounds.bottom) {
          issues.push({ kind: 'entry-clipping', detail: entry })
        }
      } else {
        const menu = ordered.find(card => card.kind === 'selection')
        if (menu) {
          const children = edges.filter(edge => edge.from === menu.id).map(edge => edge.to)
          for (const card of [menu, ...cards.filter(card => children.includes(card.id))]) {
            if (card.left < 0 || card.right > innerWidth || card.top < bounds.top || card.bottom > bounds.bottom) {
              issues.push({ kind: 'first-selection-clipping', detail: card })
            }
          }
        }
        const fork = ordered.find(card => edges.filter(edge => edge.from === card.id).length > 1)
        if (!fork) throw new Error('Missing first fork')
        const options = edges.filter(edge => edge.from === fork.id).map(edge => edge.to)
        for (const card of [ordered[0], fork, ...cards.filter(card => options.includes(card.id))]) {
          if (card.left < bounds.left || card.right > bounds.right) {
            issues.push({ kind: 'opening-clipping', detail: card.id + ' at ' + card.left + '–' + card.right })
          }
        }
      }
      for (const card of cards) {
        if (
          ![card.x, card.y, card.w, card.h, card.left, card.right, card.excess, card.layer, card.component].every(
            Number.isFinite,
          ) ||
          card.w <= 0 ||
          card.h <= 0
        )
          issues.push({ kind: 'invalid-bounds', detail: card.id })
        if (card.events > 2 || (card.summary && (card.events !== 2 || card.h >= 260)))
          issues.push({ kind: 'dense-events', detail: card.id + ' height ' + card.h })
      }
      const byId = new Map(cards.map(card => [card.id, card]))

      for (let i = 0; i < cards.length; i += 1) {
        for (let j = i + 1; j < cards.length; j += 1) {
          const a = cards[i]
          const b = cards[j]
          if (a.x < b.x + b.w - 0.5 && a.x + a.w > b.x + 0.5 && a.y < b.y + b.h - 0.5 && a.y + a.h > b.y + 0.5)
            issues.push({ kind: 'card-overlap', detail: a.id + ' overlaps ' + b.id })
        }
      }

      for (const card of cards) {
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

      const segments = []
      for (const edge of edges) {
        if (edge.points.length < 2 || edge.points.some(({ x, y }) => !Number.isFinite(x) || !Number.isFinite(y))) {
          issues.push({ kind: 'invalid-edge', detail: edge.id })
          continue
        }
        for (let index = 1; index < edge.points.length; index += 1) {
          const a = edge.points[index - 1]
          const b = edge.points[index]
          if (Math.abs(a.x - b.x) > 0.01 && Math.abs(a.y - b.y) > 0.01) {
            issues.push({ kind: 'diagonal', detail: edge.id })
            continue
          }
          const horizontal = Math.abs(a.y - b.y) < 0.01
          segments.push({
            edge: edge.id,
            from: edge.from,
            to: edge.to,
            orient: horizontal ? 'h' : 'v',
            fixed: horizontal ? a.y : a.x,
            lo: horizontal ? Math.min(a.x, b.x) : Math.min(a.y, b.y),
            hi: horizontal ? Math.max(a.x, b.x) : Math.max(a.y, b.y),
          })
          for (const card of cards) {
            if (card.id === edge.from || card.id === edge.to) continue
            const left = Math.min(a.x, b.x)
            const right = Math.max(a.x, b.x)
            const top = Math.min(a.y, b.y)
            const bottom = Math.max(a.y, b.y)
            const inset = 1.2
            if (
              left < card.x + card.w - inset &&
              right > card.x + inset &&
              top < card.y + card.h - inset &&
              bottom > card.y + inset
            )
              issues.push({
                kind: 'edge-through-card',
                detail: edge.id + ' crosses ' + card.id,
              })
          }
        }
        if (edge.kind === 'flow') {
          const first = edge.points[0]
          const last = edge.points[edge.points.length - 1]
          const from = byId.get(edge.from)
          const to = byId.get(edge.to)
          if (
            !from ||
            !to ||
            Math.abs(first.y - (from.y + from.h)) > 0.6 ||
            first.x < from.x + 1 ||
            first.x > from.x + from.w - 1 ||
            Math.abs(last.y - to.y) > 0.6 ||
            last.x < to.x + 1 ||
            last.x > to.x + to.w - 1
          )
            issues.push({ kind: 'endpoint', detail: edge.id })
        }
      }

      for (let i = 0; i < segments.length; i += 1) {
        for (let j = i + 1; j < segments.length; j += 1) {
          const a = segments[i]
          const b = segments[j]
          if (a.edge === b.edge || a.orient !== b.orient) continue
          if (Math.abs(a.fixed - b.fixed) > 0.6) continue
          const overlap = Math.min(a.hi, b.hi) - Math.max(a.lo, b.lo)
          if (overlap <= 1) continue
          if (a.orient === 'v' && (a.from === b.from || a.to === b.to)) continue
          issues.push({
            kind: 'false-merge',
            detail:
              'edges ' +
              a.edge +
              ' and ' +
              b.edge +
              ' overlap on ' +
              (a.orient === 'v' ? 'x' : 'y') +
              '=' +
              a.fixed.toFixed(1) +
              ' for ' +
              overlap.toFixed(1) +
              'px',
          })
        }
      }

      for (const card of cards) {
        if (card.note !== undefined && card.note !== noteLabel)
          issues.push({ kind: 'note-label', detail: card.id + ' note ' + card.note })
      }
      for (const menu of menuOrders) {
        if (!byId.has(menu.parentId)) continue
        const expected = [...menu.choices].sort((a, b) => a.index - b.index).map(choice => choice.nodeId)
        // The exit has no separate option card. Its link goes to the next date.
        if (menu.parentId === 'fuuko_0190') expected.push('fuuko_0220')
        const lists = document.querySelectorAll('#' + menu.parentId + ' > div > ol')
        if (
          ![...lists].some(list => {
            const links = [...list.querySelectorAll<HTMLAnchorElement>(':scope > li > a:first-child')]
            return links.length === expected.length && links.every((link, i) => link.hash === '#' + expected[i])
          })
        )
          issues.push({ kind: 'reading-order', detail: menu.parentId })
        if (menu.choices.some(choice => !byId.has(choice.nodeId))) continue
        const members = menu.choices.map(choice => byId.get(choice.nodeId)!)
        const first = members[0]!
        if (members.some(member => member.component !== first.component || member.layer !== first.layer)) continue
        const sorted = [...menu.choices].sort((a, b) => a.index - b.index)
        for (let index = 1; index < sorted.length; index += 1) {
          const previous = byId.get(sorted[index - 1]!.nodeId)!
          const current = byId.get(sorted[index]!.nodeId)!
          if (current.x <= previous.x)
            issues.push({
              kind: 'official-menu-order',
              detail:
                menu.parentId +
                ': ' +
                sorted[index - 1].nodeId +
                ' (index ' +
                sorted[index - 1].index +
                ') is left of ' +
                sorted[index].nodeId +
                ' (index ' +
                sorted[index].index +
                ')',
            })
        }
      }

      return issues
    },
    { menuOrders, desktop, noteLabel: lang === 'en' ? 'Note' : '注' },
  )
}
