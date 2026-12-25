import type { Page } from '@playwright/test'
import { expect } from './fixtures.ts'

export async function checkViewportGeometry(page: Page, lang: string, width: number, height: number) {
  const header = page.locator('.site-header')
  const geometry = () =>
    header.locator('.site-brand, nav a, select').evaluateAll((elements) =>
      elements.map((el) => {
        const { x, y, width, height } = el.getBoundingClientRect()
        return [el.textContent, el.getAttribute('href'), x, y, width, height]
      }),
    )

  await page.setViewportSize({ width, height })
  await page.goto('/' + lang + '/')
  await page.evaluate(() => document.fonts.ready)
  if (width === 390) {
    const paragraphs = await page.locator('.site-prose-home > p:not([class])').evaluateAll((items) =>
      items.map((el) => {
        const { top, bottom } = el.getBoundingClientRect()
        return { top, bottom }
      }),
    )
    expect(paragraphs.length).toBe(2)
    expect(
      paragraphs[1].top - paragraphs[0].bottom >= 8,
      lang + ' mobile intro paragraphs have a visible gap',
    ).toBeTruthy()
    const top = await page.locator('.home-actions').evaluate((el) => el.getBoundingClientRect().top)
    expect(paragraphs.every((rect) => rect.bottom <= top)).toBeTruthy()
  }
  const home = await geometry()
  expect(home.length).toBe(7)
  expect(home[2][0]).toBeTruthy()
  expect(home[2][1]).toBe('/' + lang + '/guide/intro')
  if (width === 320) {
    await expect(page.locator('.home-actions a').first()).toBeInViewport({ ratio: 1 })
    expect(await header.evaluate((el) => el.clientHeight)).toBeLessThanOrEqual(100)
  }
  let bannerLayout: { height: number; titleTop: number } | undefined
  const editorial = width === 390 ? ['timeline'] : ['timeline', 'buy', 'about', 'staff']
  for (const path of [...editorial, 'guide/intro', 'guide/public/apr-20']) {
    await page.goto('/' + lang + '/' + path)
    await expect(header.locator('select:enabled')).toBeVisible()
    await page.evaluate(() => document.fonts.ready)
    if (width === 320 && path === 'timeline') await checkTimeline(page)
    if (width === 1024 && editorial.includes(path)) {
      const layout = await page.locator('.editorial-banner').evaluate((banner) => {
        return {
          height: banner.getBoundingClientRect().height,
          titleTop: banner.querySelector('h1')!.getBoundingClientRect().top,
        }
      })
      bannerLayout ??= layout
      expect(layout, lang + '/' + path + ' matches the desktop timeline banner').toEqual(bannerLayout)
    }
    if (path === 'buy') {
      if (width === 320) await expect(page.locator('.comparison-hint')).toBeVisible()
      else {
        for (const desktop of [1440, width]) {
          await page.setViewportSize({ width: desktop, height })
          expect(
            await page.locator('table').evaluate((table) => {
              const wrapper = table.parentElement!
              return wrapper.scrollWidth <= wrapper.clientWidth
            }),
          ).toBeTruthy()
        }
      }
    }
    if (path === 'staff') await checkStaffLayout(page, lang, width, height)
    if (path === 'guide/intro' && width < 960) {
      await expect(page.locator('.app > footer')).toBeHidden()
      const end = page.locator('.guide-intro > footer:last-child')
      await end.scrollIntoViewIfNeeded()
      await expect(end.locator('time')).toBeVisible()
      await expect(page.locator('footer:visible')).toHaveCount(1)
      await header.locator('.menu').click()
      await expect(page.locator('.nav.open footer')).toBeVisible()
      await expect(page.locator('footer:visible')).toHaveCount(1)
      await page.keyboard.press('Escape')
    }
    expect(await geometry(), lang + ' ' + width + ' ' + path).toEqual(home)
    await expect(header.locator('nav a')).toHaveCount(5)
    if (path.startsWith('guide/'))
      await expect(header.locator('nav a[aria-current=page]')).toHaveAttribute('href', '/' + lang + '/guide/intro')
    await expect(header.locator('.search, .mast-btn')).toHaveCount(0)
    expect(
      await header.evaluate((el) => {
        const links = [...el.querySelectorAll('nav a')]
        return (
          document.documentElement.scrollWidth <= innerWidth &&
          links.every((link) => {
            const rect = link.getBoundingClientRect()
            return rect.width > 0 && rect.right <= innerWidth + 0.5 && !link.textContent?.includes('↗')
          })
        )
      }),
      lang + '/' + path + ' at ' + width,
    ).toBeTruthy()
  }
  if (width === 320) {
    await expect(page.locator('.node').first()).toBeVisible()
    expect(
      await page.evaluate(() => {
        const mast = document.querySelector('.mast')!
        const row = (selector: string) => document.querySelector(selector)!.getBoundingClientRect().top
        return (
          document.documentElement.scrollHeight === innerHeight &&
          mast.scrollWidth <= innerWidth &&
          Math.abs(row('.search') - row('.companion-btn')) < 3 &&
          row('.search') > row('.menu')
        )
      }),
      lang + ' fits two header rows and one viewport',
    ).toBeTruthy()
  }
  expect(
    await page.locator('.mast').evaluate((bar) => {
      const rect = bar.getBoundingClientRect()
      let right = 0
      return (
        rect.height === 44 &&
        rect.top === document.querySelector('.site-header')!.getBoundingClientRect().bottom &&
        rect.bottom <= document.querySelector('.chapter')!.getBoundingClientRect().top &&
        (innerWidth < 960 || rect.bottom === 92) &&
        ['button.search', '.save-hints-btn', '.guide-help-btn', '.companion-btn'].every((selector) => {
          const box = bar.querySelector(selector)!.getBoundingClientRect()
          if (selector === '.companion-btn' && innerWidth >= 960)
            return box.width === 0 && !!document.querySelector('.guide-sidebar [data-companion-tab=plan]')
          const fits =
            box.width > 0 &&
            box.left >= right &&
            box.right <= innerWidth &&
            box.top >= rect.top &&
            box.bottom <= rect.bottom
          right = box.right
          return fits
        })
      )
    }),
    lang + ' toolbar at ' + width,
  ).toBeTruthy()
}

async function checkStaffLayout(page: Page, lang: string, width: number, height: number) {
  if (width === 1024 && lang === 'en') {
    expect(
      await page
        .locator('article em')
        .first()
        .evaluate(async (title) => {
          await document.fonts.ready
          return (
            getComputedStyle(title).fontStyle === 'italic' &&
            [...document.fonts].some(
              (face) =>
                face.family.replace(/["']/g, '') === 'IBM Plex Sans' &&
                face.style === 'italic' &&
                face.status === 'loaded',
            )
          )
        }),
      'English titles use a loaded IBM Plex Sans italic face',
    ).toBeTruthy()
  }
  const widths = width === 320 ? [width] : [375, 640, 960, 1280, width]
  for (const staffWidth of widths) {
    if (width !== 320) await page.setViewportSize({ width: staffWidth, height })
    expect(
      await page.evaluate(async () => {
        await document.fonts.ready
        const links = [...document.querySelectorAll('.site-header nav a')]
        return (
          document.documentElement.scrollWidth <= innerWidth &&
          links.length === 5 &&
          links.every((link) => link.getBoundingClientRect().top === links[0].getBoundingClientRect().top) &&
          [...document.querySelectorAll('.site-header, .site-header nav, .editorial-table')].every(
            (element) => element.scrollWidth <= element.clientWidth,
          )
        )
      }),
      lang + ' staff page, navigation and tables fit at ' + staffWidth,
    ).toBeTruthy()
  }
  if (width === 320) return
  await page.locator('.staff-jumps a[href="#film"]').click()
  await expect(page.locator('#film')).toBeVisible()
  expect(new URL(page.url()).hash).toBe('#film')
}

export async function checkTimeline(page: Page) {
  const markers = page.locator('.release-timeline li > span')
  await expect(markers.first()).toBeVisible()
  const offsets = await markers.evaluateAll((dots) =>
    dots.map((dot) => {
      const rail = dot.closest('ol')!
      const rect = dot.getBoundingClientRect()
      return rect.left + rect.width / 2 - rail.getBoundingClientRect().left - rail.clientLeft / 2
    }),
  )
  expect(offsets.length).toBeGreaterThan(0)
  expect(
    offsets.every((offset) => Math.abs(offset) <= 1),
    'Timeline dots centered on rail',
  ).toBeTruthy()
}
