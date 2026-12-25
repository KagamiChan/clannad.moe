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
  await expect(header.locator('select:enabled')).toBeVisible()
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
      paragraphs[1].top - paragraphs[0].bottom,
      lang + ' mobile intro paragraphs have a visible gap',
    ).toBeGreaterThanOrEqual(8)
    const top = await page.locator('.home-actions').evaluate((el) => el.getBoundingClientRect().top)
    for (const rect of paragraphs) expect(rect.bottom).toBeLessThanOrEqual(top)
  }
  const home = await geometry()
  expect(home.length).toBe(7)
  expect(home[2][0]).toMatch(/\S/)
  expect(home[2][1]).toBe('/' + lang + '/guide/intro')
  if (width === 320) {
    await expect(page.locator('.home-actions a').first()).toBeInViewport({ ratio: 1 })
    expect(await header.evaluate((el) => el.clientHeight)).toBeLessThanOrEqual(100)
  }
  const editorialLandmarks: Record<string, string> = {
    timeline: '.release-timeline',
    buy: '.store-edition',
    about: 'article.site-prose a[href="/CLANNAD-Visual-GuideBook-refreshed.pdf"]',
    staff: '.staff-jumps',
  }
  let bannerLayout: { height: number; titleTop: number } | undefined
  const editorial = width === 390 ? ['timeline'] : ['timeline', 'buy', 'about', 'staff']
  for (const path of [...editorial, 'guide/intro', 'guide/public/apr-20']) {
    const targetUrl = '/' + lang + '/' + path
    if (path === 'guide/public/apr-20') {
      if (width < 960) await header.locator('.menu').click()
      await page.locator(`.nav a[href="${targetUrl}"]`).click()
      await expect(page).toHaveURL(targetUrl)
      await expect(page.locator('[role="status"][aria-busy="true"]')).toHaveCount(0)
      await expect(page.locator('.chart-shell[data-engine="custom"] .node[data-node="apr20_0010"]')).toBeAttached()
    } else {
      await header.locator(`nav a[href="${targetUrl}"]`).click()
      await expect(page).toHaveURL(targetUrl)
      await expect(header.locator(`nav a[href="${targetUrl}"]`)).toHaveAttribute('aria-current', 'page')
      if (path === 'guide/intro') {
        await expect(page.locator('.guide-intro')).toBeVisible()
      } else {
        await expect(page.locator(editorialLandmarks[path]).first()).toBeVisible()
        await expect(page.locator('.editorial-banner h1')).toBeVisible()
        await expect
          .poll(() => page.locator('.editorial-banner').evaluate((el) => el.getBoundingClientRect().height))
          .toBeGreaterThan(0)
      }
    }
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
          const tableFit = await page.locator('table').evaluate((table) => {
            const wrapper = table.parentElement!
            return { scrollWidth: wrapper.scrollWidth, clientWidth: wrapper.clientWidth }
          })
          expect(tableFit.scrollWidth).toBeLessThanOrEqual(tableFit.clientWidth)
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
    const headerFit = await header.evaluate((el) => {
      const links = [...el.querySelectorAll('nav a')]
      return {
        docScrollWidth: document.documentElement.scrollWidth,
        innerWidth,
        badLinks: links
          .filter((link) => {
            const rect = link.getBoundingClientRect()
            return rect.width <= 0 || rect.right > innerWidth + 0.5 || Boolean(link.textContent?.includes('↗'))
          })
          .map((link) => link.textContent),
      }
    })
    expect(headerFit.docScrollWidth, lang + '/' + path + ' at ' + width).toBeLessThanOrEqual(headerFit.innerWidth)
    expect(headerFit.badLinks, lang + '/' + path + ' nav links at ' + width).toEqual([])
  }
  if (width === 320) {
    await expect(page.locator('.node').first()).toBeVisible()
    const compact = await page.evaluate(() => {
      const mast = document.querySelector('.mast')!
      const row = (selector: string) => document.querySelector(selector)!.getBoundingClientRect().top
      return {
        scrollHeight: document.documentElement.scrollHeight,
        innerHeight,
        mastScrollWidth: mast.scrollWidth,
        innerWidth,
        searchTop: row('.search'),
        companionTop: row('.companion-btn'),
        menuTop: row('.menu'),
      }
    })
    expect(compact.scrollHeight, lang + ' fits one viewport').toBe(compact.innerHeight)
    expect(compact.mastScrollWidth, lang + ' mast fits viewport').toBeLessThanOrEqual(compact.innerWidth)
    expect(Math.abs(compact.searchTop - compact.companionTop), lang + ' search and companion share a row').toBeLessThan(
      3,
    )
    expect(compact.searchTop, lang + ' search sits on second header row').toBeGreaterThan(compact.menuTop)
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
  ).toBe(true)
}

async function checkStaffLayout(page: Page, lang: string, width: number, height: number) {
  if (width === 1024 && lang === 'en') {
    const italicFace = await page
      .locator('article em')
      .first()
      .evaluate(async (title) => {
        await document.fonts.ready
        return {
          fontStyle: getComputedStyle(title).fontStyle,
          hasLoadedItalic: [...document.fonts].some(
            (face) =>
              face.family.replace(/["']/g, '') === 'IBM Plex Sans' &&
              face.style === 'italic' &&
              face.status === 'loaded',
          ),
        }
      })
    expect(italicFace, 'English titles use a loaded IBM Plex Sans italic face').toEqual({
      fontStyle: 'italic',
      hasLoadedItalic: true,
    })
  }
  const widths = width === 320 ? [width] : [375, 640, 960, 1280, width]
  for (const staffWidth of widths) {
    if (width !== 320) await page.setViewportSize({ width: staffWidth, height })
    const staffFit = await page.evaluate(async () => {
      await document.fonts.ready
      const links = [...document.querySelectorAll('.site-header nav a')]
      return {
        docScrollWidth: document.documentElement.scrollWidth,
        innerWidth,
        linkCount: links.length,
        singleRowNav: links.every((link) => link.getBoundingClientRect().top === links[0].getBoundingClientRect().top),
        overflowing: [...document.querySelectorAll('.site-header, .site-header nav, .editorial-table')].filter(
          (element) => element.scrollWidth > element.clientWidth,
        ).length,
      }
    })
    expect(staffFit.docScrollWidth, lang + ' staff page fits at ' + staffWidth).toBeLessThanOrEqual(staffFit.innerWidth)
    expect(staffFit.linkCount, lang + ' staff nav links at ' + staffWidth).toBe(5)
    expect(staffFit.singleRowNav, lang + ' staff nav stays single-row at ' + staffWidth).toBe(true)
    expect(staffFit.overflowing, lang + ' staff tables fit at ' + staffWidth).toBe(0)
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
  for (const offset of offsets) expect(Math.abs(offset), 'Timeline dots centered on rail').toBeLessThanOrEqual(1)
}
