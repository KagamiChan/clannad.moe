import type { Page } from '@playwright/test'
import messages from '../packages/web/messages/en.json' with { type: 'json' }
import { assertCentered } from './chart-helpers.ts'
import { test, expect } from './fixtures.ts'

test.use({ viewport: { width: 1440, height: 900 } })

async function panViewportTo(page: Page, id: string, top: number) {
  const viewport = page.locator('.viewport')
  await viewport.dispatchEvent('wheel', { deltaY: -400 })
  await viewport.evaluate((el, y) => el.scrollTo({ top: y, left: 0, behavior: 'instant' }), top)
  await expect
    .poll(() =>
      page.evaluate((nodeId) => {
        const pane = document.querySelector<HTMLElement>('.viewport')!
        const card = pane.querySelector(`.node[data-node="${nodeId}"]`)!.getBoundingClientRect()
        const bounds = pane.getBoundingClientRect()
        return Math.abs(card.top + card.height / 2 - (bounds.top + bounds.bottom) / 2)
      }, id),
    )
    .toBeGreaterThan(150)
}

test('starting at the current card persists steps until the target changes', async ({ page, guide, companion }) => {
  const active = companion.active
  const changeTarget = companion.change
  const overlayToggle = active.locator('[data-planner-overlay-toggle]')
  const pill = page.locator('.planner-target-pill')
  const banner = companion.status
  const decisions = companion.steps
  const freeNote = active.locator('section:has([data-plan-step]) > p')
  const notes = companion.notes
  await guide.gotoChapter('en', 'misae', 'misae_0060')
  await companion.open()
  await companion.openCatalog()
  await page.locator('[data-category=ending]').click()
  await companion.pickTarget('misae_0140')
  await page.locator('[data-plan-from-card]').click()
  await expect(page.locator('.planner-panel[data-plan-status=reachable]')).toBeVisible()
  await expect(decisions).toHaveCount(2)
  await expect(banner).toContainText('2')
  await expect(freeNote).toHaveCount(1)
  await expect(notes).toHaveCount(0)
  await companion.openChecklist()
  await decisions.first().locator('input').check()
  await page.reload()
  await companion.open()
  await expect(decisions).toHaveCount(2)
  await expect(banner).toContainText('2')
  await expect(decisions.first().locator('input')).toBeChecked()
  await overlayToggle.click()
  await changeTarget.press('Enter')
  const resume = page.locator('[data-resume-target]')
  await expect(resume).toBeFocused()
  await page.locator('[data-category=event]').click()
  await page.locator('[data-plan-target]').fill('club')
  await resume.press('Enter')
  await expect(changeTarget).toBeFocused()
  await expect(active).toHaveAttribute('data-active-target', 'misae_0140')
  await expect(decisions).toHaveCount(2)
  await expect(decisions.first().locator('input')).toBeChecked()
  await expect(overlayToggle).toHaveAttribute('aria-pressed', 'false')
  await changeTarget.click()
  await companion.pickTarget('misae_0150')
  expect(await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:plannerHistory')!))).toEqual({})
  await expect(active).toHaveAttribute('data-active-target', 'misae_0150')
  await expect(active.locator('[data-plan-from-title]')).toHaveCount(0)
  await expect(overlayToggle).toHaveAttribute('aria-pressed', 'true')
  await expect(pill).toBeVisible()
  await page.locator('[data-plan-from-card]').click()
  await companion.openChecklist()
  const recommended = page.locator('[data-plan-step=recommended]')
  expect(
    await recommended.locator('a').evaluateAll((links) => links.map((a) => a.getAttribute('href'))),
    'Only the planned choice is a quick jump',
  ).toEqual(['/en/guide/misae?node=misae_0070', '/en/guide/misae?node=misae_0130'])
  await recommended.locator('[data-plan-node=misae_0130]').click()
  await expect(page.locator('.node.focused[data-node=misae_0130][data-planner-node=critical]')).toBeVisible()
  await page.locator('[data-plan-from-title]').click()
})

test.describe(() => {
  test.use({ viewport: { width: 320, height: 640 } })

  test('conditional plan fits 320px across locales', async ({ guide, companion }) => {
    const changeTarget = companion.change
    const banner = companion.status
    for (const locale of ['en', 'zh', 'ja']) {
      await guide.gotoChapter(locale, 'public/apr-14')
      await companion.open()
      if (locale !== 'en') await changeTarget.click()

      await companion.pickTarget('misae_0140')
      await expect(companion.active).toHaveAttribute('data-plan-status', 'conditional')
      await expect(banner).toContainText('31')
      const fit = await companion.body.evaluate((el) => ({
        docWidth: document.documentElement.scrollWidth,
        bodyScroll: el.scrollWidth,
        bodyClient: el.clientWidth,
      }))
      expect(fit.docWidth, 'document fits at 320px in ' + locale).toBeLessThanOrEqual(320)
      expect(fit.bodyScroll, 'companion body fits at 320px in ' + locale).toBeLessThanOrEqual(fit.bodyClient)
    }
  })
})

test('conditional choices retain history and resume from home', async ({ page, guide, companion }) => {
  const active = companion.active
  const decisions = companion.steps
  const notes = companion.notes
  await guide.gotoChapter('zh', 'public/apr-20', 'apr20_0210')
  await companion.open()
  await companion.pickTarget('misae_0140')
  await companion.openChecklist()
  await expect(active.locator('[data-plan-node=apr20_0230]')).toBeVisible()
  await expect(active.locator('[data-plan-node=apr20_0130], [data-plan-node=apr21_0640]')).toHaveCount(0)
  for (const id of ['apr16_0430', 'apr20_0230']) {
    const row = decisions.filter({ has: page.locator('[data-plan-node=' + id + ']') })
    await expect(row.locator('[data-plan-conditional]')).toBeVisible()
  }
  await notes.locator('summary').click()
  await expect(notes.locator('h4')).toBeVisible()
  await active.locator('[data-plan-from-card]').click()
  const unanswered = active.locator('label:has([data-plan-history]) > span:first-child')
  await expect(unanswered.first()).toBeVisible()
  await expect(unanswered.filter({ hasNotText: /\S/ })).toHaveCount(0)
  await active.locator('[data-plan-history=apr18_0860]').selectOption('apr18_0870')
  await expect(active.locator('[data-answer=apr18_0860]')).toBeVisible()
  await active.locator('[data-plan-from-title]').click()
  await page.goto('/en')
  const resume = page.locator('.home-continue-link')
  await expect(resume).toBeVisible()
  await resume.click()
  await expect(page.locator('[data-active-target=misae_0140]')).toBeVisible()
})

test.describe(() => {
  test.use({ viewport: { width: 390, height: 844 } })

  test('mobile back restores the drawer and chapter goals offer local targets', async ({ page, guide, companion }) => {
    const active = companion.active
    const changeTarget = companion.change
    const banner = companion.status
    await guide.gotoChapter('en', 'public/apr-20', 'apr20_0410')
    await companion.open()
    await companion.pickTarget('misae_0140')
    await companion.openChecklist()
    await page.locator('[data-plan-step=critical] [data-plan-node]').first().click()
    await expect(guide.drawer).toHaveCount(0)
    await page.goBack()
    await expect(guide.drawer.locator('.replay')).toBeVisible()
    await guide.gotoChapter('en', 'tomoyo')
    await companion.open()
    await changeTarget.click()
    const chapterGoals = page.locator('[data-chapter-goals]')
    await chapterGoals.locator('summary').click()
    await expect(chapterGoals.locator('[data-entry-target=tomoyo_0950]')).toBeVisible()
    await expect(chapterGoals.locator('[data-entry-target=tomoyo_0950]')).toHaveText(messages.ui_plan_entry)
    await expect(chapterGoals.locator('[data-entry-target=tomoyo_0930]')).toBeVisible()
    await expect(chapterGoals.locator('[data-entry-target=tomoyo_0930]')).toHaveText(messages.ui_plan_entry)
    await chapterGoals.locator('[data-here-target=tomoyo_0940]').click()
    await expect(active.locator('[data-plan-history]').first()).toBeVisible()
    await expect(banner).toHaveText(/\S/)
    await active.locator('[data-plan-from-title]').click()
    await companion.openChecklist()
    await expect(active.locator('[data-plan-step=critical] [data-plan-node=apr16_0430]')).toBeVisible()
  })
})

test('repeating a planner step jump re-centers the focused node on desktop', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-18')
  await companion.open()
  await companion.pickTarget('fuuko_1700')
  await companion.openChecklist()
  const step = companion.active.locator('[data-plan-step] [data-plan-node="apr18_0350"]')
  await step.click()
  await assertCentered(page, 'apr18_0350')
  await expect(companion.panel).toBeVisible()

  await panViewportTo(page, 'apr18_0350', 0)
  await step.click()
  await assertCentered(page, 'apr18_0350')
  await expect(companion.panel).toBeVisible()

  // Select the card directly while it is off-center, then repeat the planner step jump.
  const scrollOffset = await page.locator('.viewport').evaluate((el) => el.scrollTop + 260)
  await panViewportTo(page, 'apr18_0350', scrollOffset)
  await guide.openNode('apr18_0350')
  await page.locator('.planner-target-pill button').first().click()
  await expect(companion.panel).toBeVisible()
  await companion.openChecklist()
  await step.click()
  await assertCentered(page, 'apr18_0350')
  await expect(companion.panel).toBeVisible()
})

test.describe(() => {
  test.use({ viewport: { width: 390, height: 844 } })

  test('repeating a planner step jump re-centers on mobile and preserves back navigation', async ({
    page,
    guide,
    companion,
  }) => {
    await guide.gotoChapter('en', 'public/apr-18')
    await companion.open()
    await companion.pickTarget('fuuko_1700')
    await companion.openChecklist()
    const step = companion.active.locator('[data-plan-step] [data-plan-node="apr18_0350"]')
    await step.click()
    await expect(companion.panel).toBeHidden()
    await expect(page.locator('.planner-target-pill')).toBeVisible()
    await assertCentered(page, 'apr18_0350')

    await panViewportTo(page, 'apr18_0350', 0)
    await page.locator('.planner-target-pill button').first().click()
    await expect(companion.panel).toBeVisible()
    await companion.openChecklist()
    await step.click()
    await expect(companion.panel).toBeHidden()
    await expect(page.locator('.planner-target-pill')).toBeVisible()
    await assertCentered(page, 'apr18_0350')

    // Direct card selection followed by repeating the same planner step jump preserves browser back.
    await guide.gotoChapter('en', 'public/apr-18')
    await page.locator('.viewport').evaluate((el) => {
      const card = el.querySelector<HTMLElement>('[data-node="apr18_0350"]')!
      el.scrollTo({ top: Math.max(0, card.offsetTop - 40), left: 0, behavior: 'instant' })
    })
    await guide.openNode('apr18_0350')
    await page.locator('.planner-target-pill button').first().click()
    await expect(companion.panel).toBeVisible()
    await companion.openChecklist()
    await step.click()
    await expect(companion.panel).toBeHidden()
    await expect(page.locator('.planner-target-pill')).toBeVisible()
    await assertCentered(page, 'apr18_0350')
    await page.goBack()
    await expect(guide.drawer).toBeVisible()
    await expect(page).toHaveURL(/\/en\/guide\/public\/apr-18\?node=apr18_0350$/)
  })
})
