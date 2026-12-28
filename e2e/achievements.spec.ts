import { loadGuide } from '../scripts/planner/guide-loader.ts'
import { AFTER_STORY_CLEAR_FLAGS, plannerClearKey, setOrbCount } from '@clannad/core/save'
import { test, expect } from './fixtures.ts'
import { STEAM_ACHIEVEMENTS } from '../packages/web/src/steam-achievements.ts'
import path from 'node:path'

test.use({ viewport: { width: 1440, height: 900 } })

test('True Ending replay eligibility keeps the locked achievement checklist available', async ({
  guide,
  companion,
}) => {
  await guide.gotoChapter('en', 'after-story')
  await companion.seedProgress(setOrbCount([...AFTER_STORY_CLEAR_FLAGS.map(plannerClearKey), 'clear:43'], 13))
  await companion.openAchievements()
  await companion.target('ACH_TRUE_END').click()
  const toggle = companion.active.locator('[data-plan-completion]')
  await expect(toggle).toHaveAttribute('aria-pressed', 'false')
  await expect(companion.status).not.toContainText('Achieved')
  await companion.openChecklist()
  await expect(companion.steps.first()).toBeVisible()
  await toggle.click()
  await expect(companion.status).toContainText('Achieved')
  await expect(companion.steps).toHaveCount(0)
})

test.describe(() => {
  test.use({ viewport: { width: 1440, height: 960 } })

  test('Steam achievement visibility, filters and progress', async ({ page, guide, companion }) => {
    const prefix = 'zh'
    const { achievements } = loadGuide().catalogs.zh
    const screens = process.env.CLANNAD_ACHIEVEMENT_SCREENSHOTS
    const capture = async (name: string) => {
      if (screens) {
        await page.evaluate(() => document.fonts.ready.then(() => true))
        await page.screenshot({ path: path.join(screens, name + '.png'), animations: 'disabled' })
      }
    }
    const row = (id: string) => companion.target(id)
    const picker = companion.achievements
    const rows = picker.locator('[data-pick-target]')
    const targetFilter = page.locator('[data-plan-target]')
    const change = companion.change
    const toggle = page.locator('[data-plan-completion]')
    const summary = page.locator('[data-achievement-summary]')
    const jet = STEAM_ACHIEVEMENTS[20]
    const homeRequests: string[] = []
    page.on('request', (request) => {
      if (/planner-data-|companion-panel-/.test(request.url())) homeRequests.push(request.url())
    })
    await page.addInitScript(() => {
      if (!localStorage.getItem('clannad:progress')) localStorage.setItem('clannad:progress', '["clear:2"]')
    })
    await guide.gotoChapter(prefix, 'public/apr-16')
    await expect(page.locator('.node').first()).toBeVisible()
    await companion.openAchievements()
    await expect(picker).toBeVisible()
    await expect(rows).toHaveCount(22)
    await expect(row('ACH_FUKO')).toContainText(achievements[STEAM_ACHIEVEMENTS[3].id].title, { useInnerText: true })
    await expect(picker).toContainText('1/22', { useInnerText: true })
    await capture('picker-desktop')
    await page.locator('[data-plan-filter=incomplete]').click()
    await expect(rows).toHaveCount(21)
    await expect(row('ACH_FUKO')).toHaveCount(0)
    await page.locator('[data-plan-filter=all]').click()
    await row('ACH_SCENARIO_CLEAR').click()
    await expect(companion.active).toContainText('1/21', { useInnerText: true })
    await expect(row(jet.id).locator('strong')).toHaveText(achievements[jet.id].title, { useInnerText: true })
    await capture('clannad-meta-desktop')
    await row('ACH_PROLOGUE').click()
    await capture('prologue-desktop')
    await toggle.click()
    await expect(toggle).toHaveAttribute('aria-pressed', 'true')
    await change.click()
    await row('ACH_SCENARIO_CLEAR').click()
    await expect(companion.active).toContainText('2/21', { useInnerText: true })
    await expect(row('ACH_PROLOGUE')).toHaveCount(0)
    await row(jet.id).click()
    await expect(summary).toContainText(achievements[jet.id].title, { useInnerText: true })
    await toggle.click()
    await expect(summary).toContainText(achievements[jet.id].title, { useInnerText: true })
    await change.click()
    await expect(row(jet.id).locator('strong')).toHaveText(achievements[jet.id].title, { useInnerText: true })
    await row(jet.id).click()
    await toggle.click()
    await change.click()
    await row('ACH_GAMEBOOK').click()
    await companion.openChecklist()
    const steps = page.locator('[data-plan-step] [data-plan-node]')
    await expect(steps.last()).toBeVisible()
    await change.click()
    await row('ACH_ALL_LIGHTS').click()
    await expect(page.locator('[data-active-target] [role=progressbar]')).toHaveAttribute('aria-valuemax', '13')
    const orbs = page.locator('[data-plan-pivot]')
    const orbCount = await orbs.count()
    expect(orbCount).toBeGreaterThan(0)
    expect(orbCount).toBeLessThanOrEqual(3)
    await toggle.click()
    await expect(orbs).toHaveCount(0)
    await toggle.click()
    await change.click()
    for (const query of [jet.id, achievements[jet.id].title, achievements[jet.id].description]) {
      await targetFilter.fill(query)
      await expect(rows).toHaveCount(1)
    }
    await row(jet.id).click()
    await expect(page.locator('.node[data-node=apr16_0210][data-planner-node=critical]')).toBeVisible()
    await companion.openChecklist()
    const check = page.locator('[data-plan-step] input').first()
    await check.check()
    await expect(check).toBeChecked()
    await expect(page.locator('.planner-target-pill')).toContainText(achievements[jet.id].title, { useInnerText: true })
    await capture('jet-saito-desktop')
    homeRequests.length = 0
    await page.goto('/' + prefix + '/')
    await expect(page.locator('.home-continue-link')).toContainText(achievements[jet.id].title, { useInnerText: true })
    expect(homeRequests).toEqual([])
    await page.locator('.home-continue-link').click()
    await change.click()
    await expect(picker).toBeVisible()
  })
})

test.describe(() => {
  test.use({ viewport: { width: 375, height: 812 } })
  test('achievement categories fit below mobile tabs', async ({ page, guide, companion }) => {
    for (const prefix of ['zh', 'en']) {
      await guide.gotoChapter(prefix, 'public/apr-16')
      await companion.openAchievements()
      const picker = companion.achievements
      await expect(picker).toBeVisible()
      await expect(page.locator('[data-category]')).toHaveCount(4)
      const mobileFit = await page.locator('.planner-panel').evaluate((el) => ({
        panelScrollWidth: el.scrollWidth,
        panelClientWidth: el.clientWidth,
        docScrollWidth: document.documentElement.scrollWidth,
        innerWidth,
        overflowingCategories: [...el.querySelectorAll('[data-category]')].filter(
          (button) => button.scrollWidth > button.clientWidth,
        ).length,
      }))
      expect(mobileFit.panelScrollWidth).toBeLessThanOrEqual(mobileFit.panelClientWidth)
      expect(mobileFit.docScrollWidth).toBeLessThanOrEqual(mobileFit.innerWidth)
      expect(mobileFit.overflowingCategories).toBe(0)
      const ending = companion.body.locator('[data-category=ending]')
      await ending.evaluate((el) => el.scrollIntoView({ block: 'start' }))
      expect(await companion.body.evaluate((el) => el.scrollTop)).toBeGreaterThan(0)
      const tabsBottom = await companion.panel.getByRole('tablist').evaluate((el) => el.getBoundingClientRect().bottom)
      expect(await ending.evaluate((el) => el.getBoundingClientRect().top)).toBeGreaterThanOrEqual(tabsBottom)
      const screens = process.env.CLANNAD_ACHIEVEMENT_SCREENSHOTS
      if (prefix === 'zh' && screens)
        await page.screenshot({ path: path.join(screens, 'picker-mobile-375.png'), animations: 'disabled' })
    }
  })
})

test('overview Steam achievements keep browse-mode save badges and sidebar counts', async ({
  page,
  guide,
  companion,
}) => {
  const pill = page.locator('[data-node="apr16_0410"] .node-actions .save-point-pill')
  const navCount = page.locator('.nav [aria-current=page] [data-save-count]')
  const markers = page.locator('.nav [data-save-count]')
  await page.addInitScript(() => {
    localStorage.setItem('clannad:progress', JSON.stringify(['clear:2']))
  })
  await guide.gotoChapter('en', 'public/apr-16')
  await guide.toggleSaveHints()
  await expect(pill).toBeVisible()
  await expect(navCount).toHaveAttribute('data-save-count', '1')
  const browseCount = await markers.count()
  expect(browseCount).toBeGreaterThan(1)
  await companion.openAchievements()
  await companion.target('ACH_ALL_LIGHTS').click()
  await expect(companion.panel.locator('[data-active-target="ACH_ALL_LIGHTS"]')).toBeVisible()
  await expect(pill).toBeVisible()
  await expect(navCount).toHaveAttribute('data-save-count', '1')
  await expect(markers).toHaveCount(browseCount)
  await companion.change.click()
  await companion.target('ACH_FUKO').click()
  await expect(companion.panel.locator('[data-plan-status=collected]')).toBeVisible()
  await expect(pill).toHaveCount(0)
  await expect(markers).toHaveCount(0)
})
