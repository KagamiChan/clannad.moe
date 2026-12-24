import type { Page } from '@playwright/test'
import { loadGuide } from '../scripts/planner/guide-loader.ts'
import { test, expect } from './fixtures.ts'
import { nodeIndex, waitForHydration } from './helpers.ts'
import { STEAM_ACHIEVEMENTS } from '../packages/web/src/steam-achievements.ts'
import { AFTER_STORY_CLEAR_FLAGS } from '@clannad/core/save'
import { syntheticGlobal } from '../scripts/test/save-fixture.ts'
import messages from '../packages/web/messages/en.json' with { type: 'json' }
import path from 'node:path'

test.use({ viewport: { width: 1440, height: 900 } })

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
    const steps = page.locator('[data-plan-step] [data-plan-node]')
    await expect(steps.last()).toBeVisible()
    await change.click()
    await row('ACH_ALL_LIGHTS').click()
    await expect(page.locator('[data-active-target] [role=progressbar]')).toHaveAttribute('aria-valuemax', '13')
    const orbs = page.locator('[data-plan-pivot]')
    expect((await orbs.count()) > 0 && (await orbs.count()) <= 3).toBeTruthy()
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
      expect(
        await page
          .locator('.planner-panel')
          .evaluate(
            (el) =>
              el.scrollWidth <= el.clientWidth &&
              document.documentElement.scrollWidth <= innerWidth &&
              [...el.querySelectorAll('[data-category]')].every((button) => button.scrollWidth <= button.clientWidth),
          ),
      ).toBeTruthy()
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

for (const [current, answer] of [
  [{ apr16_0410: 'apr16_0430' }, 'skip'],
  [{ apr16_0410: 'apr16_0420', apr18_0520: null }, 'apr21_0030'],
] as const) {
  test('forced observation auto-binds ' + answer + ' for the recorded run', async ({ page, guide, companion }) => {
    await page.addInitScript((current) => {
      localStorage.setItem('clannad:plannerTarget', JSON.stringify('sunohara_0560'))
      localStorage.setItem('clannad:plannerHistory', JSON.stringify({ start: 'apr21_0371', current }))
    }, current)
    await guide.gotoChapter('en', 'public/apr-21', 'apr21_0371')
    await companion.open()
    await expect(companion.panel.locator('[data-plan-history=apr20_0210]')).toBeVisible()
    await expect(companion.panel.locator('[data-plan-history=apr21_0030]')).toHaveCount(0)
  })
}

test('an uncarded exit keeps its choice label in history and confirmed answers', async ({ page, guide, companion }) => {
  await page.addInitScript(() => {
    localStorage.setItem('clannad:plannerTarget', JSON.stringify('fuuko_1700'))
    localStorage.setItem('clannad:plannerHistory', JSON.stringify({ start: 'fuuko_0500' }))
  })
  await guide.gotoChapter('en', 'fuuko', 'fuuko_0500')
  await companion.open()
  const question = companion.panel.locator('[data-plan-history=fuuko_0190]')
  const title = companion.panel.locator('label:has([data-plan-history=fuuko_0190]) > span').first()
  await expect(title).toHaveText(/\S/)
  const questionTitle = await title.innerText()
  const option = question.locator('option[value=fuuko_0190]')
  await expect(option).toHaveText(/\S/)
  const choice = await option.innerText()
  const hint = companion.panel.locator('label:has([data-plan-history=fuuko_0190]) small')
  if (await hint.count()) await expect(hint).toContainText(choice)
  await question.selectOption('fuuko_0190')
  const answer = companion.panel.locator('[data-answer=fuuko_0190]')
  await expect(answer).toContainText(questionTitle)
  await expect(answer).toContainText(choice)
})

test('skipped choice history', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-18', 'apr18_0810')
  await expect(page.locator('.node-main').first()).toBeVisible()
  await companion.open()
  const panel = companion.panel
  await companion.pickTarget('kotomi_0950')
  await panel.locator('[data-plan-from-card]').click()
  await expect(panel.locator('[data-plan-history=apr18_0550]')).toHaveCount(0)
  await expect(panel.locator('[data-plan-history=apr15_0290] option[value=skip]')).toHaveCount(0)
  await expect(panel.locator('[data-plan-history=apr16_0410] option[value=skip]')).toBeAttached()
  for (const [key, value] of Object.entries({
    apr15_0290: 'apr15_0300',
    apr17_0540: 'apr17_0550',
    apr18_0670: 'apr18_0680',
    apr16_0410: 'skip',
    apr18_0460: 'apr18_0470',
    apr17_0260: 'apr17_0270',
  }))
    await companion.selectHistory(key, value)
  expect(
    await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:plannerHistory')!).current.apr16_0410),
  ).toBe(null)
  await expect(panel.locator('[data-plan-status=conditional] [data-plan-step]').first()).toBeVisible()
})

test('rewind clears conflicting history and recovers a route', async ({ page, guide, companion }) => {
  const panel = companion.panel
  const rewind = panel.locator('[data-plan-rewind]')
  await guide.gotoChapter('zh', 'public/apr-18', 'apr18_0290')
  await expect(page.locator('.node-main').first()).toBeVisible()
  await companion.open()
  await companion.pickTarget('kotomi_0950')
  await panel.locator('[data-plan-from-card]').click()
  const book = panel.locator('[data-plan-history=apr17_0260]')
  await expect(book.locator('option[value=skip]')).toBeAttached()
  await expect(panel.locator('[data-plan-history=apr15_0290] option[value=skip]')).toHaveCount(0)
  await panel.locator('[data-plan-history=apr17_0230]').selectOption('skip')
  await expect(rewind.locator('[data-plan-node=apr17_0240]')).toBeVisible()
  await expect(book).toHaveCount(0)
  expect(
    await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:plannerHistory')!).current.apr17_0230),
  ).toBe(null)
  await panel.locator('[data-plan-from-title]').click()
  await page.evaluate((flags) => {
    localStorage.setItem('clannad:progress', JSON.stringify(flags.map((flag) => 'clear:' + flag)))
    localStorage.setItem('clannad:plannerTarget', JSON.stringify('after_story_0970'))
  }, AFTER_STORY_CLEAR_FLAGS)
  await guide.gotoChapter('zh', 'after-story', 'after_story_0430')
  await expect(page.locator('.node-main').first()).toBeVisible()
  await companion.open()
  const help = panel.locator('[data-plan-history=apr20_0210]')
  await help.selectOption('apr20_0230')
  await expect(rewind.locator('[data-plan-node=apr20_0220]')).toHaveAttribute('href', /apr-20\?node=apr20_0220$/)
  await rewind.locator('[data-plan-node=apr20_0220]').click()
  await expect(page).toHaveURL((url) => url.href.endsWith('/public/apr-20?node=apr20_0220'))
})

test('Save Hints toggle persists navigation markers across chapters', async ({ page, guide }) => {
  const toggle = guide.hints
  const markers = page.locator('.nav [data-save-count]')
  const pill = page.locator('[data-node="apr16_0410"] .node-actions .save-point-pill')
  const card = page.locator('[data-save-point]')
  const storage = () => page.evaluate(() => localStorage.getItem('clannad:saveHints'))
  await guide.gotoChapter('zh', 'public/apr-16', 'apr16_0410')
  await expect(page.locator('.node-main').first()).toBeVisible()
  await expect(toggle).toHaveAttribute('aria-pressed', 'false')
  await expect(markers.or(pill).or(card)).toHaveCount(0)
  await guide.toggleSaveHints()
  await expect(pill).toBeVisible()
  expect(await storage()).toBe('true')
  await expect(markers.filter({ visible: true }).first()).toBeVisible()
  await expect(page.locator('.nav [aria-current=page] [data-save-count]')).toHaveAttribute('data-save-count', '1')
  await expect(card).toHaveAttribute('data-save-point', 'cross-route')
  const apr16Arm = card.locator('[data-save-arm="apr16_0420"]')
  await expect(apr16Arm).not.toHaveAttribute('open')
  await apr16Arm.locator('> summary').click()
  await expect(apr16Arm.getByRole('button').nth(1)).toBeVisible()
  await guide.toggleSaveHints()
  await expect(pill).not.toBeAttached()
  await expect(markers.or(card)).toHaveCount(0)
  expect(await storage()).toBe('false')
  await guide.toggleSaveHints()
  await guide.gotoChapter('zh', 'public/apr-15', 'apr15_0020')
  await expect(card).toBeVisible()
  await expect(card.locator('[data-save-arm]').first()).toHaveAttribute('open')
  await guide.gotoChapter('zh', 'public/apr-18', 'apr18_0290')
  await expect(card).toBeVisible()
  await expect(card.locator('[data-save-follow-up]')).toHaveCount(1)
  const apr18Arm = card.locator('[data-save-arm="apr18_0310"]')
  await expect(apr18Arm).not.toHaveAttribute('open')
  await apr18Arm.locator('> summary').click()
  await expect(apr18Arm.locator('[data-save-prior-group]')).toHaveCount(3)
  const prior = apr18Arm.locator('[data-save-prior] details').first()
  await expect(prior).not.toHaveAttribute('open')
  await prior.locator('summary').click()
  await expect(prior).toHaveAttribute('open')
  await expect(prior.locator('div > span').first()).toBeVisible()
})

test('Save Hints filter AFTER STORY prerequisites by recorded history', async ({ page, guide }) => {
  const card = page.locator('[data-save-point]')
  await guide.gotoChapter('zh', 'after-story', 'after_story_0430')
  await guide.toggleSaveHints()
  const nodes = nodeIndex('zh')
  await card.locator('[data-save-arm="after_story_0450"] > summary').click()
  await card.locator('[data-save-arm="after_story_0440"] > summary').click()
  const akio = card.getByRole('button', { name: nodes.after_story_0590.text })
  await expect(akio.locator('..').locator('[data-save-requires]')).toContainText('11')
  const yoshino = card.getByRole('button', { name: nodes.after_story_0970.text })
  await expect(yoshino.locator('..').locator('..').locator('[data-save-prior]')).toBeVisible()
  await page.evaluate(() =>
    localStorage.setItem('clannad:plannerHistory', JSON.stringify({ school: { apr20_0210: 'apr20_0230' } })),
  )
  await page.reload()
  await card.locator('[data-save-arm="after_story_0450"] > summary').click()
  await card.locator('[data-save-arm="after_story_0440"] > summary').click()
  await expect(akio).toBeVisible()
  await expect(yoshino).toHaveCount(0)
  await page.evaluate(() => localStorage.removeItem('clannad:plannerHistory'))
})

test('Save Hints in the plan follow the selected target and checked progress', async ({ page, guide, companion }) => {
  await guide.gotoChapter('zh', 'public/apr-18')
  await guide.toggleSaveHints()
  await companion.open()
  await companion.pickTarget('kotomi_0950')
  await expect(page.locator('[data-plan-step] [data-plan-node="apr18_0300"]')).toBeVisible()
  await expect(page.locator('[data-save-here="apr18_0290"]')).toHaveCount(0)
  await companion.change.click()
  await page.locator('[data-category=event]').click()
  await companion.pickTarget('tomoyo_0520')
  await companion.tab('progress').click()
  await page.locator('details:has([data-plan-clear="15"]) > summary').click()
  await page.locator('[data-plan-clear="15"]').check()
  await companion.tab('plan').click()
  await expect(page.locator('[data-plan-step] [data-plan-node="apr18_0310"]')).toBeVisible()
  await expect(page.locator('[data-save-here="apr18_0290"]')).toHaveCount(0)
  await companion.change.click()
  await page.locator('[data-category=ending]').click()
  await guide.gotoChapter('zh', 'public/apr-24')
  await companion.open()
  await companion.pickTarget('fuuko_1700')
  const hint = page.locator('[data-save-here="apr24_0780"]')
  await expect(hint).toBeVisible()
  const detail = hint.locator('..').locator('[data-save-other]')
  await expect(detail).not.toHaveAttribute('open')
  await detail.locator('summary').click()
  await expect(detail.locator('p').first()).toBeVisible()
  await guide.toggleSaveHints()
  await expect(hint).not.toBeAttached()
  await expect(page.locator('[data-save-here]')).toHaveCount(0)
})

test.describe(() => {
  test.use({ viewport: { width: 390, height: 844 } })

  test.use({ serviceWorkers: 'block' })

  test('the import warning is independent of the node index and never reveals an ending', async ({
    page,
    guide,
    companion,
  }) => {
    let release!: () => void
    const pending = new Promise<void>((resolve) => {
      release = resolve
    })
    await page.route(/\/assets\/node-index-en-.*\.(?:js|json)/, async (route) => {
      await pending
      await route.continue()
    })
    await guide.gotoChapter('en', 'public/apr-20')
    const warning = companion.panel.locator('[data-save-warning]')
    try {
      await companion.open('progress')
      await expect(warning).toHaveText(/\S/)
      await expect(warning).not.toContainText(nodeIndex('en').after_story_1860.text)
    } finally {
      release()
    }
    await expect(warning).not.toContainText(nodeIndex('en').after_story_1860.text)
    await expect(warning).not.toContainText(/after_story_/)
  })
})

test.describe(() => {
  test.use({ viewport: { width: 390, height: 844 } })

  for (const lang of ['en', 'zh', 'ja'] as const)
    test(`save import help stays concise in ${lang}`, async ({ page, guide, companion }) => {
      await guide.gotoChapter(lang, 'intro')
      const panel = companion.panel
      const warning = panel.locator('[data-save-warning]')
      await companion.open()
      await companion.tab('progress').click()
      await expect(warning).toBeVisible()
      await expect(warning).toHaveText(/\S/)
      await expect(warning).not.toContainText(/global\.sav|save999\.sav/)
      await page.keyboard.press('Escape')
      await expect(panel).toBeHidden()
    })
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

test.describe(() => {
  test.use({ viewport: { width: 1360, height: 920 } })

  test('School Life prerequisites and ending completions update event availability', async ({
    page,
    guide,
    companion,
  }) => {
    test.slow()
    const panel = companion.panel
    const active = companion.active
    const progress = companion.tab('progress')
    const plan = companion.tab('plan')
    const change = companion.change
    const button = (name: string | RegExp) => panel.getByRole('button', { name })
    const tick = active.locator('[data-plan-step] input').first()
    const orbs = companion.orbInput()
    await guide.gotoChapter('zh', 'after-story', 'after_story_0010')
    await companion.open()
    expect(
      await panel.evaluate((el) => {
        const drag = new DataTransfer()
        drag.setData('text/plain', 'text')
        return el.dispatchEvent(new DragEvent('dragover', { bubbles: true, cancelable: true, dataTransfer: drag }))
      }),
    ).toBe(true)
    const meters = panel.locator('.companion-summary').getByRole('progressbar')
    await panel.locator('[data-plan-target]').fill('公共路线')
    expect(
      await meters.evaluateAll((bars) =>
        bars.map((bar) => [bar.getAttribute('aria-valuenow'), bar.getAttribute('aria-valuemax')]),
      ),
    ).toEqual([
      ['0', '13'],
      ['0', '12'],
    ])
    await expect(panel.locator('[data-pick-target]')).toHaveCount(4)
    await panel.locator('[data-category=event]').click()
    await panel.locator('[data-plan-target]').fill('公共路线')
    await expect(panel.locator('[data-pick-target]')).toHaveCount(2)
    await panel.locator('[data-plan-target]').clear()
    // The chart is in AFTER STORY, but the target is a School Life award.
    await panel.locator('[data-category=orb]').click()
    await companion.pickTarget('tomoyo_0930')
    await expect(panel.locator('[data-plan-status=blocked]')).toBeVisible()
    await expect(panel.locator('[data-plan-unlock]')).toHaveCount(0)

    const prerequisite = active.getByRole('listitem')
    await expect(prerequisite).toHaveCount(1)
    await prerequisite.locator('[data-plan-pivot=misae_0140]').click()
    await expect(panel.locator('[data-active-target=misae_0140]')).toBeVisible()
    await change.click()
    await page.evaluate(() => Object.defineProperty(window, 'showDirectoryPicker', { value: undefined }))
    await progress.click()
    const chooser = page.waitForEvent('filechooser')
    await button('选择存档文件夹').click()
    expect(
      await (await chooser).element().evaluate((input) => input instanceof HTMLInputElement && input.webkitdirectory),
    ).toBeTruthy()
    await orbs.fill('1')
    await plan.click()
    async function checkWishes(unlocked: boolean) {
      await panel.locator('[data-category=event]').click()
      for (const id of ['nagisa_1330', 'nagisa_1360']) {
        await companion.pickTarget(id)
        if (unlocked) await expect(tick).toBeVisible()
        else {
          await expect(panel.locator('[data-plan-status=blocked]')).toBeVisible()
          await expect(active.locator('[data-plan-pivot=fuuko_1700]')).toBeVisible()
          await expect(tick).toHaveCount(0)
        }
        await change.click()
      }
    }
    await checkWishes(false)
    for (const ending of ['fuuko_1860', 'fuuko_1870']) {
      for (const marked of [true, false]) {
        await panel.locator('[data-category=ending]').click()
        await companion.pickTarget(ending)
        const completion = active.locator('[data-plan-completion]')
        await expect(completion).toHaveAttribute('aria-pressed', String(!marked))
        await completion.click()
        await expect(completion).toHaveAttribute('aria-pressed', String(marked))
        expect(
          await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:progress')!).includes('clear:2')),
        ).toBe(marked)
        await change.click()
        await checkWishes(marked)
      }
    }
    await companion.pickTarget('tomoyo_0520')
    await expect(panel.locator('[data-plan-status=blocked]')).toBeVisible()
    await expect(active.getByRole('listitem')).toContainText(nodeIndex('zh').tomoyo_0800.text)
    await expect(active.locator('[data-plan-pivot=nagisa_1690]')).toBeVisible()
    await progress.click()
    const schoolSummary = panel.locator('details:has([data-plan-clear="15"]) > summary')
    await schoolSummary.click()
    const clear = (flag: number) => panel.locator('[data-plan-clear="' + flag + '"]')
    await clear(2).check()
    await clear(15).check()
    await plan.click()
    const steps = active.locator('[data-plan-step] [data-plan-node]')
    const combo = await steps.evaluateAll((items) => items.map((item) => item.getAttribute('data-plan-node')))
    for (const id of [
      'apr15_0270',
      'apr17_0550',
      'apr18_0310',
      'apr18_0350',
      'tomoyo_0080',
      'tomoyo_0400',
      'tomoyo_0500',
    ]) {
      expect(combo.includes(id), id).toBeTruthy()
    }
    expect(combo.includes('apr18_0560') || combo.includes('apr19_0260')).toBeTruthy()
    await change.click()
    await checkWishes(true)
    await progress.click()
    if (!(await clear(2).isVisible())) await schoolSummary.click()
    await clear(2).uncheck()
    await clear(15).uncheck()
    await schoolSummary.click()
  })
})

test('manual orbs unlock AFTER STORY and replay restores step checks', async ({ page, guide, companion }) => {
  const panel = companion.panel
  const active = companion.active
  const progress = companion.tab('progress')
  const plan = companion.tab('plan')
  const change = companion.change
  const button = (name: string | RegExp) => panel.getByRole('button', { name })
  const tick = active.locator('[data-plan-step] input').first()
  const orbs = companion.orbInput()
  await guide.gotoChapter('zh', 'after-story', 'after_story_0010')
  await companion.open()
  await progress.click()
  await orbs.fill('13')
  const meters = panel.locator('.companion-summary').getByRole('progressbar')
  await expect(meters.first()).toHaveAttribute('aria-valuenow', '13')
  await expect(button(/同步标记已解锁/)).toBeVisible()
  await expect(panel.locator('[data-orb-source]:checked')).toHaveCount(0)
  await button('重置进度').click()
  await expect(button('确认重置')).toBeVisible()
  await plan.click()
  await panel.locator('[data-category=event]').click()
  await companion.pickTarget('after_story_1250')
  const card = panel.locator('[data-plan-unlock]')
  await expect(card).toContainText('0/12')
  await expect(active.locator('li:visible')).toHaveCount(0)
  await expect(card.locator('[data-plan-pivot]')).toHaveCount(12)
  await expect(page.locator('.companion-active-dot')).toHaveCount(0)
  await expect(card.locator('details[open]')).toHaveCount(0)
  await card.locator('> button').click()
  await expect(panel.locator('[data-plan-status=reachable]')).toBeVisible()
  await expect(tick).toBeVisible()
  await expect(panel.locator('[data-plan-history], [data-plan-from-card]')).toHaveCount(0)
  await expect(page.locator('.companion-active-dot')).toBeVisible()
  await expect(active.locator('[data-plan-step]')).toHaveCount(3)
  expect(
    await active
      .locator('[data-plan-step] [data-plan-node]')
      .evaluateAll((items) => items.map((item) => item.getAttribute('data-plan-node'))),
  ).toEqual(['after_story_0440', 'after_story_0810', 'after_story_0840'])
  await tick.check()
  await change.click()
  await companion.pickTarget('nagisa_1330')
  await change.click()
  await companion.pickTarget('after_story_1250')
  await expect(tick).toBeChecked()
  await panel.locator('[data-plan-completion]').click()
  await expect(panel.locator('[data-plan-status=collected]')).toBeVisible()
  await expect(page.locator('.companion-active-dot')).toHaveCount(0)
  await companion.status.getByRole('button').click()
  await expect(tick).not.toBeChecked()
  await panel.locator('[data-plan-completion]').click()
  await expect(tick).toBeChecked()
  await expect(companion.status.getByRole('button')).toHaveCount(0)
  await progress.click()
  await expect(button('确认重置')).toHaveCount(0)
  await expect(orbs).toHaveValue('13')
  await expect(panel.locator('[data-orb-source]')).toHaveCount(14)
  await panel.locator('details:has([data-plan-clear="43"]) > summary').click()
  expect(
    await panel
      .locator('[data-plan-clear]:visible')
      .evaluateAll((elements) => elements.map((el) => el.getAttribute('data-plan-clear'))),
  ).toEqual(['32', '43'])
  const tabs = panel.locator('[role=tablist]').locator('..')
  expect(await tabs.evaluate((el) => el.clientWidth === el.parentElement!.parentElement!.clientWidth)).toBeTruthy()
  await panel.locator('details:has([data-plan-clear="15"]) > summary').click()
  await button('清除全部 12 项').click()
  await button(/同步标记已解锁/).click()
  await expect(orbs).toHaveValue('13')
  await orbs.fill('12')
  await panel.locator('details:has([data-orb-source]) > summary').click()
  for (const flag of [8, 11, 7, 14]) await panel.locator('[data-orb-source="' + flag + '"]').check()
  await plan.click()
  await change.click()
  await panel.locator('[data-category=ending]').click()
  await expect(panel.locator('[data-recommend-target=nagisa_1330]')).toBeVisible()
  await companion.pickTarget('after_story_1740')
  await expect(active.getByRole('listitem').filter({ hasText: /13/ }).first()).toBeVisible()
  await expect(active.locator('[data-plan-pivot=nagisa_1330]')).toBeVisible()
  await change.click()
  await panel.locator('[data-category=orb]').click()
  await companion.pickTarget('after_story_1830')
  await expect(panel.locator('[data-plan-status=blocked]')).toBeVisible()
  await expect(active.locator('li')).toHaveCount(1)
  await expect(active.locator('[data-plan-pivot=nagisa_1330]')).toBeVisible()
  await active.locator('[data-plan-pivot=nagisa_1330]').click()
  await progress.click()
  await panel.locator('[data-plan-clear="32"]').check()
  await plan.click()
  await companion.status.getByRole('button').click()
  await expect(tick).toBeVisible()
  await progress.click()
})

test('import recommendations retain manual answers and flag orb discrepancies', async ({ page, guide, companion }) => {
  const panel = companion.panel
  const active = companion.active
  const progress = companion.tab('progress')
  const plan = companion.tab('plan')
  const change = companion.change
  const button = (name: string | RegExp) => panel.getByRole('button', { name })
  await guide.gotoChapter('zh', 'after-story', 'after_story_0010')
  await companion.open()
  await panel.locator('[data-category=event]').click()
  await companion.pickTarget('nagisa_1330')
  await progress.click()
  const flags = new Array<number>(120).fill(0)
  flags[0] = 13
  flags[56] = 2 // Unknown carryover keeps the manual question available.
  flags[32] = 1
  await button('重置进度').click()
  for (const flag of AFTER_STORY_CLEAR_FLAGS) flags[flag] = 1
  await companion.uploadSaves({
    name: 'replay.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from(syntheticGlobal(flags)),
  })
  await expect(panel.locator('.save-result[data-kind=global]')).toBeVisible()
  await expect(button('确认重置')).toHaveCount(0)
  await plan.click()
  await expect(companion.status.getByRole('button')).toBeVisible()
  await change.click()
  await panel.locator('[data-category=orb]').click()
  await companion.pickTarget('after_story_0630')
  const question = panel.locator('[data-plan-history=nagisa_1780]')
  await expect(question).toBeVisible()
  await expect(question.locator('option[value=skip]')).toHaveCount(0)
  await question.selectOption('nagisa_1800')
  await expect(active.locator('[data-plan-rewind]')).toBeVisible()
  await progress.click()
  await companion.orbInput().fill('12')
  await button('按最新进度推荐下一条路线').click()
  await companion.pickTarget('after_story_1860')
  await expect(active.locator('[data-answer=nagisa_1780]')).toBeVisible()
  const optional = active.locator('[data-plan-history=apr20_0210]')
  await expect(optional).toBeVisible()
  await expect(active.locator('label:has([data-plan-history]) small')).toHaveCount(0)
  await optional.selectOption('skip')
  await expect(active.locator('[data-answer=apr20_0210]')).toBeVisible()
  expect((await panel.locator('[data-plan-status]').getAttribute('data-plan-status')) ?? '').toMatch(
    /^(reachable|conditional)$/,
  )
  await active.locator('[data-answer=apr20_0210]').click()
  await change.click()
  await panel.locator('[data-category=event]').click()
  await companion.pickTarget('nagisa_1360')
  await expect(active.locator('[data-answer]')).toHaveCount(0)
  await change.click()
  await companion.pickTarget('after_story_1250')
  await expect(active.locator('[data-answer=nagisa_1780]')).toBeVisible()
  await active.locator('[data-plan-step] [data-plan-node]').first().click()
  await expect(page.locator('.node.focused[data-planner-node=critical]')).toBeVisible()
  await active.locator('[data-plan-from-card]').click()
  await active.locator('[data-plan-from-title]').click()
  await expect(active.locator('[data-answer=nagisa_1780]')).toBeVisible()
  await page.keyboard.press('Escape')
  await expect(panel).toBeHidden()
  await expect(page.locator('.drawer:visible')).toHaveCount(0)

  await companion.open()
  await progress.click()
  flags[0] = 12
  for (const flag of [7, 8, 10, 11, 14, 33]) flags[flag] = 1
  await companion.uploadSaves({
    name: 'all.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from(syntheticGlobal(flags)),
  })
  await expect(panel.locator('.save-result[data-file="all.sav"]')).toBeVisible()
  await button('按最新进度推荐下一条路线').click()
  const mismatch = panel.locator('.planner-panel > div:has([data-plan-target]) + div:not([data-target-picker])')
  await expect(mismatch).toBeVisible()
  await expect(mismatch).toContainText('14')
  await panel.locator('[data-plan-target]').fill('公共路线')
  await expect(mismatch).toHaveCount(0)
  await panel.locator('[data-category=orb]').click()
  await expect(mismatch).toHaveCount(0)
})

test('persisted progress restores checked controls and home continue link', async ({ page, guide, companion }) => {
  await guide.gotoChapter('zh', 'public/apr-21')
  await companion.seedProgress(['apr26_0010', 'apr21_0080', '光玉 1', 'FakeGF'])
  await companion.open('progress')
  await expect(page.getByLabel('当前光玉数', { exact: true })).toBeVisible()
  await expect(page.getByLabel('当前光玉数', { exact: true })).toHaveValue('1')
  await expect(companion.panel.getByLabel('伪女友事件', { exact: true })).toBeChecked()
  await guide.closeDrawer()
  // Returning players see a client-side continue link on the homepage with zero hydration mismatch.
  await page.goto('/zh/')
  await expect(page.locator('.home-continue-link')).toBeVisible()
  await expect(page.locator('.home-continue-link')).toHaveAttribute('href', '/zh/guide/public/apr-21')
})

test('route notes expand and navigate to the selected condition', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-14')
  await companion.open()
  await companion.pickTarget('misae_0140')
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

test('target picker loads once and shows ending recipes', async ({ page, guide, companion }) => {
  const bundles: string[] = []
  page.on('request', (request) => {
    if (/\/assets\/companion-panel-[^/]+\.js/.test(request.url())) bundles.push(request.url())
    expect(!request.url().includes('reachability.bdd')).toBeTruthy()
  })
  await guide.gotoChapter('en', 'public/apr-14')
  await expect(page.locator('.node').first()).toBeVisible()
  expect(bundles, 'companion graph is absent from initial guide requests').toEqual([])
  await companion.open()
  const target = page.locator('[data-plan-target]')
  await expect(target).toBeVisible()
  const cards = page.locator('[data-pick-target]')
  const active = companion.active
  const changeTarget = companion.change
  const targetLabels = await cards.evaluateAll((items) => items.map((item) => item.textContent?.trim() ?? ''))
  expect(targetLabels.length).toBe(49)
  await expect(page.locator('[data-recommend-target]').first()).toHaveAttribute('data-recommend-target', 'misae_0140')
  await page.locator('[data-plan-filter=bad]').click()
  await expect(cards).toHaveCount(30)
  await page.locator('[data-plan-filter=all]').click()
  await target.fill('Misae')
  await expect(cards).toHaveCount(2)
  await target.clear()
  expect(new Set(targetLabels).size, 'ending targets have distinct labels').toBe(targetLabels.length)
  for (const id of ['fuuko_1860', 'after_story_1860']) {
    const { safeTag, guideNote, guideNoteSegments } = nodeIndex('en')[id].endingMeta!
    const card = companion.target(id)
    await expect(card.getByText(safeTag, { exact: true })).toHaveCount(1)
    expect(await card.getAttribute('aria-label')).toBeNull()
    await companion.pickTarget(id)
    const summaryTag = active.locator('div:has(> strong) + p')
    await expect(summaryTag).toHaveText(safeTag)
    await expect(active).toHaveAttribute('data-active-target', id)
    const note = active.locator('> div:has([data-change-target]) > p')
    await expect(note).toBeVisible()
    await expect(note).toHaveText(guideNote)
    for (const segment of guideNoteSegments ?? []) {
      if (segment.kind !== 'ref' || segment.ref.kind !== 'node') continue
      const { sectionId, nodeId } = segment.ref
      await expect(note.locator(`a[href="/en/guide/${sectionId}?node=${nodeId}"]`)).toHaveText(segment.text)
    }
    await changeTarget.click()
  }
  expect(bundles.length, 'companion graph is requested exactly once on open').toBe(1)
})

test('chart overlay follows the target and can be hidden and restored', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-14')
  await companion.open()
  const active = companion.active
  const changeTarget = companion.change
  const overlayToggle = active.locator('[data-planner-overlay-toggle]')
  const pill = page.locator('.planner-target-pill')
  await companion.pickTarget('fuuko_1700')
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
  await expect(page.locator('[data-plan-step] [data-plan-node=apr15_0120]')).toBeVisible()
  await changeTarget.click()
})

test('blocked target pivots to a conditional plan with linked route notes', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-14')
  await companion.open()
  const active = companion.active
  const overlayToggle = active.locator('[data-planner-overlay-toggle]')
  const pill = page.locator('.planner-target-pill')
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
  const step = page.locator('[data-plan-step=critical] [data-plan-node=misae_0030]')
  const plannerLabels = nodeIndex('en')
  const notes = companion.notes
  await notes.locator('summary').click()
  await notes.locator('[data-plan-node=apr18_0260]').click()
  await expect(page.locator('.node.focused[data-node=apr18_0260]')).toBeVisible()
  await expect(companion.panel, 'Desktop keeps My Guide open when jumping to a step').toHaveCount(1)
  expect((await step.innerText()).trim()).toBe(plannerLabels.misae_0030.text)
  await expect(page.locator('[data-plan-target]')).toHaveCount(0)
  await expect(page.locator('.planner-panel [aria-pressed]:not([data-planner-overlay-toggle])')).toHaveCount(0)
  await expect(active).toHaveAttribute('data-active-target', 'misae_0140')
  await expect(page.locator('[data-plan-step=free]')).toHaveCount(0)
  await expect(active.locator('[data-plan-step=recommended] [data-plan-node=apr14_0040]')).toBeVisible()
  await expect(active.locator('[data-plan-node=apr14_0050]')).toHaveCount(0)
  await expect(decisions.locator('[data-plan-node=misae_0040], strong')).toHaveCount(0)
  await expect(decisions.locator('a')).toHaveCount(await decisions.count())
  expect((await decisions.allInnerTexts()).join(' ')).not.toContain('✕')
  await step.click()
  const trapCard = guide.chartCard('misae_0040')
  await expect(page.locator('.node[data-node=misae_0040][data-planner-node=trap]')).toBeVisible()
  const trapButton = page.locator('[data-node=misae_0040][data-planner-node=trap] .node-main')
  await expect(trapButton.locator('.sr-only')).toHaveText(/\S/)
  await expect(trapButton).toContainText(plannerLabels.misae_0040.text, { useInnerText: true })
  await expect(page).toHaveURL('/en/guide/misae?node=misae_0030')
  await expect(page.locator('.node.focused[data-node=misae_0030][data-planner-node=critical]')).toBeVisible()
  await page.waitForFunction(() => {
    const card = document.querySelector('.node.focused')!
    const style = getComputedStyle(card)
    return (
      style.opacity === '1' &&
      Number(style.zIndex) > 2 &&
      style.boxShadow.includes('rgb(255, 255, 255)') &&
      style.boxShadow.includes('rgb(219, 135, 0)')
    )
  })
  // Clicking the card on canvas opens Node Details with the back-strip to My Guide.
  await guide.openNode('misae_0030')
  await expect(page.locator('[data-start-plan]')).toBeVisible()
  await expect(page.locator('.back-to-companion')).toBeVisible()
  await page.locator('.back-to-companion').click()
  await expect(companion.panel).toBeVisible()
  const pathEdge = page.locator('[data-planner-edge=path]').first()
  const trapEdge = page.locator('[data-planner-edge=trap]').first()
  await expect(pathEdge).toBeAttached()
  await expect(trapEdge).toBeAttached()
  await expect(pathEdge).toHaveAttribute('stroke-width', '2.8')
  await expect(trapEdge).toHaveAttribute('stroke-dasharray', '5 4')
  const trapLayout = () =>
    trapCard.evaluate((el: HTMLElement) => [el.offsetLeft, el.offsetTop, el.offsetWidth, el.offsetHeight])
  const highlightedLayout = await trapLayout()
  await page.locator('.planner-clear-overlay').click()
  await expect(trapButton).toHaveCount(0)
  expect(await trapLayout()).toEqual(highlightedLayout)
  await expect(pill).toHaveCount(0)
  await expect(overlayToggle).toHaveAttribute('aria-pressed', 'false')
  await expect(page.locator('[data-planner-node], [data-planner-edge]')).toHaveCount(0)
  await overlayToggle.click()
  await expect(pill).toBeVisible()
  await expect(pathEdge).toBeAttached()
  await overlayToggle.click()
  await expect(page.locator('[data-planner-node], [data-planner-edge]')).toHaveCount(0)

  await expect(active, 'target survives cross-chapter navigation').toHaveAttribute('data-active-target', 'misae_0140')
  for (const [width, height] of [
    [820, 900],
    [390, 844],
  ]) {
    await page.setViewportSize({ width, height })
    await expect(page.locator('.planner-panel')).toBeVisible()
    expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBeTruthy()
  }
})

test('event picker restores completed targets and supports mobile replay', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-14')
  await companion.open()
  const cards = page.locator('[data-pick-target]')
  const active = companion.active
  const overlayToggle = active.locator('[data-planner-overlay-toggle]')
  const banner = companion.status
  const decisions = companion.steps
  const notes = companion.notes
  const pathEdge = page.locator('[data-planner-edge=path]').first()
  await page.locator('[data-category=orb]').click()
  await expect(cards.locator('svg [id^=orb-halo-]')).toHaveCount(14)
  await expect(cards).toHaveCount(14)
  await page.locator('[data-category=event]').click()
  await expect(cards.locator('.cvg-event-icon')).toHaveCount(13)
  await expect(cards.locator('.lucide-sparkles')).toHaveCount(1)
  const branches = await page
    .locator('[data-pick-target=nagisa_1330], [data-pick-target=nagisa_1360]')
    .allTextContents()
  expect(new Set(branches).size).toBe(2)
  await companion.pickTarget('fuuko_0850')
  await expect(active.locator('.cvg-event-master:not(.token-ref *)')).toBeVisible()
  await decisions.first().locator('input').check()
  await notes.locator('summary').click()
  await expect(notes.locator('[data-plan-node=fuuko_0850]')).toBeVisible()
  await expect(notes.locator('[data-plan-node=fuuko_0850] .cvg-event-master')).toBeVisible()
  await page.evaluate(() => localStorage.setItem('clannad:progress', JSON.stringify(['Master'])))
  await page.reload()
  await companion.open()
  await expect(active, 'target restored on reload').toHaveAttribute('data-active-target', 'fuuko_0850')
  await expect(page.locator('[data-planner-node], [data-planner-edge]')).toHaveCount(0)
  await expect(active).toHaveAttribute('data-plan-status', 'collected')
  await expect(banner).toBeVisible()
  await expect(decisions).toHaveCount(0)
  await page.setViewportSize({ width: 390, height: 844 })
  await banner.getByRole('button').click()
  await expect(decisions.first().locator('input')).not.toBeChecked()
  if ((await overlayToggle.getAttribute('aria-pressed')) === 'false') await overlayToggle.click()
  const replayStep = page.locator('[data-plan-step=critical] [data-plan-node]').first()
  const replayId = await replayStep.getAttribute('data-plan-node')
  await replayStep.click()
  await expect(page.locator('.node.focused[data-node="' + replayId + '"][data-planner-node=critical]')).toBeVisible()
  await expect(pathEdge).toBeAttached()
  await expect(page.locator('.mobile-companion-bar')).toBeVisible()
  await expect(page.locator('.planner-target-pill:visible')).toHaveCount(0)
  await page.locator('.mobile-companion-bar button').first().click()
  await expect(banner.getByRole('button')).toBeVisible()
})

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
  await page.locator('[data-category=ending]').click()
  await companion.pickTarget('misae_0140')
  await page.locator('[data-plan-from-card]').click()
  await expect(page.locator('.planner-panel[data-plan-status=reachable]')).toBeVisible()
  await expect(decisions).toHaveCount(2)
  await expect(banner).toContainText('2')
  await expect(freeNote).toHaveCount(1)
  await expect(notes).toHaveCount(0)
  await decisions.first().locator('input').check()
  await page.reload()
  await companion.open()
  await expect(decisions).toHaveCount(2)
  await expect(banner).toContainText('2')
  await expect(decisions.first().locator('input')).toBeChecked()
  await page.locator('.planner-clear-overlay').click()
  await changeTarget.click()
  expect(await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:plannerHistory')!))).toEqual({})
  await companion.pickTarget('misae_0150')
  await expect(active).toHaveAttribute('data-active-target', 'misae_0150')
  await expect(active.locator('[data-plan-from-title]')).toHaveCount(0)
  await expect(overlayToggle).toHaveAttribute('aria-pressed', 'true')
  await expect(pill).toBeVisible()
  await page.locator('[data-plan-from-card]').click()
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
      expect(
        await companion.body.evaluate(
          (el) => document.documentElement.scrollWidth <= 320 && el.scrollWidth <= el.clientWidth,
        ),
        'companion fits at 320px in ' + locale,
      ).toBeTruthy()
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
    await page.locator('[data-plan-step=critical] [data-plan-node]').first().click()
    await page.locator('.mobile-companion-bar button').last().click()
    await page.goBack()
    await expect(guide.drawer.locator('.replay')).toBeVisible()
    await guide.gotoChapter('en', 'tomoyo')
    await companion.open()
    await changeTarget.click()
    const chapterGoals = page.locator('[data-chapter-goals]')
    await expect(chapterGoals.locator('[data-entry-target=tomoyo_0950]')).toBeVisible()
    await expect(chapterGoals.locator('[data-entry-target=tomoyo_0950]')).toHaveText(messages.ui_plan_entry)
    await expect(chapterGoals.locator('[data-entry-target=tomoyo_0930]')).toBeVisible()
    await expect(chapterGoals.locator('[data-entry-target=tomoyo_0930]')).toHaveText(messages.ui_plan_entry)
    await chapterGoals.locator('[data-here-target=tomoyo_0940]').click()
    await expect(active.locator('[data-plan-history]').first()).toBeVisible()
    await expect(banner).toHaveText(/\S/)
    await active.locator('[data-plan-from-title]').click()
    await expect(active.locator('[data-plan-step=critical] [data-plan-node=apr16_0430]')).toBeVisible()
  })
})

for (const [target, answer, sibling, siblingAnswer, mark] of [
  ['fujibayashi_0680', 'fujibayashi_0210', 'fujibayashi_0490', 'fujibayashi_0220', 'clear:4'],
  ['fujibayashi_0490', 'fujibayashi_0220', 'fujibayashi_0680', 'fujibayashi_0210', 'fujibayashi_0490'],
]) {
  test('April 28 save and return from ' + target, async ({ page, guide, companion }) => {
    await guide.gotoChapter('en', 'public/apr-18')
    await companion.open()
    await companion.pickTarget(target)
    const hint = page.locator('[data-save-here=fujibayashi_0200]')
    await expect(hint).toHaveCount(0)
    await guide.toggleSaveHints()
    await expect(hint).toHaveCount(1)
    await expect(
      page.locator('[data-save-here=fujibayashi_0320], [data-node=apr18_0290] .save-point-pill'),
    ).toHaveCount(0)
    const row = companion.steps.filter({ has: hint })
    await expect(row.locator('[data-save-here] + [data-plan-node=' + answer + ']')).toHaveCount(1)
    await expect(row.locator('details')).not.toHaveAttribute('open')
    await row.locator('input').check()
    await expect(hint).toHaveCount(0)
    await expect(page.locator('[data-plan-node=' + answer + '] + details')).toHaveCount(1)
    await companion.seedProgress([mark])
    await companion.open()
    await companion.change.click()
    await companion.pickTarget(sibling)
    await page.reload()
    await companion.open()
    await expect(hint).toHaveCount(0)
    const returns = page.locator('[data-save-returns]')
    await expect(returns).not.toHaveAttribute('open')
    await returns.locator('summary').first().press('Enter')
    const entry = returns.locator('[data-save-return]').first()
    await expect(entry).toHaveAttribute('data-save-return', 'fujibayashi_0200')
    await expect(entry.locator('strong')).toHaveText(/\S/)
    await companion.steps.first().locator('input').check()
    const state = () =>
      page.evaluate(() =>
        ['plannerTarget', 'plannerHistory', 'plannerChecklist', 'progress'].map((key) =>
          localStorage.getItem('clannad:' + key),
        ),
      )
    const before = await state()
    await entry.getByRole('button').press('Enter')
    await expect(
      companion.steps.filter({
        has: page.locator('[data-plan-node=' + siblingAnswer + ']'),
      }),
    ).toBeFocused()
    await entry.getByRole('link').click()
    await expect(guide.drawer.locator('[data-save-point]')).toBeVisible()
    expect(await state()).toEqual(before)
    await companion.seedProgress(['clear:4', 'fujibayashi_0490'])
    await companion.open()
    await expect(returns).toHaveCount(0)
  })
}

test('Tomoyo continuation accepts the recorded cat without combo history', async ({ guide, companion }) => {
  await guide.gotoChapter('en', 'tomoyo')
  await companion.open()
  await companion.pickTarget('tomoyo_0950')
  const panel = companion.panel
  await panel.locator('[data-plan-from-card]').click()
  await expect(panel.locator('[data-plan-history]')).toHaveCount(1)
  await companion.selectHistory('apr20_0810', 'apr20_0810')
  await expect(panel.locator('[data-plan-status=reachable]')).toBeVisible()
  await expect(panel.locator('[data-plan-history]')).toHaveCount(0)
})

test('a skipped courtyard conversation rewinds to entering the courtyard first', async ({ guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-18', 'apr18_0260')
  await companion.open()
  await companion.pickTarget('tomoyo_0950')
  const panel = companion.panel
  await panel.locator('[data-plan-from-card]').click()
  await companion.selectHistory('apr15_0140', 'skip')
  const rewind = panel.locator('[data-plan-rewind]')
  await expect(rewind.locator('[data-plan-node]').first()).toHaveAttribute('data-plan-node', 'apr15_0120')
  await expect(rewind.locator('[data-plan-node=apr15_0160]')).toBeVisible()
})

for (const [locale, partner, variant] of [
  ['en', 'nagisa_0520', 'tomoyo'],
  ['zh', 'nagisa_0930', 'misae'],
  ['ja', 'nagisa_0600', 'kyou'],
] as const) {
  test('last shot uses the recorded teammate in ' + locale, async ({ guide, companion }) => {
    await guide.gotoChapter(locale, 'nagisa', 'nagisa_1630')
    await companion.open()
    await companion.pickTarget('nagisa_1710')
    const panel = companion.panel
    await panel.locator('[data-plan-from-card]').click()
    await companion.selectHistory('nagisa_0110', 'nagisa_0130')
    for (const candidate of ['nagisa_0520', 'nagisa_0600', 'nagisa_0930']) {
      await companion.selectHistory(candidate, candidate === partner ? partner : 'skip')
      if (candidate === partner) break
    }
    await companion.selectHistory('nagisa_1130', 'nagisa_1150')
    const teammate = loadGuide().chunkValues(locale, 'menus')['menu.6430:4376.variant.' + variant + '.partner']
    await expect(panel.locator('[data-plan-node=nagisa_1640]')).toContainText(teammate)
  })
}

test('Companion resolves the last shot after a direct load at another node', async ({ page, guide, companion }) => {
  await page.addInitScript(() => {
    const current = { nagisa_0110: 'nagisa_0130', nagisa_0520: 'nagisa_0520', nagisa_1130: 'nagisa_1150' }
    localStorage.setItem('clannad:plannerTarget', JSON.stringify('nagisa_1710'))
    localStorage.setItem('clannad:plannerHistory', JSON.stringify({ start: 'nagisa_1630', current }))
  })
  await guide.gotoChapter('en', 'nagisa', 'nagisa_1710')
  await companion.open('plan')
  const shot = companion.panel.locator('[data-plan-node=nagisa_1640]')
  await expect(shot).toContainText(loadGuide().chunkValues('en', 'menus')['menu.6430:4376.variant.tomoyo.partner'])
})

test('Save Points identify which April 17 challenge to follow', async ({ guide }) => {
  await guide.gotoChapter('en', 'public/apr-21', 'apr21_0080')
  await guide.toggleSaveHints()
  await expect(
    guide.drawer
      .locator('[data-save-point] [data-save-prior]')
      .filter({ hasText: nodeIndex('en').apr17_0110.text })
      .first(),
  ).toBeAttached()
})

test('a missed Tomoyo invitation rewinds to round four first', async ({ guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-18', 'apr18_0290')
  await companion.open()
  await companion.pickTarget('tomoyo_0950')
  await companion.panel.locator('[data-plan-from-card]').click()
  await companion.selectHistory('apr18_0050', 'skip')
  const steps = companion.panel.locator('[data-plan-rewind] [data-plan-node]')
  await expect(steps.first()).toHaveAttribute('data-plan-node', 'apr17_0120')
  await expect(steps.last()).toHaveAttribute('data-plan-node', 'apr18_0060')
})

test('resuming at the prank shows the verified hallway call for Fuko', async ({ guide, companion }) => {
  await guide.gotoChapter('en', 'fuuko', 'fuuko_0190')
  await companion.open()
  await companion.pickTarget('fuuko_1870')
  await companion.panel.locator('[data-plan-from-card]').click()
  await companion.selectHistory('apr24_0780', 'apr24_0800')
  await expect(companion.panel.locator('[data-plan-inferred=apr23_0930]')).toContainText(
    nodeIndex('en').apr23_0940.text,
  )
})

test('full-orb bakery save identifies the clear needed for Ushio', async ({ page, guide, companion }) => {
  await page.addInitScript((flags) => {
    localStorage.setItem(
      'clannad:progress',
      JSON.stringify([
        ...flags.map((flag) => 'clear:' + flag),
        ...Array.from({ length: 13 }, (_, i) => 'orb:' + (i + 1)),
      ]),
    )
  }, AFTER_STORY_CLEAR_FLAGS)
  await guide.gotoChapter('en', 'after-story', 'after_story_0430')
  await guide.toggleSaveHints()
  await guide.drawer.locator('[data-save-arm="after_story_0440"] > summary').click()
  const ushio = guide.drawer.getByRole('button', { name: nodeIndex('en').after_story_1860.text })
  await expect(ushio.locator('..').locator('[data-save-requires]')).toContainText(nodeIndex('en').after_story_1740.text)
  await companion.open()
  const afterEntry = companion.panel.locator('[data-chapter-goals] [data-entry-target=after_story_1740]')
  await expect(afterEntry).toBeVisible()
  await expect(afterEntry).toHaveText(messages.ui_plan_entry_after)
})

test('replaying Kappei retains save reminders and earlier saves', async ({ page, guide, companion }) => {
  await page.addInitScript(() => {
    localStorage.setItem('clannad:progress', JSON.stringify(['clear:12']))
    localStorage.setItem('clannad:plannerTarget', JSON.stringify('kappei_0270'))
  })
  await guide.gotoChapter('en', 'kappei')
  await guide.toggleSaveHints()
  await companion.open()
  await companion.status.getByRole('button').click()
  await expect(companion.panel.locator('[data-save-here]').first()).toBeVisible()
  await expect(companion.panel.locator('[data-save-returns]')).toBeVisible()
})

test('choice positions follow path order even when successive choices share a style', async ({ guide }) => {
  await guide.gotoChapter('en', 'after-story', 'after_story_0670')
  const choices = guide.drawer.locator('a.choice')
  await expect(choices).toHaveCount(3)
  for (const [index, position] of ['A', 'B', 'C'].entries()) {
    const choice = choices.nth(index)
    const marker = choice.locator('span[aria-hidden=true]')
    await expect(marker).toBeVisible()
    await expect(marker).toHaveText(position)
    await expect(choice).toHaveAccessibleName(new RegExp('\\b' + position + '\\s+\\S'))
    await expect(choice).toHaveCSS('text-decoration-line', 'underline')
  }
})

test('a single choice carries its event note without a position marker', async ({ guide }) => {
  // Single-choice groups are attributed to the corresponding option card.
  await guide.gotoChapter('en', 'nagisa', 'nagisa_0030')
  await expect(guide.drawer.locator('li[aria-current=true]')).toBeVisible()
  const note = guide.drawer.locator('.eventflags[role=group] > p')
  await expect(note).toBeVisible()
  await expect(note).toHaveText(/\S/)
  await expect(guide.drawer.locator('.choices .choice > span[aria-hidden], .choices .choice > .sr-only')).toHaveCount(0)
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

async function assertStepCentered(page: Page, id: string) {
  await expect(page.locator(`.node.focused[data-node="${id}"]`)).toBeVisible()
  await page.evaluate(() => document.fonts.ready)
  await page.waitForFunction((nodeId) => {
    const pane = document.querySelector<HTMLElement>('.viewport')!
    const card = pane.querySelector(`.node.focused[data-node="${nodeId}"]`)!.getBoundingClientRect()
    const bounds = pane.getBoundingClientRect()
    const sheet = document.querySelector('.drawer')
    const bottom =
      sheet && innerWidth <= 760 ? Math.min(bounds.bottom, sheet.getBoundingClientRect().top) : bounds.bottom
    const right = sheet && innerWidth > 760 ? sheet.getBoundingClientRect().left : bounds.right
    const x = card.left + card.width / 2
    const y = card.top + card.height / 2
    return (
      Math.abs(y - (bounds.top + bottom) / 2) < 3 &&
      x > bounds.left &&
      x < right &&
      Boolean(document.elementFromPoint(x, y)?.closest(`.node.focused[data-node="${nodeId}"]`))
    )
  }, id)
}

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

test('repeating a planner step jump re-centers the focused node on desktop', async ({ page, guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-18')
  await companion.open()
  await companion.pickTarget('fuuko_1700')
  const step = companion.active.locator('[data-plan-step] [data-plan-node="apr18_0350"]')
  await step.click()
  await assertStepCentered(page, 'apr18_0350')
  await expect(companion.panel).toBeVisible()

  await panViewportTo(page, 'apr18_0350', 0)
  await step.click()
  await assertStepCentered(page, 'apr18_0350')
  await expect(companion.panel).toBeVisible()

  // Select the card directly while it is off-center, then repeat the planner step jump.
  const scrollOffset = await page.locator('.viewport').evaluate((el) => el.scrollTop + 260)
  await panViewportTo(page, 'apr18_0350', scrollOffset)
  await guide.openNode('apr18_0350')
  await page.locator('.back-to-companion').click()
  await expect(companion.panel).toBeVisible()
  await step.click()
  await assertStepCentered(page, 'apr18_0350')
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
    const step = companion.active.locator('[data-plan-step] [data-plan-node="apr18_0350"]')
    await step.click()
    await expect(companion.panel).toBeHidden()
    await expect(page.locator('.mobile-companion-bar')).toBeVisible()
    await assertStepCentered(page, 'apr18_0350')

    await panViewportTo(page, 'apr18_0350', 0)
    await page.locator('.mobile-companion-bar button').first().click()
    await expect(companion.panel).toBeVisible()
    await step.click()
    await expect(companion.panel).toBeHidden()
    await expect(page.locator('.mobile-companion-bar')).toBeVisible()
    await assertStepCentered(page, 'apr18_0350')

    // Direct card selection followed by repeating the same planner step jump preserves browser back.
    await guide.gotoChapter('en', 'public/apr-18')
    await page.locator('.viewport').evaluate((el) => {
      const card = el.querySelector<HTMLElement>('[data-node="apr18_0350"]')!
      el.scrollTo({ top: Math.max(0, card.offsetTop - 40), left: 0, behavior: 'instant' })
    })
    await guide.openNode('apr18_0350')
    await page.locator('.back-to-companion').click()
    await expect(companion.panel).toBeVisible()
    await step.click()
    await expect(companion.panel).toBeHidden()
    await expect(page.locator('.mobile-companion-bar')).toBeVisible()
    await assertStepCentered(page, 'apr18_0350')
    await page.goBack()
    await expect(guide.drawer).toBeVisible()
    await expect(page).toHaveURL(/\/en\/guide\/public\/apr-18\?node=apr18_0350$/)
  })
})
