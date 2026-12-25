import type { Page } from '@playwright/test'
import { AFTER_STORY_CLEAR_FLAGS } from '@clannad/core/save'
import messages from '../packages/web/messages/en.json' with { type: 'json' }
import { loadGuide } from '../scripts/planner/guide-loader.ts'
import { syntheticGlobal } from '../scripts/test/save-fixture.ts'
import { test, expect } from './fixtures.ts'
import { nodeIndex, waitForHydration } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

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
  await companion.openChecklist()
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
  await expect(rewind.locator('[data-recovery-record] a')).toHaveAttribute('href', /apr-20\?node=apr20_0230$/)
  await expect(rewind.locator('[data-plan-node=apr20_0220]')).toHaveAttribute('href', /apr-20\?node=apr20_0220$/)
  await rewind.locator('[data-plan-node=apr20_0220]').click()
  await expect(page).toHaveURL((url) => url.href.endsWith('/public/apr-20?node=apr20_0220'))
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
    await expect(meters).toHaveCount(0)
    const importSave = panel.locator('[data-import-save]')
    await expect(importSave).toBeInViewport()
    await importSave.click()
    await expect(panel.locator('.save-import')).toBeVisible()
    await expect(panel.locator('[data-save-heading]')).toBeFocused()
    expect(
      await meters.evaluateAll((bars) =>
        bars.map((bar) => [bar.getAttribute('aria-valuenow'), bar.getAttribute('aria-valuemax')]),
      ),
    ).toEqual([
      ['0', '13'],
      ['0', '12'],
    ])
    await companion.tab('plan').click()
    await companion.openCatalog()
    await panel.locator('[data-plan-target]').fill('公共路线')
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
    await companion.editProgress()
    await orbs.fill('1')
    await plan.click()
    async function checkWishes(unlocked: boolean) {
      await panel.locator('[data-category=event]').click()
      for (const id of ['nagisa_1330', 'nagisa_1360']) {
        await companion.pickTarget(id)
        if (unlocked) {
          await companion.openChecklist()
          await expect(tick).toBeVisible()
        } else {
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
    await companion.editProgress()
    const schoolSummary = panel.locator('details:not([data-manual-progress]):has([data-plan-clear="15"]) > summary')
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
    await companion.editProgress()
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
  await companion.editProgress()
  await orbs.fill('13')
  const meters = panel.locator('.companion-summary').getByRole('progressbar')
  await expect(meters.first()).toHaveAttribute('aria-valuenow', '13')
  await expect(button(/同步标记已解锁/)).toBeVisible()
  await expect(panel.locator('[data-orb-source]:checked')).toHaveCount(0)
  await button('重置进度').click()
  await expect(button('确认重置')).toBeVisible()
  await plan.click()
  await companion.openCatalog()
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
  await companion.openChecklist()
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
  await companion.editProgress()
  await expect(button('确认重置')).toHaveCount(0)
  await expect(orbs).toHaveValue('13')
  await expect(panel.locator('[data-orb-source]')).toHaveCount(14)
  await panel.locator('details:not([data-manual-progress]):has([data-plan-clear="43"]) > summary').click()
  expect(
    await panel
      .locator('[data-plan-clear]:visible')
      .evaluateAll((elements) => elements.map((el) => el.getAttribute('data-plan-clear'))),
  ).toEqual(['32', '43'])
  const tabs = panel.locator('[role=tablist]').locator('..')
  expect(await tabs.evaluate((el) => el.clientWidth === el.parentElement!.parentElement!.clientWidth)).toBeTruthy()
  await panel.locator('details:not([data-manual-progress]):has([data-plan-clear="15"]) > summary').click()
  await button('清除全部 12 项').click()
  await button(/同步标记已解锁/).click()
  await expect(orbs).toHaveValue('13')
  await orbs.fill('12')
  await panel.locator('[data-orb-list=edit] > summary').click()
  for (const flag of [8, 11, 7, 14]) await panel.locator('[data-orb-source="' + flag + '"]').check()
  await plan.click()
  await change.click()
  await panel.locator('[data-show-next]').click()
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
  await companion.editProgress()
  await panel.locator('[data-plan-clear="32"]').check()
  await plan.click()
  await companion.status.getByRole('button').click()
  await companion.openChecklist()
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
  await companion.openCatalog()
  await panel.locator('[data-category=event]').click()
  await companion.pickTarget('nagisa_1330')
  await progress.click()
  const flags = new Array<number>(120).fill(0)
  flags[0] = 13
  flags[56] = 2 // Unknown carryover keeps the manual question available.
  flags[32] = 1
  await companion.editProgress()
  await button('重置进度').click()
  for (const flag of AFTER_STORY_CLEAR_FLAGS) flags[flag] = 1
  await companion.uploadSaves({
    name: 'replay.sav',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from(syntheticGlobal(flags)),
  })
  await expect(panel.locator('.save-result[data-kind=global]')).toBeVisible()
  await companion.applySave()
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
  await companion.editProgress()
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
  await companion.openChecklist()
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
  await companion.applySave()
  await button('按最新进度推荐下一条路线').click()
  const mismatch = panel.locator('[data-orb-mismatch]')
  await expect(mismatch).toBeVisible()
  await expect(mismatch).toContainText('14')
  await companion.openCatalog()
  await panel.locator('[data-plan-target]').fill('公共路线')
  await expect(mismatch).toHaveCount(0)
  await panel.locator('[data-category=orb]').click()
  await expect(mismatch).toHaveCount(0)
})

test('manual event progress filters individual scenes independently', async ({ guide, companion }) => {
  await guide.gotoChapter('zh', 'public/apr-18')
  const event = companion.panel.locator('[data-event-target=sunohara_0130]')
  for (const completed of [true, false]) {
    await companion.open('progress')
    await companion.editProgress()
    await event.setChecked(completed)
    await companion.open('plan')
    await companion.openCatalog()
    await companion.panel.locator('[data-category=event]').click()
    await companion.panel.locator('[data-plan-filter=incomplete]').click()
    await expect(companion.target('sunohara_0130')).toHaveCount(completed ? 0 : 1)
    await expect(companion.target('sunohara_0170')).toBeVisible()
  }
})

test('persisted progress restores checked controls and home continue link', async ({ page, guide, companion }) => {
  await guide.gotoChapter('zh', 'public/apr-21')
  await companion.seedProgress(['apr26_0010', 'apr21_0080', '光玉 1', 'sunohara_0130'])
  await companion.open('progress')
  await expect(companion.orbInput()).toBeHidden()
  await expect(companion.panel.locator('[data-plan-clear="32"]')).toBeHidden()
  const event = companion.panel.locator('[data-event-target=sunohara_0130]')
  await expect(event).toBeHidden()
  await companion.editProgress()
  await expect(page.getByLabel('当前光玉数', { exact: true })).toBeVisible()
  await expect(page.getByLabel('当前光玉数', { exact: true })).toHaveValue('1')
  await expect(event).toBeChecked()
  await event.uncheck()
  await companion.panel.locator('[data-manual-progress] > summary').click()
  await expect(event).toBeHidden()
  await companion.editProgress()
  await expect(event).not.toBeChecked()
  await expect.poll(() => companion.readProgress()).not.toContain('sunohara_0130')
  await guide.closeDrawer()
  // Returning players see a client-side continue link on the homepage with zero hydration mismatch.
  await page.goto('/zh/')
  await expect(page.locator('.home-continue-link')).toBeVisible()
  await expect(page.locator('.home-continue-link')).toHaveAttribute('href', '/zh/guide/public/apr-21')
})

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
  const first = page.locator('[data-recommend-target]').first()
  await expect(first).toHaveAttribute('data-recommend-target', 'misae_0140')
  await expect(first).toBeInViewport()
  await expect(page.locator('[data-recommend-target]:visible')).toHaveCount(1)
  await expect(page.locator('[data-pick-target]')).toHaveCount(0)
  await companion.openCatalog()
  const target = page.locator('[data-plan-target]')
  await expect(target).toBeVisible()
  const cards = page.locator('[data-pick-target]')
  const active = companion.active
  const changeTarget = companion.change
  const targetLabels = await cards.evaluateAll((items) => items.map((item) => item.textContent?.trim() ?? ''))
  expect(targetLabels.length).toBe(49)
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

test('previewing a cross-route Light Orb separates a prior clear from this run and preserves the plan', async ({
  page,
  guide,
  companion,
}) => {
  await page.setViewportSize({ width: 390, height: 844 })
  await guide.gotoChapter('zh', 'public/apr-18')
  const chart = page.locator('.viewport')
  await chart.focus()
  await guide.chartCard('apr18_0290').scrollIntoViewIfNeeded()
  const position = () => chart.evaluate((el) => [el.scrollTop, el.scrollLeft])
  await companion.open('plan')
  await companion.pickTarget('kotomi_0950')
  await companion.openChecklist()
  await companion.steps.first().locator('input').check()
  const state = () =>
    page.evaluate(() =>
      ['plannerTarget', 'plannerHistory', 'plannerChecklist', 'progress', 'readingBookmark'].map((key) =>
        localStorage.getItem('clannad:' + key),
      ),
    )
  const before = await state()
  const panel = companion.panel
  const preview = panel.locator('[data-orb-route=tomoyo_0930]')
  await companion.change.click()
  await panel.locator('[data-category=orb]').click()
  await panel.locator('[data-plan-target]').fill('美佐枝')
  await panel.locator('[data-preview-target=tomoyo_0930]').press('Enter')
  await expect(preview.locator('a[href*="tomoyo?node=tomoyo_0930"]')).toBeVisible()
  await expect(preview.locator('[data-goal-prior=needed] a')).toHaveAttribute('href', /misae\?node=misae_0140$/)
  await expect(preview.locator('[data-goal-observation=apr20_0810] a')).toHaveAttribute(
    'href',
    /apr-20\?node=apr20_0810$/,
  )
  await expect(preview.locator('[data-goal-choice=tomoyo_0870] a').last()).toHaveAttribute(
    'href',
    /tomoyo\?node=tomoyo_0880$/,
  )
  await expect(guide.chartCard('apr18_0370')).toHaveAttribute('data-planner-node', 'free')
  await expect(preview.locator('[data-goal-choice]')).toBeInViewport({ ratio: 1 })
  const origin = await position()
  await preview.locator('[data-goal-observation] a').click()
  await expect(guide.drawer).toBeVisible()
  await guide.back.click()
  await expect(panel.locator('[data-preview-target=tomoyo_0930]')).toBeFocused()
  await expect(panel.locator('[data-plan-target]')).toHaveValue('美佐枝')
  await expect.poll(position).toEqual(origin)
  await expect(preview.locator('[data-goal-choice]')).toBeInViewport({ ratio: 1 })
  await panel.locator('[data-resume-target]').click()
  await expect(companion.active).toHaveAttribute('data-active-target', 'kotomi_0950')
  expect(await state()).toEqual(before)
  await companion.open('progress')
  await companion.editProgress()
  await panel.locator('details:not([data-manual-progress]):has([data-plan-clear="13"]) > summary').click()
  await panel.locator('[data-plan-clear="13"]').check()
  await companion.open('plan')
  await companion.change.click()
  await panel.locator('[data-category=orb]').click()
  await companion.pickTarget('tomoyo_0930')
  await expect(preview.locator('[data-goal-prior=met]')).toBeVisible()
  await preview.locator('[data-goal-observation] a').click()
  await expect(page).toHaveURL(/apr-20\?node=apr20_0810$/)
  expect(await companion.readProgress()).toEqual(['clear:13'])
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
  // Opening a card keeps the ordinary detail. The chapter header still leads back to the plan.
  await guide.openNode('misae_0030')
  await expect(guide.drawer.locator('[data-start-plan], .back-to-companion')).toHaveCount(0)
  await expect(guide.drawer.locator('[data-plan-answer=misae_0030]').first()).toBeVisible()
  await pill.locator('button').first().click()
  await expect(companion.panel).toBeVisible()
  const pathEdge = page.locator('[data-planner-edge=path]').first()
  const trapEdge = page.locator('[data-planner-edge=trap]').first()
  await expect(active.locator('[data-view-chart]')).toBeHidden()
  await companion.trigger.click()
  await expect(companion.panel).toBeHidden()
  await expect(page.locator('[data-node-sheet]')).toBeVisible()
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
  await companion.openCatalog()
  await page.locator('[data-category=orb]').click()
  await expect(page.locator('[data-preview-target] svg [id^=orb-halo-]')).toHaveCount(14)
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
  await companion.openChecklist()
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
  await companion.openChecklist()
  const replayStep = page.locator('[data-plan-step=critical] [data-plan-node]').first()
  const replayId = await replayStep.getAttribute('data-plan-node')
  await replayStep.click()
  await expect(page.locator('.node.focused[data-node="' + replayId + '"][data-planner-node=critical]')).toBeVisible()
  await expect(pathEdge).toBeAttached()
  await expect(page.locator('.planner-target-pill')).toBeVisible()
  await page.locator('.planner-target-pill button').first().click()
  await expect(banner.getByRole('button')).toBeVisible()
  await companion.change.click()
  await companion.pickTarget('fuuko_0850')
  await companion.openChecklist()
  await expect(decisions.first()).toBeVisible()
  await companion.change.click()
  await page.locator('[data-end-plan]').click()
  await expect(active).toHaveCount(0)
  await expect(page.locator('[data-planner-node], [data-planner-edge]')).toHaveCount(0)
  expect(await companion.readProgress()).toEqual(['Master'])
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
  await companion.openChecklist()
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
  await page.locator('.planner-target-pill button').first().click()
  await expect(companion.panel).toBeVisible()
  await companion.openChecklist()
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
    await companion.openChecklist()
    const step = companion.active.locator('[data-plan-step] [data-plan-node="apr18_0350"]')
    await step.click()
    await expect(companion.panel).toBeHidden()
    await expect(page.locator('.planner-target-pill')).toBeVisible()
    await assertStepCentered(page, 'apr18_0350')

    await panViewportTo(page, 'apr18_0350', 0)
    await page.locator('.planner-target-pill button').first().click()
    await expect(companion.panel).toBeVisible()
    await companion.openChecklist()
    await step.click()
    await expect(companion.panel).toBeHidden()
    await expect(page.locator('.planner-target-pill')).toBeVisible()
    await assertStepCentered(page, 'apr18_0350')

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
    await assertStepCentered(page, 'apr18_0350')
    await page.goBack()
    await expect(guide.drawer).toBeVisible()
    await expect(page).toHaveURL(/\/en\/guide\/public\/apr-18\?node=apr18_0350$/)
  })
})
