import { AFTER_STORY_CLEAR_FLAGS } from '@clannad/core/save'
import { test, expect } from './fixtures.ts'
import { nodeIndex } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test.describe(() => {
  test.use({ viewport: { width: 1360, height: 920 } })

  test('Fuko ending completions toggle clear:2 and update Nagisa wish availability', async ({
    page,
    guide,
    companion,
  }) => {
    const panel = companion.panel
    const active = companion.active
    const plan = companion.tab('plan')
    const change = companion.change
    const tick = active.locator('[data-plan-step] input').first()
    await guide.gotoChapter('zh', 'after-story', 'after_story_0010')
    await companion.open('progress')
    await companion.uploadGlobal('first.sav', [1])
    await companion.applySave()
    await plan.click()
    await companion.openCatalog()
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
    for (const [ending, marked] of [
      ['fuuko_1860', true],
      ['fuuko_1860', false],
      ['fuuko_1870', true],
    ] as const) {
      await panel.locator('[data-category=ending]').click()
      await companion.pickTarget(ending)
      const completion = active.locator('[data-plan-completion]')
      await expect(completion).toHaveAttribute('aria-pressed', String(!marked))
      await completion.click()
      await expect(completion).toHaveAttribute('aria-pressed', String(marked))
      const stored = await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:progress')!))
      if (marked) expect(stored).toContain('clear:2')
      else expect(stored).not.toContain('clear:2')
      await change.click()
      await checkWishes(marked)
    }
  })

  test('Tomoyo prerequisite clear flags unlock combo steps and Nagisa wishes', async ({ guide, companion }) => {
    const panel = companion.panel
    const active = companion.active
    const progress = companion.tab('progress')
    const plan = companion.tab('plan')
    const change = companion.change
    const tick = active.locator('[data-plan-step] input').first()
    await guide.gotoChapter('zh', 'after-story', 'after_story_0010')
    await companion.open('progress')
    await companion.uploadGlobal('first.sav', [1])
    await companion.applySave()
    await plan.click()
    await companion.openCatalog()
    await panel.locator('[data-category=event]').click()
    await companion.pickTarget('tomoyo_0520')
    await expect(panel.locator('[data-plan-status=blocked]')).toBeVisible()
    await expect(active.getByRole('listitem')).toContainText(nodeIndex('zh').tomoyo_0800.text)
    await expect(active.locator('[data-plan-pivot=nagisa_1690]')).toBeVisible()
    await progress.click()
    const save = new Array<number>(120).fill(0)
    save[0] = 1
    save[2] = save[15] = 1
    await companion.uploadGlobal('school.sav', save)
    await companion.applySave()
    await plan.click()
    await companion.openChecklist()
    const steps = active.locator('[data-plan-step] [data-plan-node]')
    const combo = await steps.evaluateAll((items) => items.map((item) => item.getAttribute('data-plan-node')))
    expect(combo).toEqual(
      expect.arrayContaining([
        'apr15_0270',
        'apr17_0550',
        'apr18_0310',
        'apr18_0350',
        'tomoyo_0080',
        'tomoyo_0400',
        'tomoyo_0500',
      ]),
    )
    expect(combo.filter((id) => id === 'apr18_0560' || id === 'apr19_0260').length).toBeGreaterThan(0)
    await change.click()
    await panel.locator('[data-category=event]').click()
    for (const id of ['nagisa_1330', 'nagisa_1360']) {
      await companion.pickTarget(id)
      await companion.openChecklist()
      await expect(tick).toBeVisible()
      await change.click()
    }
  })
})

test('saved clears unlock AFTER STORY and replay restores step checks', async ({ page, guide, companion }) => {
  const panel = companion.panel
  const active = companion.active
  const progress = companion.tab('progress')
  const plan = companion.tab('plan')
  const change = companion.change
  const button = (name: string | RegExp) => panel.getByRole('button', { name })
  const tick = active.locator('[data-plan-step] input').first()
  await guide.gotoChapter('zh', 'after-story', 'after_story_0010')
  await companion.open('progress')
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
  await expect(page.locator('.planner-target-pill')).toHaveCount(0)
  await expect(card.locator('details[open]')).toHaveCount(0)
  const fields = new Array<number>(120).fill(0)
  for (const flag of AFTER_STORY_CLEAR_FLAGS) fields[flag] = 1
  fields[0] = 13
  fields[56] = 2
  async function syncProgress(name: string) {
    await progress.click()
    await companion.uploadGlobal(name, fields)
    await companion.applySave()
    await plan.click()
  }
  await syncProgress('school.sav')
  await expect(panel.locator('[data-plan-status=reachable]')).toBeVisible()
  await companion.openChecklist()
  await expect(tick).toBeVisible()
  await expect(panel.locator('[data-plan-history], [data-plan-from-card]')).toHaveCount(0)
  await expect(page.locator('.planner-target-pill')).toBeVisible()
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
  await expect(page.locator('.planner-target-pill')).toHaveCount(0)
  await companion.status.getByRole('button').click()
  await expect(tick).not.toBeChecked()
  await panel.locator('[data-plan-completion]').click()
  await expect(tick).toBeChecked()
  await expect(companion.status.getByRole('button')).toHaveCount(0)
  const tabs = panel.locator('[data-companion-tablist-bar]')
  const tabWidths = await tabs.evaluate((el) => ({
    tablist: el.clientWidth,
    container: el.parentElement!.parentElement!.clientWidth,
  }))
  expect(tabWidths.tablist).toBe(tabWidths.container)
  fields[0] = 12
  for (const flag of [8, 11, 7, 14]) fields[flag] = 1
  await syncProgress('after.sav')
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
  fields[32] = 1
  fields[0] = 11
  await syncProgress('wish.sav')
  await companion.status.getByRole('button').click()
  await companion.openChecklist()
  await expect(tick).toBeVisible()
})

test('orb-count discrepancy alert appears when all orb sources are completed below 13 orbs', async ({
  guide,
  companion,
}) => {
  const panel = companion.panel
  const button = (name: string | RegExp) => panel.getByRole('button', { name })
  await guide.gotoChapter('zh', 'after-story', 'after_story_0010')
  await companion.open('progress')
  const flags = new Array<number>(120).fill(0)
  flags[0] = 12
  flags[32] = 1
  for (const flag of [...AFTER_STORY_CLEAR_FLAGS, 7, 8, 10, 11, 14, 33]) flags[flag] = 1
  await companion.uploadGlobal('all.sav', flags)
  await expect(panel.locator('.save-result[data-file="all.sav"]')).toBeVisible()
  await companion.applySave()
  await button('按最新进度推荐下一条路线').click()
  const mismatch = panel.locator('[data-orb-mismatch]')
  await expect(mismatch).toBeVisible()
  await expect(mismatch).toContainText('14')
  const reconcile = panel.locator('[data-reconcile-orbs]')
  await expect(reconcile).toBeFocused()
  await reconcile.click()
  await expect(panel.locator('[data-save-heading]')).toBeFocused()
  await companion.tab('plan').click()
  await companion.openCatalog()
  await panel.locator('[data-plan-target]').fill('公共路线')
  await expect(mismatch).toHaveCount(0)
  await panel.locator('[data-category=orb]').click()
  await expect(mismatch).toHaveCount(0)
})

test('manual goal completion works for clear-key endings and Light Orb goals', async ({ page, guide, companion }) => {
  await guide.gotoChapter('zh', 'public/apr-18')
  await companion.open()
  await companion.openCatalog()

  // Clear-key ending (Misae Good Ending -> clear:13)
  await companion.pickTarget('misae_0140')
  const completion = companion.active.locator('[data-plan-completion]')
  await expect(completion).toHaveAttribute('aria-pressed', 'false')
  await completion.click()
  await expect(completion).toHaveAttribute('aria-pressed', 'true')
  await expect(companion.panel.locator('[data-plan-status=collected]')).toBeVisible()
  expect(await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:progress')!))).toContain('clear:13')
  await completion.click()
  await expect(completion).toHaveAttribute('aria-pressed', 'false')
  expect(await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:progress')!))).not.toContain('clear:13')

  // Orb goal (Misae's Light Orb -> clear:31) also updates the derived orb count.
  await companion.change.click()
  await companion.panel.locator('[data-category=orb]').click()
  await companion.pickTarget('tomoyo_0930')
  await expect(completion).toHaveAttribute('aria-pressed', 'false')
  await completion.click()
  await expect(completion).toHaveAttribute('aria-pressed', 'true')
  await companion.tab('progress').click()
  await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '1')
  await companion.tab('plan').click()
  await completion.click()
  await companion.tab('progress').click()
  await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '0')
})
