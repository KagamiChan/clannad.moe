import { AFTER_STORY_CLEAR_FLAGS } from '@clannad/core/save'
import messages from '../packages/web/messages/en.json' with { type: 'json' }
import { test, expect } from './fixtures.ts'
import { nodeIndex } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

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

test('Save Hints in the plan follow the selected target and saved progress', async ({ page, guide, companion }) => {
  await guide.gotoChapter('zh', 'public/apr-18')
  await guide.toggleSaveHints()
  await companion.open()
  await companion.pickTarget('kotomi_0950')
  await companion.openChecklist()
  await expect(page.locator('[data-plan-step] [data-plan-node="apr18_0300"]')).toBeVisible()
  await expect(page.locator('[data-save-here="apr18_0290"]')).toHaveCount(0)
  await companion.change.click()
  await page.locator('[data-category=event]').click()
  await companion.pickTarget('tomoyo_0520')
  await companion.seedProgress(['clear:15', 'orb:1'])
  await companion.open('plan')
  await companion.openChecklist()
  await expect(page.locator('[data-plan-step] [data-plan-node="apr18_0310"]')).toBeVisible()
  await expect(page.locator('[data-save-here="apr18_0290"]')).toHaveCount(0)
  await companion.change.click()
  await page.locator('[data-category=ending]').click()
  await guide.gotoChapter('zh', 'public/apr-24')
  await companion.open()
  await expect(companion.active).toHaveAttribute('data-active-target', 'tomoyo_0520')
  await companion.change.click()
  await page.locator('[data-category=ending]').click()
  await companion.pickTarget('fuuko_1700')
  await companion.openChecklist()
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
    await companion.openChecklist()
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
    await companion.openChecklist()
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
  await companion.panel.locator('[data-chapter-goals] summary').click()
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
  await companion.openChecklist()
  await expect(companion.panel.locator('[data-save-here]').first()).toBeVisible()
  await expect(companion.panel.locator('[data-save-returns]')).toBeVisible()
})

test('return-only checkpoints show an earlier save and one choice', async ({ guide, companion }) => {
  await guide.gotoChapter('en', 'public/apr-21')
  await companion.open()
  await companion.openCatalog()
  await companion.panel.locator('[data-category=orb]').click()
  await companion.pickTarget('tomoyo_0940')
  await guide.toggleSaveHints()
  const card = guide.chartCard('apr21_0080')
  await expect(card.locator('.save-return-pill')).toHaveText(messages.ui_save_return_pill)
  await expect(card.locator('.save-point-pill')).toHaveCount(0)
  await guide.openNode('apr21_0080')
  const checkpoint = guide.drawer.locator('[data-save-point]')
  await expect(checkpoint).toContainText(messages.ui_save_return_heading)
  await expect(checkpoint).toContainText(messages.ui_save_return_intro)
  await expect(checkpoint.locator('[data-save-arm]')).toHaveCount(1)
})
