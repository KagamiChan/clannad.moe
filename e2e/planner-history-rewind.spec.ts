import { AFTER_STORY_CLEAR_FLAGS } from '@clannad/core/save'
import { loadGuide } from '../scripts/planner/guide-loader.ts'
import { test, expect } from './fixtures.ts'
import { nodeIndex } from './helpers.ts'

const guideData = loadGuide()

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

test('global save import retains manual history answers across target switches and Escape', async ({
  page,
  guide,
  companion,
}) => {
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
  flags[0] = 12
  flags[56] = 2 // Unknown carryover keeps the manual question available.
  flags[32] = 1
  await button('重置进度').click()
  for (const flag of AFTER_STORY_CLEAR_FLAGS) flags[flag] = 1
  await companion.uploadGlobal('replay.sav', flags)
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
  await expect(panel).toBeVisible()
  await companion.close()
  await expect(panel).toBeHidden()
  await expect(page.locator('.drawer:visible')).toHaveCount(0)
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
    const teammate = guideData.chunkValues(locale, 'menus')['menu.6430:4376.variant.' + variant + '.partner']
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
  await expect(shot).toContainText(guideData.chunkValues('en', 'menus')['menu.6430:4376.variant.tomoyo.partner'])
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
