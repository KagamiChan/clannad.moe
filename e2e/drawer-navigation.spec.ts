import messages from '../packages/web/messages/en.json' with { type: 'json' }
import { loadGuide } from '../scripts/planner/guide-loader.ts'
import { test, expect } from './fixtures.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('skip causes, referenced choices, variants and advice focus their destinations', async ({ page, guide }) => {
  async function focused(id: string) {
    await expect(page).toHaveURL((url) => url.searchParams.get('node') === id)
    await expect(guide.chartCard(id)).toHaveClass(/focused/)
    await expect(guide.drawer).toBeFocused()
  }
  await guide.gotoChapter('zh', 'public/apr-24', 'apr24_0650')
  const cause = guide.drawer.locator('[data-skip-cause]')
  await expect(cause.locator('a[href$="node=apr22_0710"]')).toHaveCount(0)
  const earlier = cause.locator('li').filter({ has: page.locator('a[href$="node=apr22_0640"]') })
  await expect(earlier.locator('b')).toBeVisible()
  const chip = await earlier.locator('b').innerText()
  expect(await earlier.innerText()).toContain(chip + ' · ')
  await earlier.locator('a').last().click()
  await focused('apr22_0640')

  // Qualify automatic outcomes while keeping the link on the branch itself.
  await guide.gotoChapter('zh', 'after-story', 'after_story_0560')
  await guide.drawer.locator('[data-target=after_story_0542]').click()
  await expect(page.locator('[data-node="after_story_0542"].focused')).toBeVisible()

  await guide.gotoChapter('zh', 'fuuko', 'fuuko_0090')
  await page.locator('.game-menu.referenced .menu-actions button').first().click()
  await focused('fuuko_0200')

  await guide.gotoChapter('zh', 'nagisa', 'nagisa_1630')
  await guide.drawer.locator('.menu-variants summary').click()
  await guide.drawer.locator('.menu-variants ol button').first().click()
  await focused('nagisa_1640')

  await guide.gotoChapter('zh', 'public/apr-21', 'apr21_0560')
  await guide.drawer.locator('.token-ref[href*="node=apr18_0600"]').click()
  await focused('apr18_0600')
})

test('drawer history follows a source option and discards stale forward entries', async ({ page, guide }) => {
  const detail = guide.drawer
  await guide.gotoChapter('zh', 'public/apr-21', 'apr21_0540')
  await expect(page.locator('.node').first()).toBeVisible()
  const back = guide.back
  const forward = guide.forward
  await expect(back).toHaveAccessibleName(/\S/)
  await expect(forward).toHaveAccessibleName(/\S/)
  await expect(back).toBeDisabled()
  await expect(forward).toBeDisabled()
  const source = detail.locator('[data-target=apr20_0290]')
  await expect(source).toHaveCount(1)
  await source.click()
  await expect(page).toHaveURL((url) => url.href.endsWith('/public/apr-20?node=apr20_0290'))
  await expect(detail.locator('[data-semantic-kind="choice-option"]')).toBeVisible()
  await expect(forward).toBeDisabled()
  await back.click()
  await expect(page).toHaveURL((url) => url.href.endsWith('/public/apr-21?node=apr21_0540'))
  await expect(source).toBeVisible()
  await expect(back).toBeDisabled()
  await forward.click()
  await expect(page).toHaveURL((url) => url.href.endsWith('/public/apr-20?node=apr20_0290'))
  await expect(detail.locator('[data-semantic-kind="choice-option"]')).toBeVisible()
  await back.click()
  await detail.locator('[data-target=apr21_0530]').click()
  await expect(page).toHaveURL(/node=apr21_0530/)
  await expect(detail.locator('[data-condition-basis]')).toBeVisible()
  await expect(forward).toBeDisabled()
  await back.click()
  await expect(source).toBeVisible()
})

test('Escape restores focus after a historical menu jump', async ({ page, guide }) => {
  await guide.gotoChapter('zh', 'public/apr-25', 'apr25_0050')
  await expect(guide.drawer).toBeFocused()
  await page.locator('.game-menu.historical summary').click()
  await page.locator('.game-menu.historical .menu-actions button').first().click()
  await expect(page).toHaveURL(/node=apr25_0060/)
  await expect(guide.drawer).toBeFocused()
  await page.keyboard.press('Escape')
  await expect(guide.drawer).not.toBeAttached()
  await expect(guide.chartCard('apr25_0060').locator('.node-main')).toBeFocused()
})

test('a reused historical menu links back to its live choices', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'fuuko', 'fuuko_1690')
  const history = guide.drawer.locator('.game-menu.historical')
  await history.locator('summary').click()
  await expect(history.locator('.menu-prompt').first()).toBeVisible()
  const first = history.locator('.menu-choice').first()
  const label = await first.locator('.menu-choice-text > span').first().innerText()
  await first.getByRole('button').click()
  await expect(page).toHaveURL((url) => url.pathname.endsWith('/public/apr-23'))
  await expect(guide.drawer.locator('.drawer-title')).toHaveText(label)
})

test('retry and continue show resolved menu labels', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'public/apr-20')
  await guide.openNode('apr20_0410')
  await expect(page).toHaveURL(/node=apr20_0410/)
  await expect(guide.drawer.locator('.replay')).toBeVisible()
  await expect(guide.drawer.locator('[aria-busy="true"]')).not.toBeAttached()
  const data = loadGuide()
  const nodes = data.buildNodeIndex('en')
  const menu = data.menuTable.menus[data.menuTable.nodes.apr20_0410.returnMenuId!]
  const labels = data.chunkValues('en', 'menus')
  const [retry, giveUp] = menu.choices.map((choice) => labels[choice.textId!])
  await expect(guide.drawer.locator('.replay')).toHaveAccessibleName(`1 ${retry} · ${nodes.apr20_0370.text}`)
  await expect(guide.drawer.locator('.continue')).toHaveAccessibleName(
    `2 ${giveUp} · ${messages.ui_continue_to} · ${nodes.apr20_0800.text}`,
  )
  await guide.drawer.locator('.continue').click()
  await expect(page).toHaveURL(/node=apr20_0800/)

  await guide.gotoChapter('zh', 'fuuko', 'fuuko_0410')
  await expect(page.locator('.node').first()).toBeVisible()
  await expect(guide.drawer.locator('.retry-parent')).toBeVisible()
  await expect(guide.drawer.locator('.jump')).toHaveCount(0)
  await guide.drawer.locator('.retry-parent').click()
  await expect(page).toHaveURL(/node=fuuko_0190/)
})

test('AFTER STORY badges, references, and companion orbs stay linked', async ({ page, guide, search, companion }) => {
  await guide.gotoChapter('en', 'after-story', 'after_story_0810')
  const badgeCard = guide.chartCard('after_story_0810')
  await expect(badgeCard).toBeVisible()
  await expect(guide.drawer).toBeVisible()
  const badges = badgeCard.locator('.node-badges [title] > span')
  await expect(badges).toHaveCount(4)
  await expect(guide.drawer.locator('.drawer-title + div [title] > span')).toHaveText(await badges.allInnerTexts())
  await guide.closeDrawer()

  await guide.openNode('after_story_0640')
  const link = guide.drawer.locator('a[href*="after_story_1860"]')
  await expect(link).toHaveAccessibleName(/\S/)
  const ending = await link.innerText()
  await guide.closeDrawer()

  const field = page.getByRole('combobox', { name: 'Search the guide' })
  await search.open()
  await field.fill(ending)
  await expect(search.options.locator('.result-text').filter({ hasText: ending }).first()).toBeVisible()
  await field.press('Escape')
  await field.press('Escape')

  await companion.open('progress')
  const orbList = companion.panel.locator('details').filter({ has: page.locator('[data-orb-source]') })
  await orbList.locator('summary').click()
  await expect(orbList.locator('[data-orb-source]:visible')).toHaveCount(14)
})
