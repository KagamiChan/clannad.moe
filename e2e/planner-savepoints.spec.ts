import { test, expect } from './fixtures.ts'
import { nodeIndex } from './helpers.ts'
import { STEAM_ACHIEVEMENTS } from '../web/src/steam-achievements.ts'
import { AFTER_STORY_CLEAR_FLAGS } from '../web/src/save.ts'
import { syntheticGlobal } from '../scripts/save-fixture.ts'
import path from 'node:path'
import { createPathPlanner } from '../web/src/path-planner.ts'
import { generatePlanner } from '../scripts/generate-planner.ts'

test.use({ viewport: { width: 1440, height: 900 } })

for (const [prefix, lang, hidden] of [
  ['zh', 'zh-CN', '隐藏成就'],
  ['en', 'en', 'Hidden Achievement'],
  ['ja', 'ja', '隠し実績'],
] as const) {
  test.describe(() => {
    test.use({ viewport: { width: 1440, height: 960 } })

    test(`Steam achievement visibility, filters and progress in ${prefix}`, async ({ page, guide, companion }) => {
      const screens = process.env.CLANNAD_ACHIEVEMENT_SCREENSHOTS
      const capture = async (name: string) => {
        if (prefix === 'zh' && screens) {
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
      const shield = guide.shield
      const homeRequests: string[] = []
      page.on('request', request => {
        if (/guide-planner-data|companion-panel-/.test(request.url())) homeRequests.push(request.url())
      })
      await page.addInitScript(() => {
        if (!localStorage.getItem('clannad:progress')) localStorage.setItem('clannad:progress', '["clear:2"]')
      })
      await guide.gotoChapter(prefix, 'public/apr-16')
      await expect(page.locator('.node').first()).toBeVisible()
      await companion.openAchievements()
      await expect(picker).toBeVisible()
      await expect(rows).toHaveCount(22)
      await expect(row('ACH_FUKO')).toContainText(STEAM_ACHIEVEMENTS[3][lang].title, { useInnerText: true })
      await expect(picker).toContainText('1/22', { useInnerText: true })
      await capture('picker-desktop-shield-on')
      await capture('picker-desktop')
      for (const secret of [
        jet.id,
        jet[lang].title,
        jet[lang].description,
        STEAM_ACHIEVEMENTS[5][lang].title,
        nodeIndex(prefix).apr22_0870.text,
      ]) {
        await targetFilter.fill(secret)
        await expect(rows, secret).toHaveCount(0)
      }
      await targetFilter.fill(hidden)
      await expect(rows).toHaveCount(19)
      await expect(rows.first().locator('strong')).toHaveText(hidden + ' #1', { useInnerText: true })
      await expect(rows.last().locator('strong')).toHaveText(hidden + ' #20', { useInnerText: true })
      await targetFilter.clear()
      await page.locator('[data-plan-filter=incomplete]').click()
      await expect(rows).toHaveCount(21)
      await expect(row('ACH_FUKO')).toHaveCount(0)
      await page.locator('[data-plan-filter=all]').click()
      await row('ACH_SCENARIO_CLEAR').click()
      await expect(companion.active).toContainText('1/21', { useInnerText: true })
      await expect(row(jet.id).locator('strong')).toHaveText(hidden + ' #19', { useInnerText: true })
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
      await expect(summary).toContainText(hidden + ' #19', { useInnerText: true })
      expect(!(await summary.innerText()).includes(jet[lang].title)).toBeTruthy()
      await toggle.click()
      await expect(summary).toContainText(jet[lang].title, { useInnerText: true })
      await change.click()
      await expect(row(jet.id).locator('strong')).toHaveText(jet[lang].title, { useInnerText: true })
      await expect(rows.last().locator('strong')).toHaveText(hidden + ' #20', { useInnerText: true })
      await row(jet.id).click()
      await toggle.click()
      await change.click()
      await shield.click()
      for (const a of STEAM_ACHIEVEMENTS) {
        const text = await row(a.id).innerText()
        expect(text.includes(a[lang].title) && text.includes(a[lang].description), a.id).toBeTruthy()
      }
      await capture('picker-desktop-shield-off')
      await row('ACH_GAMEBOOK').click()
      const steps = page.locator('[data-plan-step] [data-plan-node]')
      await expect(steps.last()).toBeVisible()
      await expect(summary).toContainText(nodeIndex(prefix).apr20_0780.text, { useInnerText: true })
      expect(await steps.evaluateAll(links => links.slice(-3).map(link => link.getAttribute('data-plan-node')))).toEqual([
        'apr20_0620',
        'apr20_0730',
        'apr20_0770',
      ])
      await change.click()
      await row('ACH_ALL_LIGHTS').click()
      await expect(page.locator('[data-active-target] [role=progressbar]')).toHaveAttribute('aria-valuemax', '13')
      const orbs = page.locator('[data-plan-pivot]')
      expect((await orbs.count()) > 0 && (await orbs.count()) <= 3).toBeTruthy()
      await toggle.click()
      await expect(orbs).toHaveCount(0)
      await toggle.click()
      await change.click()
      for (const query of [jet.id, jet[lang].title, jet[lang].description]) {
        await targetFilter.fill(query)
        await expect(rows).toHaveCount(1)
      }
      await row(jet.id).click()
      await expect(page.locator('.node[data-node=apr16_0210][data-planner-node=critical]')).toBeVisible()
      const check = page.locator('[data-plan-step] input').first()
      await check.check()
      await expect(check).toBeChecked()
      await expect(page.locator('.planner-target-pill')).toContainText(jet[lang].title, { useInnerText: true })
      await capture('jet-saito-desktop')
      await shield.click()
      homeRequests.length = 0
      await page.goto('/' + prefix + '/')
      await expect(page.locator('.home-continue-link')).toContainText(hidden + ' #19', { useInnerText: true })
      expect(homeRequests).toEqual([])
      await page.locator('.home-continue-link').click()
      await change.click()
      await expect(picker).toBeVisible()
    })
  })

  test.describe(() => {
    test.use({ viewport: { width: 375, height: 812 } })
    test(`achievement categories fit below mobile tabs in ${prefix}`, async ({ page, guide, companion }) => {
      await guide.gotoChapter(prefix, 'public/apr-16')
      await companion.openAchievements()
      const picker = companion.achievements
      await expect(picker).toBeVisible()
      await expect(page.locator('[data-category]')).toHaveCount(4)
      expect(
        await page
          .locator('.planner-panel')
          .evaluate(
            el =>
              el.scrollWidth <= el.clientWidth &&
              document.documentElement.scrollWidth <= innerWidth &&
              [...el.querySelectorAll('[data-category]')].every(button => button.scrollWidth <= button.clientWidth),
          ),
      ).toBeTruthy()
      await page.locator('.companion-panel [role=tablist]').evaluate(el => el.parentElement!.scrollIntoView({ block: 'start' }))
      expect(
        await page
          .locator('[data-category=ending]')
          .evaluate(
            el =>
              el.getBoundingClientRect().top >=
              document.querySelector('.companion-panel [role=tablist]')!.getBoundingClientRect().bottom,
          ),
      ).toBeTruthy()
      const screens = process.env.CLANNAD_ACHIEVEMENT_SCREENSHOTS
      if (prefix === 'zh' && screens)
        await page.screenshot({ path: path.join(screens, 'picker-mobile-375.png'), animations: 'disabled' })
    })
  })
}

for (const [lang, label] of [
  ['en', 'Didn’t encounter this choice'],
  ['zh', '当时没遇到这个选项'],
  ['ja', 'この選択肢は出なかった'],
]) {
  test(`skipped choice history in ${lang}`, async ({ page, guide, companion }) => {
    await guide.gotoChapter(lang, 'public/apr-18', 'apr18_0790')
    await expect(page.locator('.node-main').first()).toBeVisible()
    await companion.open()
    const panel = companion.panel
    await companion.pickTarget('kotomi_0950')
    await panel.locator('[data-plan-from-card]').click()
    const lunch = panel.locator('[data-plan-history=apr18_0520]')
    await expect(lunch.locator('option[value=skip]')).toHaveText(label, { useInnerText: true })
    await expect(panel.locator('[data-plan-history=apr15_0290] option[value=skip]')).toHaveCount(0)
    await lunch.selectOption('skip')
    expect(await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:plannerHistory')!).current.apr18_0520)).toBe(null)
    for (const [key, value] of Object.entries({
      apr15_0290: 'apr15_0310',
      apr18_0670: 'apr18_0680',
      apr16_0410: 'apr16_0430',
      apr18_0550: 'skip',
      apr18_0460: 'apr18_0470',
      apr17_0260: 'apr17_0270',
    }))
      await companion.selectHistory(key, value)
    await expect(panel.locator('[data-plan-status=conditional] [data-plan-step]').first()).toBeVisible()
  })
}

test('rewind clears conflicting history and recovers a route', async ({ page, guide, companion }) => {
  const panel = companion.panel
  const rewind = panel.locator('[data-plan-rewind]')
  await guide.gotoChapter('zh', 'public/apr-18', 'apr18_0290')
  await expect(page.locator('.node-main').first()).toBeVisible()
  await companion.open()
  await companion.pickTarget('kotomi_0950')
  await panel.locator('[data-plan-from-card]').click()
  const book = panel.locator('[data-plan-history=apr17_0260]')
  await expect(book.locator('option[value=skip]')).toHaveText('当时没遇到这个选项', { useInnerText: true })
  await expect(panel.locator('[data-plan-history=apr15_0290] option[value=skip]')).toHaveCount(0)
  await panel.locator('[data-plan-history=apr17_0230]').selectOption('skip')
  await expect(rewind.locator('[data-plan-node=apr17_0240]')).toBeVisible()
  await expect(book).toHaveCount(0)
  expect(await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:plannerHistory')!).current.apr17_0230)).toBe(null)
  await panel.locator('[data-plan-from-title]').click()
  await page.evaluate(flags => {
    localStorage.setItem('clannad:progress', JSON.stringify(flags.map(flag => 'clear:' + flag)))
    localStorage.setItem('clannad:plannerTarget', JSON.stringify('after_story_0970'))
  }, AFTER_STORY_CLEAR_FLAGS)
  await guide.gotoChapter('zh', 'after-story', 'after_story_0430')
  await expect(page.locator('.node-main').first()).toBeVisible()
  await companion.open()
  const help = panel.locator('[data-plan-history=apr20_0210]')
  await help.selectOption('apr20_0230')
  await expect(rewind).toHaveText(/4月20日 帮忙/, { useInnerText: true })
  await expect(panel).toHaveText(/重新通关渚线/, { useInnerText: true })
  await rewind.locator('[data-plan-node=apr20_0220]').click()
  await expect(page).toHaveURL(url => url.href.endsWith('/public/apr-20?node=apr20_0220'))
})

test('save hints and resumed plans distinguish optional history from losing choices', async ({ page, guide, companion }) => {
  const screens = process.env.CLANNAD_PLANNER_SCREENSHOTS
  async function capture(name: string) {
    if (!screens) return
    await page.evaluate(() => document.fonts.ready.then(() => true))
    await page.screenshot({ path: path.join(screens, name + '.png'), animations: 'disabled' })
  }
  const card = page.locator('[data-save-point]')
  await guide.gotoChapter('zh', 'public/apr-16', 'apr16_0410')
  await guide.toggleSaveHints()
  const tomoyo = card.getByRole('button', { name: '坂上智代', exact: true }).locator('..')
  await expect(tomoyo).toBeVisible()
  await expect(tomoyo).not.toContainText('很在意')
  await capture('apr16-0410-savepoint')

  await guide.gotoChapter('zh', 'nagisa', 'nagisa_1630')
  for (const name of ['幸村的光玉', '幸村 Good Ending']) {
    const row = card.getByRole('button', { name, exact: true }).locator('..')
    await expect(row).toContainText('4月28日 想想办法')
    await expect(row).toContainText('4月27日 可以 + 4月28日 陪芽衣妹妹玩')
    await expect(row).not.toContainText('4月23日 代接电话')
  }
  await card.scrollIntoViewIfNeeded()
  await capture('nagisa-1630-savepoint')

  await guide.gotoChapter('zh', 'fujibayashi', 'fujibayashi_0200')
  await expect(card).toBeVisible()
  await expect(card.locator('[data-save-prior], [data-save-outcome]')).toHaveCount(0)
  await capture('fujibayashi-0200-savepoint')

  await guide.gotoChapter('zh', 'yukine', 'yukine_0060')
  await companion.open()
  await companion.pickTarget('tomoyo_0950')
  await expect(companion.steps.first()).toBeVisible()
  await expect(companion.steps.locator('[data-plan-node=apr15_0270]')).toHaveCount(0)
  await companion.change.click()
  await companion.pickTarget('yukine_0620')
  await companion.active.locator('[data-plan-from-card]').click()
  await expect(companion.active.locator('[data-plan-from-title]')).toBeVisible()
  await expect(guide.chartCard('yukine_0080')).toHaveAttribute('data-planner-node', 'critical')
  await expect(guide.chartCard('yukine_0070')).not.toHaveAttribute('data-planner-node', 'trap')
  await capture('yukine-0070-plan')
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
  await expect(pill).toHaveText('存档点', { useInnerText: true })
  expect(await storage()).toBe('true')
  await expect(markers.filter({ visible: true }).first()).toBeVisible()
  await expect(page.locator('.nav [aria-current=page] [data-save-count]')).toHaveAttribute('data-save-count', '1')
  await expect(card).toHaveAttribute('data-save-point', 'cross-route')
  await expect(card).toHaveText(/古河渚 \/ 幸村俊夫/, { useInnerText: true })
  await expect(card.getByRole('button', { name: '伊吹风子' })).toHaveCount(1)
  await expect(card).toHaveText(/智代 64 连击/, { useInnerText: true })
  await expect(card).not.toHaveText(/坂上智代\s*[(（]幸村的光玉/, { useInnerText: true })
  await guide.toggleSaveHints()
  await expect(pill).not.toBeAttached()
  await expect(markers.or(card)).toHaveCount(0)
  expect(await storage()).toBe('false')
  await guide.toggleSaveHints()
  await guide.gotoChapter('zh', 'public/apr-18', 'apr18_0290')
  await expect(card).toBeVisible()
})

test('Save Hints filter earlier decisions by choice and expand prior steps', async ({ page, guide }) => {
  const card = page.locator('[data-save-point]')
  await guide.gotoChapter('zh', 'public/apr-18', 'apr18_0290')
  await guide.toggleSaveHints()
  const combo = card.getByRole('button', { name: '智代 64 连击' })
  await expect(combo.locator('..')).toHaveText(/幸村的光玉/, { useInnerText: true })
  for (const summary of await card.locator('[data-save-prior] summary').all()) await summary.click()
  await expect(card).toHaveText(/4月17日 打个招呼试试/, { useInnerText: true })
  await expect(card).toHaveText(/4月17日 跟着她走/, { useInnerText: true })
  await guide.gotoChapter('zh', 'public/apr-21', 'apr21_0080')
  await expect(combo.locator('..').locator('[data-save-outcome]')).toHaveText(/4月18日 去睡一会儿 \/ 4月19日 去资料室/, {
    useInnerText: true,
  })
  for (const menu of ['apr18_0580', 'apr24_0380']) {
    await page.goto('/zh/guide/public/apr-' + menu.slice(3, 5) + '?node=' + menu)
    const yukine = card.getByRole('button', { name: '宫泽有纪宁' }).locator('..')
    await expect(yukine).not.toHaveText(/4月15日 很在意/, { useInnerText: true })
  }
  await guide.gotoChapter('zh', 'public/apr-24', 'apr24_0780')
  const hug = card.getByText('抱住她', { exact: true }).locator('..')
  await expect(hug.getByRole('button', { name: '古河渚 / 幸村俊夫' }).locator('..')).not.toHaveText(/不接电话/, {
    useInnerText: true,
  })
  await expect(hug.getByRole('button', { name: '伊吹风子' }).locator('..')).toHaveText(/4月23日 叫住她 \/ 4月24日 叫住她/, {
    useInnerText: true,
  })
  const stay = card.getByText('保持这样', { exact: true }).locator('..')
  await expect(stay.getByRole('button', { name: '伊吹风子' }).locator('..')).not.toHaveText(/4月23日 叫住她/, {
    useInnerText: true,
  })
  await guide.gotoChapter('zh', 'public/apr-22', 'apr22_0600')
  const earlier = card.locator('[data-save-prior] details')
  const more = earlier.locator('summary')
  await expect(card.locator('[data-save-outcome]')).toHaveText(/4月20日 帮忙/, { useInnerText: true })
  await expect(more).toHaveText(/^\+3/, { useInnerText: true })
  await expect(card).not.toHaveText(/看看他住哪送过去/, { useInnerText: true })
  await more.click()
  await expect(card).toHaveText(/4月21日 看看他住哪送过去/, { useInnerText: true })
  await expect(card).not.toHaveText(/很烦人/, { useInnerText: true })
  await more.press('Enter')
  await expect(card).not.toHaveText(/看看他住哪送过去/, { useInnerText: true })
  await guide.gotoChapter('zh', 'nagisa', 'nagisa_1630')
  await expect(card.getByRole('button', { name: '幸村的光玉' }).locator('..')).toHaveText(/4月28日 想想办法/, {
    useInnerText: true,
  })
  await guide.gotoChapter('zh', 'fuuko', 'fuuko_1450')
  for (const ending of ['风子 True Ending', '风子 Good Ending 1']) {
    const row = await card.getByRole('button', { name: ending }).locator('..').innerText()
    expect(row).toMatch(/4月23日 叫住她/)
    expect(row).toMatch(/5月11日 接替他背/)
  }
  await guide.gotoChapter('zh', 'fujibayashi', 'fujibayashi_0200')
  await expect(card).toHaveAttribute('data-save-point', 'in-route')
  await expect(card).toHaveText(/椋 Good Ending/, { useInnerText: true })
  await expect(card).toHaveText(/杏的光玉/, { useInnerText: true })
  await expect(card.locator('[data-save-follow-up]')).toHaveText(/后续关键选项/, { useInnerText: true })
})

test('Save Hints filter AFTER STORY prerequisites by recorded history', async ({ page, guide }) => {
  const card = page.locator('[data-save-point]')
  await guide.gotoChapter('zh', 'after-story', 'after_story_0430')
  await guide.toggleSaveHints()
  const akio = card.getByRole('button', { name: '秋生 Good Ending' })
  await expect(akio.locator('..').locator('[data-save-requires]')).toHaveText(/光玉 ≥ 11/, { useInnerText: true })
  await expect(card).not.toHaveText(/汐|直幸/, { useInnerText: true })
  const yoshino = card.getByRole('button', { name: '芳野的光玉' })
  await expect(yoshino.locator('..')).toHaveText(/4月20日 帮忙/, { useInnerText: true })
  await page.evaluate(() =>
    localStorage.setItem('clannad:plannerHistory', JSON.stringify({ school: { apr20_0210: 'apr20_0230' } })),
  )
  await page.reload()
  await expect(akio).toBeVisible()
  await expect(yoshino).toHaveCount(0)
  await page.evaluate(() => localStorage.removeItem('clannad:plannerHistory'))
  for (const lang of ['zh', 'en', 'ja']) {
    await guide.gotoChapter(lang, 'after-story', 'after_story_1680')
    await expect(card).toHaveText(/隐藏结局|Hidden Ending|隠しエンド/, { useInnerText: true })
    await expect(card).toHaveText(/= 13/, { useInnerText: true })
    await expect(card.getByRole('button')).toHaveCount(2)
    await expect(card).not.toHaveText(/汐|Ushio/, { useInnerText: true })
    await guide.toggleSpoilerShield()
    await expect(card).toHaveText(/汐|Ushio/, { useInnerText: true })
    await expect(card).not.toHaveText(/直幸|風子|公子|Naoyuki|Fuko|Kouko|风子/, { useInnerText: true })
    await guide.toggleSpoilerShield()
    for (const width of [320, 375]) {
      await page.setViewportSize({ width, height: 740 })
      expect(
        await page
          .locator('.mast')
          .evaluate(
            el =>
              el.scrollWidth <= el.clientWidth &&
              [...el.children].every(button => button.getBoundingClientRect().right <= innerWidth),
          ),
        lang + ' ' + width,
      ).toBeTruthy()
    }
    await page.setViewportSize({ width: 1440, height: 900 })
  }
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
  await page.locator('summary').filter({ hasText: '学园篇通关' }).click()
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
  await expect(hint).toHaveText(/建议在此存档/, { useInnerText: true })
  await expect(hint).toHaveText(/抱住她.*古河渚/, { useInnerText: true })
  await guide.toggleSaveHints()
  await expect(hint).not.toBeAttached()
  await expect(page.locator('[data-save-here]')).toHaveCount(0)
})

for (const lang of ['zh', 'en', 'ja']) {
  test.describe(() => {
    test.use({ viewport: { width: 390, height: 844 } })

    test(`progress warnings respect the shield in ${lang}`, async ({ page, guide, companion }) => {
      await guide.gotoChapter(lang, 'intro')
      const shield = guide.shield
      const panel = companion.panel
      const warning = panel.locator('[data-save-warning]')
      for (const enabled of [true, false]) {
        if (!enabled) await shield.click()
        await expect(shield).toHaveAttribute('aria-pressed', String(enabled))
        await companion.open()
        await companion.tab('progress').click()
        await expect(warning).toBeVisible()
        if (enabled) {
          await expect(panel).not.toHaveText(/汐|Ushio|直幸|Naoyuki/, { useInnerText: true })
          await expect(warning).toHaveText(/隐藏结局|Hidden Ending|隠しエンド/, { useInnerText: true })
        } else {
          await expect(warning).toHaveText(lang === 'en' ? /Ushio/ : /汐/, { useInnerText: true })
        }
        await page.keyboard.press('Escape')
        await expect(panel).toBeHidden()
      }
    })
  })
}

test.describe(() => {
  test.use({ viewport: { width: 390, height: 844 } })

  test('search opens a route and date navigation scrolls the chart', async ({ page, guide, search }) => {
    await guide.gotoChapter('zh', 'intro')
    await search.open()
    await search.query('智代线')
    const first = search.options.first()
    await expect(first).toHaveText(/坂上智代/, { useInnerText: true })
    await first.click()
    await expect(page).toHaveURL('/zh/guide/tomoyo')
    for (const size of [
      { width: 390, height: 844 },
      { width: 1360, height: 920 },
    ]) {
      await page.setViewportSize(size)
      await expect(page.locator('.zoom-fit').filter({ hasText: '适宽' })).toBeVisible()
      const dates = page.getByLabel('跳转到日期', { exact: true })
      await dates.selectOption({ label: '5月11日' })
      await page.waitForFunction(() => {
        const pane = document.querySelector('.viewport')!.getBoundingClientRect()
        const card = document.querySelector('[data-node=tomoyo_0480]')!.getBoundingClientRect()
        return card.top >= pane.top && card.bottom <= pane.bottom && card.left >= pane.left && card.right <= pane.right
      })
      await page.reload()
    }
    await guide.gotoChapter('zh', 'public/apr-24', 'apr24_0800')
    const drawer = guide.drawer
    await expect(drawer.locator('li[aria-current=true]')).toHaveText(/抱住她/, { useInnerText: true })
    await expect(drawer).toHaveText(/风子 True Ending/, { useInnerText: true })
    await drawer.getByRole('button', { name: /朋也面对哭泣的渚/ }).click()
    await expect(page).toHaveURL(url => url.href.endsWith('/apr-24?node=apr24_0780'))
  })
})

test.describe(() => {
  test.use({ viewport: { width: 1360, height: 920 } })

  test('School Life prerequisites and ending completions update event availability', async ({ page, guide, companion }) => {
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
      await panel.evaluate(el => {
        const drag = new DataTransfer()
        drag.setData('text/plain', 'text')
        return el.dispatchEvent(new DragEvent('dragover', { bubbles: true, cancelable: true, dataTransfer: drag }))
      }),
    ).toBe(true)
    const meters = panel.locator('.companion-summary').getByRole('progressbar')
    await panel.locator('[data-plan-target]').fill('公共路线')
    expect(
      await meters.evaluateAll(bars => bars.map(bar => [bar.getAttribute('aria-valuenow'), bar.getAttribute('aria-valuemax')])),
    ).toEqual([
      ['0', '13'],
      ['0', '12'],
    ])
    await expect(panel.locator('[data-pick-target]')).toHaveCount(3)
    await button(/^特殊事件/).click()
    await panel.locator('[data-plan-target]').fill('公共路线')
    await expect(panel.locator('[data-pick-target]')).toHaveCount(2)
    await panel.locator('[data-plan-target]').clear()
    // The chart is in AFTER STORY, but the target is a School Life award.
    await button(/^光玉（/).click()
    await companion.pickTarget('tomoyo_0930')
    await expect(panel.locator('[data-plan-status=blocked]')).toBeVisible()
    await expect(panel.locator('[data-plan-unlock]')).toHaveCount(0)
    await expect(button(/我已解锁 AFTER STORY/)).toHaveCount(0)
    const prerequisite = active.getByRole('listitem')
    await expect(prerequisite).toHaveCount(1)
    await expect(prerequisite).toHaveText(/美佐枝 Good Ending/, { useInnerText: true })
    await prerequisite.locator('[data-plan-pivot=misae_0140]').click()
    await expect(panel.locator('[data-active-target=misae_0140]')).toBeVisible()
    await change.click()
    await page.evaluate(() => Object.defineProperty(window, 'showDirectoryPicker', { value: undefined }))
    await progress.click()
    const chooser = page.waitForEvent('filechooser')
    await button('选择存档文件夹').click()
    expect(
      await (await chooser).element().evaluate(input => input instanceof HTMLInputElement && input.webkitdirectory),
    ).toBeTruthy()
    await orbs.fill('1')
    await plan.click()
    async function checkWishes(unlocked: boolean) {
      await button(/^特殊事件/).click()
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
        await button(/^结局/).click()
        await companion.pickTarget(ending)
        const completion = active.locator('[data-plan-completion]')
        await expect(completion).toHaveAttribute('aria-pressed', String(!marked))
        await completion.click()
        await expect(completion).toHaveAttribute('aria-pressed', String(marked))
        expect(await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:progress')!).includes('clear:2'))).toBe(marked)
        await change.click()
        await checkWishes(marked)
      }
    }
    await companion.pickTarget('tomoyo_0520')
    await expect(panel.locator('[data-plan-status=blocked]')).toBeVisible()
    await expect(active.locator('[data-plan-pivot=nagisa_1690]')).toBeVisible()
    await progress.click()
    const schoolSummary = panel.locator('summary').filter({ hasText: '学园篇通关' })
    await schoolSummary.click()
    const clear = (flag: number) => panel.locator('[data-plan-clear="' + flag + '"]')
    await clear(2).check()
    await clear(15).check()
    await plan.click()
    const steps = active.locator('[data-plan-step] [data-plan-node]')
    const combo = await steps.evaluateAll(items => items.map(item => item.getAttribute('data-plan-node')))
    for (const id of ['apr15_0270', 'apr17_0550', 'apr18_0310', 'apr18_0350', 'tomoyo_0080', 'tomoyo_0400', 'tomoyo_0500']) {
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
  await expect(panel.getByText(/当前为手动数值.*0 颗/)).toBeVisible()
  await button('重置进度').click()
  await expect(button('确认重置')).toBeVisible()
  await plan.click()
  await button(/^特殊事件/).click()
  await companion.pickTarget('after_story_1250')
  const card = panel.locator('[data-plan-unlock]')
  await expect(card.getByText(/学园篇通关 0\/12/)).toBeVisible()
  await expect(active.locator('li:visible')).toHaveCount(0)
  await expect(card.locator('[data-plan-pivot]')).toHaveCount(12)
  await expect(page.locator('.companion-active-dot')).toHaveCount(0)
  await expect(card.locator('details[open]')).toHaveCount(0)
  await button(/我已解锁 AFTER STORY/).click()
  await expect(panel.locator('[data-plan-status=reachable]')).toBeVisible()
  await expect(tick).toBeVisible()
  await expect(panel.locator('[data-plan-history], [data-plan-from-card]')).toHaveCount(0)
  await expect(page.locator('.companion-active-dot')).toBeVisible()
  await expect(active.locator('[data-plan-step]')).toHaveCount(14)
  await tick.check()
  await change.click()
  await companion.pickTarget('nagisa_1330')
  await change.click()
  await companion.pickTarget('after_story_1250')
  await expect(tick).toBeChecked()
  await panel.locator('[data-plan-completion]').click()
  await expect(panel.locator('[data-plan-status=collected]')).toBeVisible()
  await expect(page.locator('.companion-active-dot')).toHaveCount(0)
  await button('查看重玩路线').click()
  await expect(tick).not.toBeChecked()
  await panel.locator('[data-plan-completion]').click()
  await expect(tick).toBeChecked()
  await expect(button('收起重玩路线')).toHaveCount(0)
  await progress.click()
  await expect(button('确认重置')).toHaveCount(0)
  await expect(orbs).toHaveValue('13')
  await expect(panel.locator('[data-orb-source]')).toHaveCount(14)
  await panel.locator('summary').filter({ hasText: 'AFTER STORY 关键里程碑' }).click()
  expect(
    await panel
      .locator('[data-plan-clear]:visible')
      .evaluateAll(elements => elements.map(el => el.getAttribute('data-plan-clear'))),
  ).toEqual(['32', '43'])
  const tabs = panel.locator('[role=tablist]').locator('..')
  expect(await tabs.evaluate(el => el.clientWidth === el.parentElement!.parentElement!.clientWidth)).toBeTruthy()
  await panel.locator('summary').filter({ hasText: '学园篇通关' }).click()
  await button('清除全部 12 项').click()
  await button(/同步标记已解锁/).click()
  await expect(orbs).toHaveValue('13')
  await orbs.fill('12')
  await panel.locator('summary').filter({ hasText: '14 处光玉' }).click()
  for (const flag of [8, 11, 7, 14]) await panel.locator('[data-orb-source="' + flag + '"]').check()
  await plan.click()
  await change.click()
  await button(/^结局/).click()
  await expect(panel.locator('[data-recommend-target=nagisa_1330]')).toBeVisible()
  await companion.pickTarget('after_story_1740')
  await expect(active.locator('[data-plan-pivot=nagisa_1330]')).toBeVisible()
  await change.click()
  await button(/^光玉（/).click()
  await companion.pickTarget('after_story_1830')
  await expect(panel.locator('[data-plan-status=blocked]')).toBeVisible()
  await expect(active.locator('li')).toHaveCount(1)
  await expect(active.locator('[data-plan-pivot=nagisa_1330]')).toBeVisible()
  await guide.toggleSpoilerShield()
  await expect(active.getByText('风子的光玉', { exact: true })).toBeVisible()
  await active.locator('[data-plan-pivot=nagisa_1330]').click()
  await progress.click()
  await panel.locator('[data-plan-clear="32"]').check()
  await plan.click()
  await button('查看重玩路线').click()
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
  await button(/^特殊事件/).click()
  await companion.pickTarget('nagisa_1330')
  await guide.toggleSpoilerShield()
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
  await expect(button('查看重玩路线')).toBeVisible()
  await change.click()
  await button(/^光玉（/).click()
  await companion.pickTarget('after_story_0630')
  const question = panel.locator('[data-plan-history=nagisa_1780]')
  await expect(question).toBeVisible()
  await expect(question.locator('option[value=skip]')).toHaveCount(0)
  await question.selectOption('nagisa_1800')
  await expect(panel.getByText(/当前记录的学园篇选择与该目标冲突/)).toBeVisible()
  await progress.click()
  await companion.orbInput().fill('12')
  await button('按最新进度推荐下一条路线').click()
  await companion.pickTarget('after_story_1860')
  await expect(active.locator('[data-answer=nagisa_1780]')).toBeVisible()
  const optional = active.locator('[data-plan-history=apr20_0210]')
  await expect(optional).toBeVisible()
  await expect(active).not.toHaveText(/必选 ·/, { useInnerText: true })
  await optional.selectOption('skip')
  await expect(active.locator('[data-answer=apr20_0210]')).toBeVisible()
  expect((await panel.locator('[data-plan-status]').getAttribute('data-plan-status')) ?? '').toMatch(/^(reachable|conditional)$/)
  await active.locator('[data-answer=apr20_0210]').click()
  await change.click()
  await button(/^特殊事件/).click()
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
  const mismatch = panel.getByText(/已勾选全部 14 处/)
  await expect(mismatch).toBeVisible()
  await panel.locator('[data-plan-target]').fill('公共路线')
  await expect(mismatch).toHaveCount(0)
  await button(/^光玉（/).click()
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
  await expect(page.locator('.home-continue-link')).toHaveText(/继续上次标记的章节/, { useInnerText: true })
  await expect(page.locator('.home-continue-link')).toHaveAttribute('href', '/zh/guide/public/apr-21')
})

test('route notes follow planner conditions in order for endings and events', async ({ guide, companion }) => {
  // Rebuild the planner once from source data as an independent reference for both targets.
  test.slow()
  const notes = companion.notes
  const plannerLabels = nodeIndex('en')
  const solver = createPathPlanner(generatePlanner())
  await guide.gotoChapter('en', 'public/apr-14')
  await companion.open()
  for (const id of ['misae_0140', 'fuuko_0850']) {
    if (id === 'fuuko_0850') {
      await companion.change.click()
      await companion.panel.getByRole('button', { name: /^Special Events/ }).click()
    }
    await companion.pickTarget(id)
    const conditions = solver.plan(id, []).conditions
    const checks = [...conditions.filter(c => c.prior), ...conditions.filter(c => !c.prior)]
    expect(checks.some(check => check.basis === 'aggregate')).toBeTruthy()
    expect(checks.some(check => check.basis === 'routeState')).toBeTruthy()
    expect(checks.some(check => check.basis === 'sourceGuard')).toBeTruthy()
    await expect(notes.locator('summary')).toHaveText('Route notes (' + checks.length + ')', { useInnerText: true })
    await expect(notes).not.toHaveAttribute('open')
    await notes.locator('summary').click()
    await expect(notes.locator('h4')).toHaveText(['Assumed by this path'])
    const rows = await notes.locator('li').allTextContents()
    for (const [index, check] of checks.entries()) {
      if (check.date) expect(rows[index].startsWith(plannerLabels[check.date].text), check.node).toBeTruthy()
    }
    const links = await notes
      .locator('a')
      .evaluateAll(items => items.map(link => [link.getAttribute('href'), link.textContent?.trim()]))
    expect(links).toEqual(
      checks.flatMap(({ node, branch }) =>
        (node === branch ? [node] : [node, branch]).map(key => [
          '/en/guide/' + plannerLabels[key].sectionId + '?node=' + key,
          plannerLabels[key].text,
        ]),
      ),
    )
  }
})

test('target picker loads once and shields ending recipes', async ({ page, guide, companion }) => {
  const bundles: string[] = []
  page.on('request', request => {
    if (/\/assets\/companion-panel-[^/]+\.js/.test(request.url())) bundles.push(request.url())
    expect(!request.url().includes('reachability.bdd')).toBeTruthy()
  })
  await page.goto('/en/guide/public/apr-14')
  await expect(page.locator('.node').first()).toBeVisible()
  expect(bundles, 'companion graph is absent from initial guide requests').toEqual([])
  await companion.open()
  const target = page.locator('[data-plan-target]')
  await expect(target).toBeVisible()
  const cards = page.locator('[data-pick-target]')
  const active = companion.active
  const changeTarget = companion.change
  const targetLabels = await cards.evaluateAll(items => items.map(item => item.getAttribute('aria-label')))
  expect(targetLabels.length).toBe(48)
  await expect(page.locator('[data-recommend-target]').first()).toHaveAttribute('data-recommend-target', 'misae_0140')
  await page.locator('[data-plan-filter=bad]').click()
  await expect(cards).toHaveCount(29)
  await page.locator('[data-plan-filter=all]').click()
  await target.fill('Misae')
  await expect(cards).toHaveCount(2)
  await target.clear()
  expect(new Set(targetLabels).size, 'ending targets have distinct labels').toBe(targetLabels.length)
  for (const [id, recipe, safeTag] of [
    ['fuuko_1860', /April 23, 24 or 25.*Stay like this.*May 11.*Can we stay like this”/, 'Apr 24 · Stay like this'],
    ['fuuko_1870', /April 23 or 24.*Embrace her.*May 11.*Can we stay like this\?”/, 'Apr 24 · Embrace her'],
    ['after_story_1860', /fewer than 13.*Say nothing.*exactly 13/],
  ] as const) {
    if (safeTag) {
      const card = companion.target(id)
      await expect(guide.shield).toHaveAttribute('aria-pressed', 'true')
      await expect(card.getByText(safeTag, { exact: true })).toHaveCount(1)
      expect((await card.getAttribute('aria-label'))?.endsWith(' · ' + safeTag)).toBeTruthy()
    }
    await companion.pickTarget(id)
    await expect(active.getByRole('button', { name: /spoiler|reveal/i })).toHaveCount(0)
    if (safeTag) {
      const summaryTag = active.locator('div:has(> strong) + p')
      await expect(summaryTag).toHaveText(safeTag)
      await expect(summaryTag).not.toHaveText(/Good Ending|dating Nagisa/i, { useInnerText: true })
    }
    await expect(active).not.toHaveText(recipe, { useInnerText: true })
    await guide.toggleSpoilerShield()
    await expect(active).toHaveText(recipe, { useInnerText: true })
    if (id.startsWith('fuuko_')) await expect(active).toHaveText(/Be THE man/, { useInnerText: true })
    await guide.toggleSpoilerShield()
    await expect(active).not.toHaveText(recipe, { useInnerText: true })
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
  await expect(keyCard.getByText('✓ Key choice', { exact: true })).toBeVisible()
  await expect(page.locator('[data-node=apr18_0330][data-planner-node=path]')).toBeVisible()
  await expect(page.locator('[data-planner-node=critical]:not([data-card-kind=option])')).toHaveCount(0)
  await active.locator('[data-plan-step]').last().scrollIntoViewIfNeeded()
  await pill.locator('button').first().click()
  expect(await companion.panel.evaluate(el => el.parentElement?.scrollTop)).toBe(0)
  await expect(overlayToggle).toHaveAttribute('aria-pressed', 'true')
  await expect(overlayToggle).toHaveText('Shown on flowchart', { useInnerText: true })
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
  await expect(banner).toHaveText('Prerequisites', { useInnerText: true })
  await expect(page.locator('[data-plan-history], [data-plan-step]')).toHaveCount(0)
  await page.locator('[data-plan-unlock] summary').click()
  await expect(page.locator('[data-plan-pivot=nagisa_2010]')).toBeVisible()
  await page.locator('[data-plan-pivot=misae_0140]').click()
  await expect(active).toHaveAttribute('data-active-target', 'misae_0140')
  await expect(page.locator('.planner-panel[data-plan-status=conditional]')).toBeVisible()
  const decisions = companion.steps
  await expect(decisions).toHaveCount(32)
  const conditionalLabel = 'Follow these 32 choices (additional route conditions apply)'
  await expect(banner).toHaveText(conditionalLabel, { useInnerText: true })
  const freeNote = page.getByText('Other choices may change which menus appear later', { exact: false })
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
  expect((await decisions.allInnerTexts()).join(' ')).not.toMatch(/✕|Avoid|Required|Recommended/)
  await step.click()
  const trapCard = guide.chartCard('misae_0040')
  await expect(page.locator('.node[data-node=misae_0040][data-planner-node=trap]')).toBeVisible()
  const trapButton = trapCard.getByRole('button', { name: /\bAvoid\b/ })
  await expect(trapButton).toBeVisible()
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
  const trapLayout = () => trapCard.evaluate((el: HTMLElement) => [el.offsetLeft, el.offsetTop, el.offsetWidth, el.offsetHeight])
  const highlightedLayout = await trapLayout()
  await page.locator('.planner-clear-overlay').click()
  await expect(trapButton).toHaveCount(0)
  expect(await trapLayout()).toEqual(highlightedLayout)
  await expect(pill).toHaveCount(0)
  await expect(overlayToggle).toHaveAttribute('aria-pressed', 'false')
  await expect(overlayToggle).toHaveText('Show on flowchart', { useInnerText: true })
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
  await page.getByRole('button', { name: /^Light Orbs/ }).click()
  await expect(cards.locator('svg [id^=orb-halo-]')).toHaveCount(14)
  for (const name of ['Misae’s Light Orb', 'Koumura’s Light Orb']) {
    await expect(cards.getByText(name, { exact: true })).toHaveCount(1)
  }
  await page.getByRole('button', { name: /^Special Events/ }).click()
  await expect(cards.locator('.cvg-event-icon')).toHaveCount(13)
  await expect(cards.locator('.lucide-sparkles')).toHaveCount(1)
  const branches = await page.locator('[data-pick-target=nagisa_1330], [data-pick-target=nagisa_1360]').allTextContents()
  expect(new Set(branches).size).toBe(2)
  await companion.pickTarget('fuuko_0850')
  await expect(active.locator('.cvg-event-master')).toBeVisible()
  const masterSteps = await decisions
    .locator('[data-plan-node]')
    .evaluateAll(items => items.map(item => item.getAttribute('data-plan-node')))
  const schedule = [
    'apr21_0320',
    'apr22_0770',
    'apr23_1050',
    'apr24_0720',
    'apr24_0790',
    'apr25_0240',
    'fuuko_0210',
    'fuuko_0270',
    'fuuko_0470',
    'fuuko_0530',
    'fuuko_0610',
    'fuuko_0710',
    'fuuko_0800',
  ]
  expect(masterSteps.filter(id => id && schedule.includes(id))).toEqual(schedule)
  await decisions.first().locator('input').check()
  await notes.locator('summary').click()
  await expect(notes.locator('[data-plan-node=fuuko_0850]')).toBeVisible()
  await page.evaluate(() => localStorage.setItem('clannad:progress', JSON.stringify(['Master'])))
  await page.reload()
  await companion.open()
  await expect(active, 'target restored on reload').toHaveAttribute('data-active-target', 'fuuko_0850')
  await expect(page.locator('[data-planner-node], [data-planner-edge]')).toHaveCount(0)
  await expect(banner).toHaveText(/^Achieved/, { useInnerText: true })
  await expect(decisions).toHaveCount(0)
  await page.setViewportSize({ width: 390, height: 844 })
  await page.getByRole('button', { name: 'View replay route' }).click()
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
  await expect(page.getByRole('button', { name: 'Hide replay route' })).toBeVisible()
})

test('starting at the current card persists steps until the target changes', async ({ page, guide, companion }) => {
  const active = companion.active
  const changeTarget = companion.change
  const overlayToggle = active.locator('[data-planner-overlay-toggle]')
  const pill = page.locator('.planner-target-pill')
  const banner = companion.status
  const decisions = companion.steps
  const freeNote = page.getByText('Other choices may change which menus appear later', { exact: false })
  const notes = companion.notes
  await guide.gotoChapter('en', 'misae', 'misae_0060')
  await companion.open()
  await page.getByRole('button', { name: /^Endings/ }).click()
  await companion.pickTarget('misae_0140')
  await page.locator('[data-plan-from-card]').click()
  await expect(page.locator('.planner-panel[data-plan-status=reachable]')).toBeVisible()
  await expect(banner).toHaveText('Follow these 2 key choices to reach this target', { useInnerText: true })
  await expect(freeNote).toHaveCount(1)
  await expect(notes).toHaveCount(0)
  await decisions.first().locator('input').check()
  await page.reload()
  await companion.open()
  await expect(banner).toHaveText('Follow these 2 key choices to reach this target', { useInnerText: true })
  await expect(decisions.first().locator('input')).toBeChecked()
  await page.locator('.planner-clear-overlay').click()
  await changeTarget.click()
  expect(await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:plannerHistory')!))).toEqual({})
  await companion.pickTarget('misae_0150')
  await expect(active.getByText('Start: April 14', { exact: true })).toBeVisible()
  await expect(active.locator('[data-plan-from-title]')).toHaveCount(0)
  await expect(overlayToggle).toHaveAttribute('aria-pressed', 'true')
  await expect(pill).toBeVisible()
  await page.locator('[data-plan-from-card]').click()
  const recommended = page.locator('[data-plan-step=recommended]')
  expect(
    await recommended.locator('a').evaluateAll(links => links.map(a => a.getAttribute('href'))),
    'Only the planned choice is a quick jump',
  ).toEqual(['/en/guide/misae?node=misae_0070', '/en/guide/misae?node=misae_0130'])
  await recommended.locator('[data-plan-node=misae_0130]').click()
  await expect(page.locator('.node.focused[data-node=misae_0130][data-planner-node=critical]')).toBeVisible()
  await page.locator('[data-plan-from-title]').click()
})

test.describe(() => {
  test.use({ viewport: { width: 320, height: 640 } })

  test('conditional plan fits 320px across locales', async ({ page, guide, companion }) => {
    const changeTarget = companion.change
    const banner = companion.status
    const conditionalLabel = 'Follow these 32 choices (additional route conditions apply)'
    for (const [locale, title] of [
      ['en', 'My Guide'],
      ['zh', '我的攻略'],
      ['ja', '攻略ナビ'],
    ]) {
      await guide.gotoChapter(locale, 'public/apr-14')
      await companion.open()
      if (locale !== 'en') await changeTarget.click()

      await companion.pickTarget('misae_0140')
      await expect(page.getByRole('heading', { name: title })).toBeVisible()
      await expect(banner).toHaveText(
        locale === 'en'
          ? conditionalLabel
          : locale === 'zh'
            ? '按以下 32 个关键选项推进（需留意附加条件）'
            : '以下の32個の選択で進行（追加条件あり）',
        { useInnerText: true },
      )
      expect(
        await page.evaluate(() => {
          const contents = document.querySelector<HTMLElement>('.companion-panel')!.parentElement!
          return document.documentElement.scrollWidth <= 320 && contents.scrollWidth <= contents.clientWidth
        }),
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
    await expect(row.locator('[data-plan-conditional]')).toHaveText(/未出现可继续，无需读档/, { useInnerText: true })
  }
  expect((await active.locator('[data-plan-node=apr20_0230]').innerText()).trim()).toBe('拒绝')
  await notes.locator('summary').click()
  await expect(notes.locator('h4')).toHaveText(['本方案假设'])
  await active.locator('[data-plan-from-card]').click()
  const unanswered = active.locator('label:has([data-plan-history]) > span:first-child')
  await expect(unanswered.first()).toBeVisible()
  const labels = await unanswered.allTextContents()
  expect(labels.includes('4月18日 · 宿舍走廊遇见美佐枝')).toBeTruthy()
  expect(
    labels.every(label => /^4月\d+日 · .+/.test(label)),
    labels.join(', '),
  ).toBeTruthy()
  await active.locator('[data-plan-history=apr18_0860]').selectOption('apr18_0870')
  await expect(active.getByText('你已确认的选择')).toBeVisible()
  await active.locator('[data-plan-from-title]').click()
  await page.goto('/en')
  const resume = page.locator('.home-continue-link')
  await expect(resume).toHaveText(/Resume plan.*Misae/, { useInnerText: true })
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
    await expect(chapterGoals.locator('[data-entry-target=tomoyo_0930]')).toBeVisible()
    await expect(chapterGoals).toHaveText(/Followed by Tomoyo’s Good Ending/, { useInnerText: true })
    await chapterGoals.locator('[data-here-target=tomoyo_0940]').click()
    await expect(active.locator('[data-plan-history]').first()).toBeVisible()
    await expect(banner).toHaveText('Confirm earlier choices in this run', { useInnerText: true })
    await active.locator('[data-plan-from-title]').click()
    await expect(active.locator('[data-plan-step=critical] [data-plan-node=apr16_0430]')).toBeVisible()
  })
})

test('resuming from a later card adds the intervening condition', async ({ page, guide, companion }) => {
  const historyLabels = page.locator('label:has([data-plan-history]) > span:first-child')
  await guide.gotoChapter('zh', 'public/apr-21', 'apr21_0060')
  await companion.open()
  await companion.pickTarget('sunohara_0560')
  await page.locator('[data-plan-from-card]').click()
  await expect(historyLabels.first()).toBeVisible()
  await expect(page.locator('[data-plan-history=apr21_0030]')).toHaveCount(0)
  await guide.gotoChapter('zh', 'public/apr-21', 'apr21_0371')
  await companion.open()
  await page.locator('[data-plan-from-card]').click()
  await expect(page.locator('[data-plan-history=apr21_0030]')).toBeVisible()
  expect((await historyLabels.allTextContents()).includes('4月21日 · 已进入渚线或风子线 → 是')).toBeTruthy()
})
