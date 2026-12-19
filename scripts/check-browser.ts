import { STEAM_ACHIEVEMENTS } from '../web/src/steam-achievements.ts'
import { AFTER_STORY_CLEAR_FLAGS } from '../web/src/save.ts'
import { syntheticGlobal } from './save-fixture.ts'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { chromium } from 'playwright-chromium'
import type { Browser } from 'playwright-chromium'
import { createPathPlanner } from '../web/src/path-planner.ts'
import { generatePlanner } from './generate-planner.ts'
import { checkPwaBrowser } from './check-pwa-browser.ts'
import { startLocalWorker } from './local-worker.ts'
import type { LocalWorker } from './local-worker.ts'

function nodeIndex(locale: string): Record<string, { sectionId: string; text: string }> {
  return JSON.parse(readFileSync(new URL('../data/locales/' + locale + '/node-index.json', import.meta.url), 'utf8'))
}

async function exportNode(url: string, path: string, nodeId: string): Promise<string> {
  const response = await fetch(url + path)
  assert.equal(response.status, 200, path)
  const markdown = await response.text()
  const from = markdown.indexOf('\n`' + nodeId + '` · ')
  assert.ok(from >= 0, path + ' includes ' + nodeId)
  const end = markdown.indexOf('\n## ', from)
  return markdown.slice(from, end === -1 ? undefined : end)
    .replace(/\\([\\`*_[\]~|#!])/g, '$1')
    .replaceAll('&lt;', '<').replaceAll('&gt;', '>').replaceAll('&amp;', '&')
}

function assertWordingInOrder(markdown: string, phrases: string[]) {
  let from = 0
  for (const phrase of phrases) {
    const at = markdown.indexOf(phrase, from)
    assert.ok(at >= 0, 'Expected Markdown wording in guide order: ' + phrase)
    from = at + phrase.length
  }
}

async function checkLocalizedNotes(browser: Browser, url: string) {
  const page = await browser.newPage({ reducedMotion: 'reduce' })
  try {
    const drawer = page.locator('.drawer')
    await page.goto(url + '/ja/guide/fuuko?node=fuuko_0190')
    await drawer.getByText('いたずらをやめる', { exact: false }).first().waitFor()
    assert.doesNotMatch(await drawer.innerText(), /略去/)

    await page.goto(url + '/ja/guide/public/apr-15')
    await page.locator('.chapter-reading summary').click()
    const note = page.locator('.chapter-reading #apr15_0290')
    assert.match(await note.textContent() ?? '', /4月17日の寮の廊下で美佐枝に会うと4月18日の寮の廊下で美佐枝に会う/)

    await page.goto(url + '/ja/guide/nagisa?node=nagisa_1020')
    await drawer.getByText('4月29日：古河パンの前で公子に会ったか').first().waitFor()
    assert.equal((await drawer.innerText()).match(/4月29日/g)?.length, 1)

    await page.goto(url + '/zh/guide/fuuko?node=fuuko_0230')
    await drawer.getByText('就算想还，也已经没了啊…。').waitFor()
    assert.match(await drawer.innerText(), /4月22日.*带回去.*表示已经送人/)

    await page.locator('.spoiler-btn').click()
    for (const lang of ['zh', 'en', 'ja']) {
      const index = nodeIndex(lang)
      const quote = (id: string) => lang === 'en' ? '“' + index[id].text + '”' : '「' + index[id].text + '」'
      for (const [ending, menu, choice] of [
        ['fuuko_1860', 'fuuko_1450', 'fuuko_1480'],
        ['fuuko_1870', 'fuuko_1460', 'fuuko_1490'],
      ] as const) {
        await page.goto(url + '/' + lang + '/guide/fuuko?node=' + ending)
        await drawer.getByText(quote(menu)).filter({ hasText: quote(choice) }).waitFor()
      }
    }

    await page.goto(url + '/en/guide/fuuko?node=fuuko_1600')
    await drawer.getByText(/must already have chosen/).waitFor()
    assert.match(await drawer.textContent() ?? '', /If you chose Embrace her, you must already have chosen/)
  } finally {
    await page.close()
  }
}

async function checkSteamAchievements(browser: Browser, url: string) {
  for (const [prefix, lang, hidden] of [
    ['zh', 'zh-CN', '隐藏成就'], ['en', 'en', 'Hidden Achievement'], ['ja', 'ja', '隠し実績'],
  ] as const) {
    const page = await browser.newPage({ viewport: { width: 1440, height: 960 }, reducedMotion: 'reduce' })
    const screens = process.env.CLANNAD_ACHIEVEMENT_SCREENSHOTS
    const capture = async (name: string) => {
      if (prefix === 'zh' && screens) {
        await page.evaluate(() => document.fonts.ready.then(() => true))
        await page.screenshot({ path: path.join(screens, name + '.png'), animations: 'disabled' })
      }
    }
    const row = (id: string) => page.locator('[data-pick-target="' + id + '"]')
    const picker = page.locator('[data-target-picker=achievement]')
    const rows = picker.locator('[data-pick-target]')
    const search = page.locator('[data-plan-target]')
    const change = page.locator('[data-change-target]')
    const toggle = page.locator('[data-plan-completion]')
    const summary = page.locator('[data-achievement-summary]')
    const jet = STEAM_ACHIEVEMENTS[20]
    const shield = page.locator('.spoiler-btn')
    const homeRequests: string[] = []
    page.on('request', request => {
      if (/guide-planner-data|companion-panel-/.test(request.url())) homeRequests.push(request.url())
    })
    await page.addInitScript(() => {
      if (!localStorage.getItem('clannad:progress')) localStorage.setItem('clannad:progress', '["clear:2"]')
    })
    await page.goto(url + '/' + prefix + '/guide/public/apr-16')
    await page.locator('.node').first().waitFor()
    await page.locator('.companion-btn').click()
    await page.locator('[data-category=achievement]').click()
    await picker.waitFor()
    assert.equal(await rows.count(), 22)
    assert.ok((await row('ACH_FUKO').innerText()).includes(STEAM_ACHIEVEMENTS[3][lang].title))
    assert.ok((await picker.innerText()).includes('1/22'))
    await capture('picker-desktop-shield-on')
    await capture('picker-desktop')
    for (const secret of [jet.id, jet[lang].title, jet[lang].description, STEAM_ACHIEVEMENTS[5][lang].title, nodeIndex(prefix).apr22_0870.text]) {
      await search.fill(secret)
      assert.equal(await rows.count(), 0, secret)
    }
    await search.fill(hidden)
    assert.equal(await rows.count(), 19)
    assert.equal(await rows.first().locator('strong').innerText(), hidden + ' #1')
    assert.equal(await rows.last().locator('strong').innerText(), hidden + ' #20')
    await search.clear()
    await page.locator('[data-plan-filter=incomplete]').click()
    assert.equal(await rows.count(), 21)
    assert.equal(await row('ACH_FUKO').count(), 0)
    await page.locator('[data-plan-filter=all]').click()
    await row('ACH_SCENARIO_CLEAR').click()
    assert.ok((await page.locator('[data-active-target]').innerText()).includes('1/21'))
    assert.equal(await row(jet.id).locator('strong').innerText(), hidden + ' #19')
    await capture('clannad-meta-desktop')
    await row('ACH_PROLOGUE').click()
    await capture('prologue-desktop')
    await toggle.click()
    assert.equal(await toggle.getAttribute('aria-pressed'), 'true')
    await change.click()
    await row('ACH_SCENARIO_CLEAR').click()
    assert.ok((await page.locator('[data-active-target]').innerText()).includes('2/21'))
    assert.equal(await row('ACH_PROLOGUE').count(), 0)
    await row(jet.id).click()
    assert.ok((await summary.innerText()).includes(hidden + ' #19'))
    assert.ok(!(await summary.innerText()).includes(jet[lang].title))
    await toggle.click()
    assert.ok((await summary.innerText()).includes(jet[lang].title))
    await change.click()
    assert.equal(await row(jet.id).locator('strong').innerText(), jet[lang].title)
    assert.equal(await rows.last().locator('strong').innerText(), hidden + ' #20')
    await row(jet.id).click()
    await toggle.click()
    await change.click()
    await shield.click()
    for (const a of STEAM_ACHIEVEMENTS) {
      const text = await row(a.id).innerText()
      assert.ok(text.includes(a[lang].title) && text.includes(a[lang].description), a.id)
    }
    await capture('picker-desktop-shield-off')
    await row('ACH_GAMEBOOK').click()
    const steps = page.locator('[data-plan-step] [data-plan-node]')
    await steps.last().waitFor()
    assert.ok((await summary.innerText()).includes(nodeIndex(prefix).apr20_0780.text))
    assert.deepEqual(await steps.evaluateAll(links => links.slice(-3).map(link => link.getAttribute('data-plan-node'))),
      ['apr20_0620', 'apr20_0730', 'apr20_0770'])
    await change.click()
    await row('ACH_ALL_LIGHTS').click()
    assert.equal(await page.locator('[data-active-target] [role=progressbar]').getAttribute('aria-valuemax'), '13')
    const orbs = page.locator('[data-plan-pivot]')
    assert.ok(await orbs.count() > 0 && await orbs.count() <= 3)
    await toggle.click()
    assert.equal(await orbs.count(), 0)
    await toggle.click()
    await change.click()
    for (const query of [jet.id, jet[lang].title, jet[lang].description]) {
      await search.fill(query)
      assert.equal(await rows.count(), 1)
    }
    await row(jet.id).click()
    await page.locator('.node[data-node=apr16_0210][data-planner-node=critical]').waitFor()
    const check = page.locator('[data-plan-step] input').first()
    await check.check()
    assert.ok(await check.isChecked())
    assert.ok((await page.locator('.planner-target-pill').innerText()).includes(jet[lang].title))
    await capture('jet-saito-desktop')
    await shield.click()
    homeRequests.length = 0
    await page.goto(url + '/' + prefix + '/')
    assert.ok((await page.locator('.home-continue-link').innerText()).includes(hidden + ' #19'))
    assert.deepEqual(homeRequests, [])
    await page.locator('.home-continue-link').click()
    await change.click()
    await page.setViewportSize({ width: 375, height: 812 })
    await picker.waitFor()
    assert.equal(await page.locator('[data-category]').count(), 4)
    assert.ok(await page.locator('.planner-panel').evaluate(el => el.scrollWidth <= el.clientWidth &&
      document.documentElement.scrollWidth <= innerWidth &&
      [...el.querySelectorAll('[data-category]')].every(button => button.scrollWidth <= button.clientWidth)))
    await page.locator('.companion-panel [role=tablist]').evaluate(el =>
      el.parentElement!.scrollIntoView({ block: 'start' }))
    assert.ok(await page.locator('[data-category=ending]').evaluate(el =>
      el.getBoundingClientRect().top >= document.querySelector('.companion-panel [role=tablist]')!.getBoundingClientRect().bottom))
    await capture('picker-mobile-375')
    await page.close()
  }
}

async function checkRecovery(browser: Browser, url: string) {
  for (const [lang, label] of [
    ['en', 'Didn’t encounter this choice'], ['zh', '当时没遇到这个选项'], ['ja', 'この選択肢は出なかった'],
  ]) {
    const page = await browser.newPage({ viewport: { width: 1440, height: 900 }, reducedMotion: 'reduce' })
    await page.goto(url + '/' + lang + '/guide/public/apr-18?node=apr18_0790')
    await page.locator('.node-main').first().waitFor()
    await page.locator('.companion-btn').click()
    const panel = page.locator('.companion-panel')
    await panel.locator('[data-pick-target=kotomi_0950]').click()
    await panel.locator('[data-plan-from-card]').click()
    const lunch = panel.locator('[data-plan-history=apr18_0520]')
    assert.equal(await lunch.locator('option[value=skip]').innerText(), label)
    assert.equal(await panel.locator('[data-plan-history=apr15_0290] option[value=skip]').count(), 0)
    await lunch.selectOption('skip')
    assert.equal(await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:plannerHistory')!).current.apr18_0520), null)
    for (const [key, value] of Object.entries({
      apr15_0290: 'apr15_0310', apr18_0670: 'apr18_0680', apr16_0410: 'apr16_0430',
      apr18_0550: 'skip', apr18_0460: 'apr18_0470', apr17_0260: 'apr17_0270',
    })) await panel.locator('[data-plan-history=' + key + ']').selectOption(value)
    await panel.locator('[data-plan-status=conditional] [data-plan-step]').first().waitFor()
    await page.close()
  }

  const page = await browser.newPage({ viewport: { width: 1440, height: 900 }, reducedMotion: 'reduce' })
  const panel = page.locator('.companion-panel')
  const rewind = panel.locator('[data-plan-rewind]')
  await page.goto(url + '/zh/guide/public/apr-18?node=apr18_0290')
  await page.locator('.node-main').first().waitFor()
  await page.locator('.companion-btn').click()
  await panel.locator('[data-pick-target=kotomi_0950]').click()
  await panel.locator('[data-plan-from-card]').click()
  const book = panel.locator('[data-plan-history=apr17_0260]')
  assert.equal(await book.locator('option[value=skip]').innerText(), '当时没遇到这个选项')
  assert.equal(await panel.locator('[data-plan-history=apr15_0290] option[value=skip]').count(), 0)
  await panel.locator('[data-plan-history=apr17_0230]').selectOption('skip')
  await rewind.locator('[data-plan-node=apr17_0240]').waitFor()
  assert.equal(await book.count(), 0)
  assert.equal(await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:plannerHistory')!).current.apr17_0230), null)
  await panel.locator('[data-plan-from-title]').click()
  await page.evaluate(flags => {
    localStorage.setItem('clannad:progress', JSON.stringify(flags.map(flag => 'clear:' + flag)))
    localStorage.setItem('clannad:plannerTarget', JSON.stringify('after_story_0970'))
  }, AFTER_STORY_CLEAR_FLAGS)
  await page.goto(url + '/zh/guide/after-story?node=after_story_0430')
  await page.locator('.node-main').first().waitFor()
  await page.locator('.companion-btn').click()
  const help = panel.locator('[data-plan-history=apr20_0210]')
  await help.selectOption('apr20_0230')
  assert.match(await rewind.innerText(), /4月20日 帮忙/)
  assert.match(await panel.innerText(), /重新通关渚线/)
  await rewind.locator('[data-plan-node=apr20_0220]').click()
  await page.waitForURL('**/public/apr-20?node=apr20_0220')
  await page.close()
}

async function checkSavePoints(browser: Browser, url: string) {
  const page = await browser.newPage({ viewport: { width: 1440, height: 900 }, reducedMotion: 'reduce' })
  const toggle = page.locator('.save-hints-btn')
  const markers = page.locator('.nav [data-save-count]')
  const pill = page.locator('[data-node="apr16_0410"] .node-actions .save-point-pill')
  const card = page.locator('[data-save-point]')
  const storage = () => page.evaluate(() => localStorage.getItem('clannad:saveHints'))
  await page.goto(url + '/zh/guide/public/apr-16?node=apr16_0410')
  await page.locator('.node-main').first().waitFor()
  assert.equal(await toggle.getAttribute('aria-pressed'), 'false')
  assert.equal(await markers.count() + await pill.count() + await card.count(), 0)
  await toggle.click()
  assert.equal(await pill.innerText(), '存档点')
  assert.equal(await storage(), 'true')
  assert.ok(await markers.filter({ visible: true }).count() > 0)
  assert.equal(await page.locator('.nav [aria-current=page] [data-save-count]').getAttribute('data-save-count'), '1')
  assert.equal(await card.getAttribute('data-save-point'), 'cross-route')
  assert.match(await card.innerText(), /古河渚 \/ 幸村俊夫/)
  assert.equal(await card.getByRole('button', { name: '伊吹风子' }).count(), 1)
  assert.match(await card.innerText(), /智代 64 连击/)
  assert.doesNotMatch(await card.innerText(), /坂上智代\s*[(（]幸村的光玉/)
  await toggle.click()
  await pill.waitFor({ state: 'detached' })
  assert.equal(await markers.count() + await card.count(), 0)
  assert.equal(await storage(), 'false')
  await toggle.click()
  await page.goto(url + '/zh/guide/public/apr-18?node=apr18_0290')
  const combo = card.getByRole('button', { name: '智代 64 连击' })
  assert.match(await combo.locator('..').innerText(), /幸村的光玉/)
  for (const summary of await card.locator('[data-save-prior] summary').all()) await summary.click()
  assert.match(await card.innerText(), /4月17日 打个招呼试试/)
  assert.match(await card.innerText(), /4月17日 跟着她走/)
  await page.goto(url + '/zh/guide/public/apr-21?node=apr21_0080')
  assert.match(await combo.locator('..').locator('[data-save-outcome]').innerText(), /4月18日 去睡一会儿 \/ 4月19日 去资料室/)
  for (const menu of ['apr18_0580', 'apr24_0380']) {
    await page.goto(url + '/zh/guide/public/apr-' + menu.slice(3, 5) + '?node=' + menu)
    const yukine = card.getByRole('button', { name: '宫泽有纪宁' }).locator('..')
    assert.doesNotMatch(await yukine.innerText(), /4月15日 很在意/)
  }
  await page.goto(url + '/zh/guide/public/apr-24?node=apr24_0780')
  const hug = card.getByText('抱住她', { exact: true }).locator('..')
  assert.doesNotMatch(await hug.getByRole('button', { name: '古河渚 / 幸村俊夫' }).locator('..').innerText(), /不接电话/)
  assert.match(await hug.getByRole('button', { name: '伊吹风子' }).locator('..').innerText(), /4月23日 叫住她 \/ 4月24日 叫住她/)
  const stay = card.getByText('保持这样', { exact: true }).locator('..')
  assert.doesNotMatch(await stay.getByRole('button', { name: '伊吹风子' }).locator('..').innerText(), /4月23日 叫住她/)
  await page.goto(url + '/zh/guide/public/apr-22?node=apr22_0600')
  const earlier = card.locator('[data-save-prior] details')
  const more = earlier.locator('summary')
  assert.match(await card.locator('[data-save-outcome]').innerText(), /4月20日 帮忙/)
  assert.match(await more.innerText(), /^\+3/)
  assert.doesNotMatch(await card.innerText(), /看看他住哪送过去/)
  await more.click()
  assert.match(await card.innerText(), /4月21日 看看他住哪送过去/)
  assert.doesNotMatch(await card.innerText(), /很烦人/)
  await more.press('Enter')
  assert.doesNotMatch(await card.innerText(), /看看他住哪送过去/)
  await page.goto(url + '/zh/guide/nagisa?node=nagisa_1630')
  assert.match(await card.getByRole('button', { name: '幸村的光玉' }).locator('..').innerText(), /4月28日 想想办法/)
  await page.goto(url + '/zh/guide/fuuko?node=fuuko_1450')
  for (const ending of ['风子 True Ending', '风子 Good Ending 1']) {
    const row = await card.getByRole('button', { name: ending }).locator('..').innerText()
    assert.match(row, /4月23日 叫住她/)
    assert.match(row, /5月11日 接替他背/)
  }
  await page.goto(url + '/zh/guide/fujibayashi?node=fujibayashi_0200')
  assert.equal(await card.getAttribute('data-save-point'), 'in-route')
  assert.match(await card.innerText(), /椋 Good Ending/)
  assert.match(await card.innerText(), /杏的光玉/)
  assert.match(await card.locator('[data-save-follow-up]').innerText(), /后续关键选项/)
  await page.goto(url + '/zh/guide/after-story?node=after_story_0430')
  const akio = card.getByRole('button', { name: '秋生 Good Ending' })
  assert.match(await akio.locator('..').locator('[data-save-requires]').innerText(), /光玉 ≥ 11/)
  assert.doesNotMatch(await card.innerText(), /汐|直幸/)
  const yoshino = card.getByRole('button', { name: '芳野的光玉' })
  assert.match(await yoshino.locator('..').innerText(), /4月20日 帮忙/)
  await page.evaluate(() => localStorage.setItem('clannad:plannerHistory', JSON.stringify({ school: { apr20_0210: 'apr20_0230' } })))
  await page.reload()
  await akio.waitFor()
  assert.equal(await yoshino.count(), 0)
  await page.evaluate(() => localStorage.removeItem('clannad:plannerHistory'))
  for (const lang of ['zh', 'en', 'ja']) {
    await page.goto(url + '/' + lang + '/guide/after-story?node=after_story_1680')
    assert.match(await card.innerText(), /隐藏结局|Hidden Ending|隠しエンド/)
    assert.match(await card.innerText(), /= 13/)
    assert.equal(await card.getByRole('button').count(), 2)
    assert.doesNotMatch(await card.innerText(), /汐|Ushio/)
    await page.locator('.spoiler-btn').click()
    assert.match(await card.innerText(), /汐|Ushio/)
    assert.doesNotMatch(await card.innerText(), /直幸|風子|公子|Naoyuki|Fuko|Kouko|风子/)
    await page.locator('.spoiler-btn').click()
    for (const width of [320, 375]) {
      await page.setViewportSize({ width, height: 740 })
      assert.ok(await page.locator('.mast').evaluate(el => el.scrollWidth <= el.clientWidth &&
        [...el.children].every(button => button.getBoundingClientRect().right <= innerWidth)), lang + ' ' + width)
    }
    await page.setViewportSize({ width: 1440, height: 900 })
  }
  await page.goto(url + '/zh/guide/public/apr-18')
  await page.locator('.companion-btn').click()
  await page.locator('[data-pick-target="kotomi_0950"]').click()
  await page.locator('[data-plan-step] [data-plan-node="apr18_0300"]').waitFor()
  assert.equal(await page.locator('[data-save-here="apr18_0290"]').count(), 0)
  await page.locator('[data-change-target]').click()
  await page.locator('[data-category=event]').click()
  await page.locator('[data-pick-target="tomoyo_0520"]').click()
  await page.locator('[data-companion-tab=progress]').click()
  await page.locator('summary').filter({ hasText: '学园篇通关' }).click()
  await page.locator('[data-plan-clear="15"]').check()
  await page.locator('[data-companion-tab=plan]').click()
  await page.locator('[data-plan-step] [data-plan-node="apr18_0310"]').waitFor()
  assert.equal(await page.locator('[data-save-here="apr18_0290"]').count(), 0)
  await page.locator('[data-change-target]').click()
  await page.locator('[data-category=ending]').click()
  await page.goto(url + '/zh/guide/public/apr-24')
  await page.locator('.companion-btn').click()
  await page.locator('[data-pick-target="fuuko_1700"]').click()
  const hint = page.locator('[data-save-here="apr24_0780"]')
  assert.match(await hint.innerText(), /建议在此存档/)
  assert.match(await hint.innerText(), /抱住她.*古河渚/)
  await toggle.click()
  await hint.waitFor({ state: 'detached' })
  assert.equal(await page.locator('[data-save-here]').count(), 0)
  await page.close()
}

async function checkPlayerNavigation(browser: Browser, url: string) {
  const viewport = { width: 390, height: 844 }
  for (const lang of ['zh', 'en', 'ja']) {
    const page = await browser.newPage({ viewport, reducedMotion: 'reduce' })
    await page.goto(url + '/' + lang + '/guide/intro')
    const shield = page.locator('.spoiler-btn')
    const panel = page.locator('.companion-panel')
    const warning = panel.locator('[data-save-warning]')
    for (const enabled of [true, false]) {
      if (!enabled) await shield.click()
      assert.equal(await shield.getAttribute('aria-pressed'), String(enabled))
      await page.locator('.companion-btn').click()
      await panel.locator('[data-companion-tab=progress]').click()
      await warning.waitFor()
      if (enabled) {
        assert.doesNotMatch(await panel.innerText(), /汐|Ushio|直幸|Naoyuki/)
        assert.match(await warning.innerText(), /隐藏结局|Hidden Ending|隠しエンド/)
      } else {
        assert.match(await warning.innerText(), lang === 'en' ? /Ushio/ : /汐/)
      }
      await page.keyboard.press('Escape')
      await panel.waitFor({ state: 'hidden' })
    }
    await page.close()
  }
  const page = await browser.newPage({ viewport, reducedMotion: 'reduce' })
  await page.goto(url + '/zh/guide/intro')
  await page.locator('button.search').click()
  await page.locator('input[role=combobox]').fill('智代线')
  const first = page.locator('.results [role=option]').first()
  assert.match(await first.innerText(), /坂上智代/)
  await first.click()
  await page.waitForURL(url + '/zh/guide/tomoyo')
  for (const size of [viewport, { width: 1360, height: 920 }]) {
    await page.setViewportSize(size)
    await page.locator('.zoom-fit').filter({ hasText: '适宽' }).waitFor()
    const dates = page.getByLabel('跳转到日期', { exact: true })
    await dates.selectOption({ label: '5月11日' })
    await page.waitForFunction(() => {
      const pane = document.querySelector('.viewport')!.getBoundingClientRect()
      const card = document.querySelector('[data-node=tomoyo_0480]')!.getBoundingClientRect()
      return card.top >= pane.top && card.bottom <= pane.bottom && card.left >= pane.left && card.right <= pane.right
    })
    await page.reload()
  }
  await page.goto(url + '/zh/guide/public/apr-24?node=apr24_0800')
  const drawer = page.locator('.drawer')
  assert.match(await drawer.locator('li[aria-current=true]').innerText(), /抱住她/)
  assert.match(await drawer.innerText(), /风子 True Ending/)
  await drawer.getByRole('button', { name: /朋也面对哭泣的渚/ }).click()
  await page.waitForURL('**/apr-24?node=apr24_0780')
  await page.close()
}

async function checkCompanionProgress(browser: Browser, url: string) {
  const page = await browser.newPage({ viewport: { width: 1360, height: 920 }, reducedMotion: 'reduce' })
  const panel = page.locator('.companion-panel')
  const active = panel.locator('[data-active-target]')
  const progress = panel.locator('[data-companion-tab=progress]')
  const plan = panel.locator('[data-companion-tab=plan]')
  const change = panel.locator('[data-change-target]')
  const button = (name: string | RegExp) => panel.getByRole('button', { name })
  const pick = (id: string) => panel.locator('[data-pick-target="' + id + '"]').click()
  const tick = active.locator('[data-plan-step] input').first()
  const orbs = panel.locator('.orb-count input')
  await page.goto(url + '/zh/guide/after-story?node=after_story_0010')
  await page.locator('.companion-btn').click()
  assert.equal(await panel.evaluate(el => {
    const drag = new DataTransfer()
    drag.setData('text/plain', 'text')
    return el.dispatchEvent(new DragEvent('dragover', { bubbles: true, cancelable: true, dataTransfer: drag }))
  }), true)
  const meters = panel.locator('.companion-summary').getByRole('progressbar')
  await panel.locator('[data-plan-target]').fill('公共路线')
  assert.deepEqual(await meters.evaluateAll(bars => bars.map(bar => [
    bar.getAttribute('aria-valuenow'), bar.getAttribute('aria-valuemax'),
  ])), [['0', '13'], ['0', '12']])
  assert.equal(await panel.locator('[data-pick-target]').count(), 3)
  await button(/^特殊事件/).click()
  await panel.locator('[data-plan-target]').fill('公共路线')
  assert.equal(await panel.locator('[data-pick-target]').count(), 2)
  await panel.locator('[data-plan-target]').clear()
  // The chart is in AFTER STORY, but the target is a School Life award.
  await button(/^光玉（/).click()
  await pick('tomoyo_0930')
  await panel.locator('[data-plan-status=blocked]').waitFor()
  assert.equal(await panel.locator('[data-plan-unlock]').count(), 0)
  assert.equal(await button(/我已解锁 AFTER STORY/).count(), 0)
  const prerequisite = active.getByRole('listitem')
  assert.equal(await prerequisite.count(), 1)
  assert.match(await prerequisite.innerText(), /美佐枝 Good Ending/)
  await prerequisite.locator('[data-plan-pivot=misae_0140]').click()
  await panel.locator('[data-active-target=misae_0140]').waitFor()
  await change.click()
  await page.evaluate(() => Object.defineProperty(window, 'showDirectoryPicker', { value: undefined }))
  await progress.click()
  const chooser = page.waitForEvent('filechooser')
  await button('选择存档文件夹').click()
  assert.ok(await (await chooser).element().evaluate(input => input instanceof HTMLInputElement && input.webkitdirectory))
  await orbs.fill('1')
  await plan.click()
  async function checkWishes(unlocked: boolean) {
    await button(/^特殊事件/).click()
    for (const id of ['nagisa_1330', 'nagisa_1360']) {
      await pick(id)
      if (unlocked) await tick.waitFor()
      else {
        await panel.locator('[data-plan-status=blocked]').waitFor()
        await active.locator('[data-plan-pivot=fuuko_1700]').waitFor()
        assert.equal(await tick.count(), 0)
      }
      await change.click()
    }
  }
  await checkWishes(false)
  for (const ending of ['fuuko_1860', 'fuuko_1870']) {
    for (const marked of [true, false]) {
      await button(/^结局/).click()
      await pick(ending)
      const completion = active.locator('[data-plan-completion]')
      assert.equal(await completion.getAttribute('aria-pressed'), String(!marked))
      await completion.click()
      assert.equal(await completion.getAttribute('aria-pressed'), String(marked))
      assert.equal(await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:progress')!).includes('clear:2')), marked)
      await change.click()
      await checkWishes(marked)
    }
  }
  await pick('tomoyo_0520')
  await panel.locator('[data-plan-status=blocked]').waitFor()
  await active.locator('[data-plan-pivot=nagisa_1690]').waitFor()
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
    assert.ok(combo.includes(id), id)
  }
  assert.ok(combo.includes('apr18_0560') || combo.includes('apr19_0260'))
  await change.click()
  await checkWishes(true)
  await progress.click()
  if (!await clear(2).isVisible()) await schoolSummary.click()
  await clear(2).uncheck()
  await clear(15).uncheck()
  await schoolSummary.click()
  await orbs.fill('13')
  assert.equal(await meters.first().getAttribute('aria-valuenow'), '13')
  await button(/同步标记已解锁/).waitFor()
  await panel.getByText(/当前为手动数值.*0 颗/).waitFor()
  await button('重置进度').click()
  await button('确认重置').waitFor()
  await plan.click()
  await button(/^特殊事件/).click()
  await pick('after_story_1250')
  const card = panel.locator('[data-plan-unlock]')
  await card.getByText(/学园篇通关 0\/12/).waitFor()
  assert.equal(await active.locator('li:visible').count(), 0)
  assert.equal(await card.locator('[data-plan-pivot]').count(), 12)
  assert.equal(await page.locator('.companion-active-dot').count(), 0)
  assert.equal(await card.locator('details[open]').count(), 0)
  await button(/我已解锁 AFTER STORY/).click()
  await panel.locator('[data-plan-status=reachable]').waitFor()
  await tick.waitFor()
  assert.equal(await panel.locator('[data-plan-history], [data-plan-from-card]').count(), 0)
  await page.locator('.companion-active-dot').waitFor()
  assert.equal(await active.locator('[data-plan-step]').count(), 14)
  await tick.check()
  await change.click()
  await pick('nagisa_1330')
  await change.click()
  await pick('after_story_1250')
  assert.equal(await tick.isChecked(), true)
  await panel.locator('[data-plan-completion]').click()
  await panel.locator('[data-plan-status=collected]').waitFor()
  assert.equal(await page.locator('.companion-active-dot').count(), 0)
  await button('查看重玩路线').click()
  assert.equal(await tick.isChecked(), false)
  await panel.locator('[data-plan-completion]').click()
  assert.equal(await tick.isChecked(), true)
  assert.equal(await button('收起重玩路线').count(), 0)
  await progress.click()
  assert.equal(await button('确认重置').count(), 0)
  assert.equal(await orbs.inputValue(), '13')
  assert.equal(await panel.locator('[data-orb-source]').count(), 14)
  await panel.locator('summary').filter({ hasText: 'AFTER STORY 关键里程碑' }).click()
  assert.deepEqual(await panel.locator('[data-plan-clear]:visible').evaluateAll(elements =>
    elements.map(el => el.getAttribute('data-plan-clear'))), ['32', '43'])
  const tabs = panel.locator('[role=tablist]').locator('..')
  assert.ok(await tabs.evaluate(el => el.clientWidth === el.parentElement!.parentElement!.clientWidth))
  await panel.locator('summary').filter({ hasText: '学园篇通关' }).click()
  await button('清除全部 12 项').click()
  await button(/同步标记已解锁/).click()
  assert.equal(await orbs.inputValue(), '13')
  await orbs.fill('12')
  await panel.locator('summary').filter({ hasText: '14 处光玉' }).click()
  for (const flag of [8, 11, 7, 14]) await panel.locator('[data-orb-source="' + flag + '"]').check()
  await plan.click()
  await change.click()
  await button(/^结局/).click()
  await panel.locator('[data-recommend-target=nagisa_1330]').waitFor()
  await pick('after_story_1740')
  await active.locator('[data-plan-pivot=nagisa_1330]').waitFor()
  await change.click()
  await button(/^光玉（/).click()
  await pick('after_story_1830')
  await panel.locator('[data-plan-status=blocked]').waitFor()
  assert.equal(await active.locator('li').count(), 1)
  await active.locator('[data-plan-pivot=nagisa_1330]').waitFor()
  await page.locator('.spoiler-btn').click()
  await active.getByText('风子的光玉', { exact: true }).waitFor()
  await active.locator('[data-plan-pivot=nagisa_1330]').click()
  await progress.click()
  await panel.locator('[data-plan-clear="32"]').check()
  await plan.click()
  await button('查看重玩路线').click()
  await tick.waitFor()
  await progress.click()
  const flags = new Array<number>(120).fill(0)
  flags[0] = 13
  flags[56] = 2 // Unknown carryover keeps the manual question available.
  flags[32] = 1
  await button('重置进度').click()
  for (const flag of AFTER_STORY_CLEAR_FLAGS) flags[flag] = 1
  await panel.locator('.save-import input[accept=".sav"]').setInputFiles({
    name: 'replay.sav', mimeType: 'application/octet-stream', buffer: Buffer.from(syntheticGlobal(flags)),
  })
  await panel.locator('.save-result[data-kind=global]').waitFor()
  assert.equal(await button('确认重置').count(), 0)
  await plan.click()
  await button('查看重玩路线').waitFor()
  await change.click()
  await button(/^光玉（/).click()
  await pick('after_story_0630')
  const question = panel.locator('[data-plan-history=nagisa_1780]')
  await question.waitFor()
  assert.equal(await question.locator('option[value=skip]').count(), 0)
  await question.selectOption('nagisa_1800')
  await panel.getByText(/当前记录的学园篇选择与该目标冲突/).waitFor()
  await progress.click()
  await orbs.fill('12')
  await button('按最新进度推荐下一条路线').click()
  await pick('after_story_1860')
  await active.locator('[data-answer=nagisa_1780]').waitFor()
  const optional = active.locator('[data-plan-history=apr20_0210]')
  await optional.waitFor()
  assert.doesNotMatch(await active.innerText(), /必选 ·/)
  await optional.selectOption('skip')
  await active.locator('[data-answer=apr20_0210]').waitFor()
  assert.match(await panel.locator('[data-plan-status]').getAttribute('data-plan-status') ?? '', /^(reachable|conditional)$/)
  await active.locator('[data-answer=apr20_0210]').click()
  await change.click()
  await button(/^特殊事件/).click()
  await pick('nagisa_1360')
  assert.equal(await active.locator('[data-answer]').count(), 0)
  await change.click()
  await pick('after_story_1250')
  await active.locator('[data-answer=nagisa_1780]').waitFor()
  await active.locator('[data-plan-step] [data-plan-node]').first().click()
  await page.locator('.node.focused[data-planner-node=critical]').waitFor()
  await active.locator('[data-plan-from-card]').click()
  await active.locator('[data-plan-from-title]').click()
  await active.locator('[data-answer=nagisa_1780]').waitFor()
  await page.keyboard.press('Escape')
  await panel.waitFor({ state: 'hidden' })
  assert.equal(await page.locator('.drawer:visible').count(), 0)

  await page.locator('.companion-btn').click()
  await progress.click()
  flags[0] = 12
  for (const flag of [7, 8, 10, 11, 14, 33]) flags[flag] = 1
  await panel.locator('.save-import input[accept=".sav"]').setInputFiles({
    name: 'all.sav', mimeType: 'application/octet-stream', buffer: Buffer.from(syntheticGlobal(flags)),
  })
  await panel.locator('.save-result[data-file="all.sav"]').waitFor()
  await button('按最新进度推荐下一条路线').click()
  const mismatch = panel.getByText(/已勾选全部 14 处/)
  await mismatch.waitFor()
  await panel.locator('[data-plan-target]').fill('公共路线')
  assert.equal(await mismatch.count(), 0)
  await button(/^光玉（/).click()
  assert.equal(await mismatch.count(), 0)
  await page.close()
}

async function checkChartNavigation(browser: Browser, url: string) {
  const chart = await browser.newPage({ viewport: { width: 1280, height: 720 }, reducedMotion: 'reduce' })
  await chart.goto(url + '/zh/guide/public/apr-15?node=apr15_0020')
  await chart.reload()
  await chart.locator('.drawer:focus').waitFor()
  await chart.keyboard.press('Escape')
  await chart.locator('[data-node=apr15_0020] .node-main:focus[tabindex="0"]').waitFor()
  await chart.goto(url + '/zh/guide/public/apr-24')
  await chart.locator('.lang select:enabled').waitFor({ state: 'attached' })
  await chart.locator('[data-node=apr24_0690] .node-main').focus()
  const focused = () => chart.locator('[data-node]:has(.node-main:focus)').getAttribute('data-node')
  await chart.keyboard.press('ArrowDown')
  const options = ['apr24_0700', 'apr24_0710', 'apr24_0720', 'apr24_0730']
  const start = options.indexOf((await focused())!)
  assert.ok(start >= 0, 'Down follows the prank menu edge')
  for (let i = start; i > 0; i--) await chart.keyboard.press('ArrowLeft')
  assert.equal(await focused(), options[0])
  for (const id of options.slice(1)) {
    await chart.keyboard.press('ArrowRight')
    assert.equal(await focused(), id)
  }
  await chart.keyboard.press('ArrowLeft')
  assert.equal(await focused(), options[2])
  await chart.keyboard.press('ArrowUp')
  assert.equal(await focused(), 'apr24_0690')
  await chart.setViewportSize({ width: 390, height: 844 })
  for (const section of ['public/apr-15', 'misae']) {
    await chart.goto(url + '/zh/guide/' + section)
    await chart.locator('.lang select:enabled').waitFor({ state: 'attached' })
    const visible = await chart.locator('.node[data-layer="2"]').evaluateAll(cards => cards.filter(card => {
      const bounds = card.getBoundingClientRect()
      return bounds.left >= 0 && bounds.right <= innerWidth
    }).length)
    assert.equal(visible, section === 'misae' ? 3 : 2, section)
  }
  await chart.close()
}

let worker: LocalWorker | undefined
let browser: Browser | undefined
try {
  let url: string = process.argv[2] || ''
  if (!url) {
    worker = await startLocalWorker()
    url = worker.baseUrl
  }
  console.log('Browser checks against ' + url)
  browser = await chromium.launch()
  await checkChartNavigation(browser, url)
  await checkLocalizedNotes(browser, url)
  await checkSteamAchievements(browser, url)
  const reader = await browser.newPage({ viewport: { width: 390, height: 844 }, reducedMotion: 'reduce' })
  for (const prefix of ['en', 'ja', 'zh']) {
    await reader.goto(url + '/' + prefix + '/guide/nagisa')
    await reader.locator('.chapter-reading summary').click()
    const title = reader.locator('.chapter-reading header strong')
    await title.waitFor()
    await reader.evaluate(() => document.fonts.ready)
    if (prefix === 'en') assert.match(await title.innerText(), /May 11$/)
    assert.ok(await title.evaluate(el => {
      const box = el.getBoundingClientRect()
      const close = el.parentElement!.querySelector('button')!.getBoundingClientRect()
      return el.scrollWidth <= el.clientWidth && el.scrollHeight <= el.clientHeight &&
        box.left >= 0 && box.right <= close.left && close.right <= innerWidth && box.top >= 0 && box.bottom <= innerHeight
    }), prefix)
  }
  for (const id of ['apr20_0360', 'apr20_0780']) {
    await reader.goto(url + '/en/guide/public/apr-20?node=' + id)
    await reader.locator('.drawer').getByText(/forced Escape.*Steam achievement.*The End/).waitFor()
  }
  await reader.close()
  const mobileZoom = await browser.newPage({ viewport: { width: 320, height: 568 }, reducedMotion: 'reduce' })
  await mobileZoom.goto(url + '/en/guide/public/apr-24')
  const reset = mobileZoom.getByRole('button', { name: /^\d+% — Reset zoom to 100%$/ })
  await mobileZoom.locator('.lang select:enabled').waitFor({ state: 'attached' })
  assert.equal(await reset.innerText(), '100%')
  const checkZoomBar = async () => assert.ok(await mobileZoom.locator('.zoom').evaluate(bar => {
    const bounds = bar.getBoundingClientRect()
    return bounds.left >= 0 && bounds.right <= innerWidth && bar.scrollWidth <= bar.clientWidth &&
      [...bar.querySelectorAll('button, select')].every(button => {
        const rect = button.getBoundingClientRect()
        return rect.height >= 36 && rect.width >= 36 && rect.top >= bounds.top && rect.bottom <= bounds.bottom
      })
  }), 'Mobile zoom controls fit the viewport with comfortable touch targets')
  await checkZoomBar()
  assert.equal(await mobileZoom.locator('.zoom select').count(), 0)
  const storedZoom = () => mobileZoom.evaluate(() => localStorage.getItem('clannad:zoom'))
  const manualZoom = await storedZoom()
  await mobileZoom.locator('.zoom-fit').click()
  const fitted = parseInt(await reset.innerText(), 10)
  assert.equal(await reset.getAttribute('aria-label'), fitted + '% — Reset zoom to 100%')
  assert.ok(fitted >= 35 && fitted < 100, 'Tall chapters fit at a legible scale')
  assert.equal(await storedZoom(), manualZoom)
  await mobileZoom.reload()
  await mobileZoom.locator('.lang select:enabled').waitFor({ state: 'attached' })
  assert.equal(await reset.innerText(), '100%')
  await mobileZoom.setViewportSize({ width: 1024, height: 768 })
  await mobileZoom.locator('.zoom-fit').click()
  assert.equal(await mobileZoom.locator('.viewport').evaluate(el => el.scrollWidth - el.clientWidth), 0,
    'Width-limited Fit includes both chart margins')
  await mobileZoom.setViewportSize({ width: 320, height: 568 })
  for (const lang of ['zh', 'en', 'ja']) {
    await mobileZoom.goto(url + '/' + lang + '/guide/tomoyo')
    await mobileZoom.locator('.zoom select').waitFor()
    await checkZoomBar()
  }
  await mobileZoom.close()

  await checkSavePoints(browser, url)
  await checkRecovery(browser, url)
  await checkPlayerNavigation(browser, url)
  await checkCompanionProgress(browser, url)
  const page = await browser.newPage({
    viewport: { width: 1440, height: 900 },
    reducedMotion: 'reduce',
    locale: 'en-US',
  })
  const errors: string[] = []
  const consoleErrors: string[] = []
  const externalFontRequests: string[] = []
  const searchIndexRequests: string[] = []
  page.on('pageerror', (e: Error) => errors.push(e.message))
  page.on('console', (message) => {
    if (message.type() === 'error') consoleErrors.push(message.text())
  })
  page.on('request', (request) => {
    const reqUrl = request.url()
    const searchLocale = /guide-search-(en|ja|zh)[-.]/.exec(reqUrl)?.[1]
    if (searchLocale) searchIndexRequests.push(searchLocale)
    if (/fonts\.googleapis\.com|fonts\.gstatic\.com/i.test(reqUrl)) {
      externalFontRequests.push(reqUrl)
    }
  })
  async function waitChecked(label: string): Promise<void> {
    await page.waitForFunction((text) => {
      const labels = [...document.querySelectorAll('label.check')]
      const target = labels.find((entry) => entry.textContent?.includes(text))
      return target?.querySelector('input')?.checked === true
    }, label)
  }

  // Unprefixed 404s need the default catalog on both sides of hydration.
  const missingPage = await browser.newPage()
  missingPage.on('pageerror', error => errors.push(error.message))
  assert.equal((await missingPage.goto(url + '/nonexistent-page'))?.status(), 404)
  await missingPage.locator('.site-header select:enabled').waitFor()
  assert.equal(await missingPage.locator('main [role="alert"] h1').innerText(), '找不到这个页面')
  assert.equal(await missingPage.locator('.site-shell footer').count(), 1)
  await missingPage.close()

  // The site shell renders MDX pages and switches locale without changing sections.
  await page.goto(url)
  assert.equal(new URL(page.url()).pathname, '/en/')
  await page.getByRole('heading', { name: 'CLANNAD', exact: true }).waitFor()
  assert.equal(await page.locator('.home-continue-link').count(), 0, 'No continue link before visiting a node')
  assert.equal(await page.locator('.spoiler-callout, main section').count(), 0)
  assert.doesNotMatch(await page.locator('main').innerText(), /Visual Art's \/ Key · 2004/)
  const footer = page.locator('.site-shell footer')
  const repo = 'https://github.com/KagamiChan/clannad.moe'
  assert.equal(await footer.locator('a').count(), 2)
  assert.equal(await footer.getByRole('link', { name: 'GitHub' }).getAttribute('href'), repo)
  const hash = await footer.locator('code').innerText()
  assert.match(hash, /^[a-f0-9]{7}$/i)
  assert.ok((await footer.locator('a:has(code)').getAttribute('href'))?.startsWith(repo + '/commit/' + hash))
  assert.match(await footer.locator('time').innerText(), /^\d{4}-\d\d-\d\d \d\d:\d\d UTC$/)
  const cta = page.locator('.home-actions a[href="/en/guide/intro"]')
  assert.ok(await cta.isVisible())
  assert.ok(await cta.evaluate(el => el.getBoundingClientRect().bottom <= innerHeight))
  assert.ok(await page.evaluate(() => document.documentElement.scrollHeight <= innerHeight))
  await page.locator('header').getByRole('link', { name: 'Timeline', exact: true }).click()
  await page.getByRole('heading', { level: 1, name: 'Release timeline' }).waitFor()
  async function checkTimeline() {
    assert.deepEqual(await page.locator('.release-timeline ol').evaluateAll(lists =>
      lists.map(list => list.querySelectorAll('time').length)), [33])
    const offsets = await page.locator('.release-timeline li > span').evaluateAll(dots =>
      dots.map(dot => {
        const rail = dot.closest('ol')!
        const rect = dot.getBoundingClientRect()
        return rect.left + rect.width / 2 - rail.getBoundingClientRect().left - rail.clientLeft / 2
      }))
    assert.equal(offsets.length, 33)
    assert.ok(offsets.every(offset => Math.abs(offset) <= 1), 'Timeline dots centered on rail')
  }
  await checkTimeline()
  const serial = page.locator('.release-timeline li:has(time[datetime="2004-09"])')
  assert.equal(await serial.count(), 1)
  assert.equal(await serial.locator('a[href*="clannad_doramacd"]').count(), 0)
  const filters = page.locator('.release-timeline button')
  assert.equal(await filters.count(), 5)
  const games = page.getByRole('radio', { name: 'Games', exact: true })
  await page.getByRole('radio', { name: 'All', exact: true }).press('ArrowRight')
  await page.locator('.release-timeline [role=radio]:focus[aria-checked=true]').filter({ hasText: 'Games' }).waitFor()
  assert.equal(await games.getAttribute('aria-checked'), 'true')
  assert.equal(await serial.count(), 0)
  const mobileReleases = page.locator('.release-timeline li:has([data-category="mobile"])')
  assert.deepEqual(await mobileReleases.locator('time').evaluateAll(times => times.map(time => time.getAttribute('datetime'))),
    ['2007-11-26', '2008-01-16', '2012-09-18'])
  assert.equal(await mobileReleases.locator('a').count(), 1)
  assert.match(await mobileReleases.last().innerText(), /Android/)
  await page.getByRole('radio', { name: 'Drama & Music', exact: true }).press('Enter')
  assert.equal(await page.locator('.release-timeline time').count(), 4)
  assert.equal(await page.locator('.release-timeline ol').count(), 1)
  assert.equal(await page.locator('.release-timeline [aria-checked="true"]').innerText(), 'Drama & Music')
  await filters.first().click()
  await checkTimeline()
  await setLang('ja')
  await page.getByRole('heading', { level: 1, name: '発売年表' }).waitFor()
  assert.equal(new URL(page.url()).pathname, '/ja/timeline')
  await page.locator('header').getByRole('link', { name: '購入', exact: true }).click()
  await page.getByRole('heading', { level: 1, name: 'CLANNAD の購入' }).waitFor()
  assert.equal(await page.locator('.store-edition').count(), 4)
  assert.equal(await page.locator('.edition-specs').count(), 4)
  const japaneseOrder = ['Nintendo Switch', 'PlayStation 4', 'Steam']
  assert.deepEqual(await page.locator('.store-edition h2').allInnerTexts(), [...japaneseOrder, 'Android'])
  assert.deepEqual(await page.locator('tbody td:first-child').allInnerTexts(), [...japaneseOrder, '日本語 PC 版', 'Android'])
  assert.equal(await page.locator('.site-shell footer').count(), 1)
  assert.equal(await page.locator('.chart-shell').count(), 0)
  assert.equal((await page.context().cookies()).find((cookie) => cookie.name === 'clannad:lang')?.value, 'ja')

  // Legacy chapter links honor the cookie, but a canonical chapter ignores it.
  const deepLink = '/guide/public/apr-20?node=apr20_0360'
  await page.goto(url + deepLink)
  assert.equal(page.url(), url + '/ja' + deepLink)
  assert.equal(await page.locator('html').getAttribute('lang'), 'ja')
  await page.locator('.drawer').waitFor()
  const statusBar = page.locator('.app > footer')
  assert.equal(await page.locator('footer:visible').count(), 1)
  assert.ok(await statusBar.evaluate(el => {
    const rect = el.getBoundingClientRect()
    return rect.bottom === innerHeight && rect.height >= 28 && rect.height <= 32 &&
      ['.nav', '.book', '.chart-shell', '.zoom', '.minimap', '.drawer'].every(selector =>
        document.querySelector(selector)!.getBoundingClientRect().bottom <= rect.top)
  }), 'The desktop status bar sits below the chart, controls and docked panels')
  assert.equal(await page.locator('.chart-shell .node').first().evaluate(el => getComputedStyle(el).userSelect), 'none')
  assert.notEqual(await page.locator('.drawer-title').evaluate(el => getComputedStyle(el).userSelect), 'none')
  await page.goto(url + '/en' + deepLink)
  assert.equal(await page.locator('html').getAttribute('lang'), 'en')
  await page.getByRole('heading', { name: 'April 20', exact: true }).waitFor()
  await page.getByRole('link', { name: 'CLANNAD.MOE home' }).click()
  await page.waitForURL(url + '/en/')
  await page.locator('.site-prose').waitFor()
  assert.equal(await page.locator('.app').count(), 0)

  await page.goto(url + '/zh/guide/public/apr-14')
  await page.locator('.node').first().waitFor()
  assert.equal(await page.locator('.nav button[aria-expanded]:not(.sidebar-collapse-btn)').count(), 0)
  assert.equal(await page.locator('.nav > a').count(), 12, 'Introduction and single-section routes')
  assert.equal(await page.locator('.nav a[href*="/guide/public/"]').count(), 13)
  assert.equal(await page.locator('.nav a').first().innerText(), '前言')
  assert.ok((await page.locator('.node').count()) > 0)
  assert.ok((await page.locator('.chapter h1').innerText()).length > 0)

  // A cold chapter keeps the guide mounted while its section chunks are in flight.
  {
    const cold = await browser.newPage({ viewport: { width: 1280, height: 820 }, serviceWorkers: 'block' })
    let release = () => {}
    const held = new Promise<void>(resolve => { release = resolve })
    await cold.route(/\/assets\/apr-14-.*\.js$/, async route => {
      await held
      await route.continue()
    })
    try {
      await cold.goto(url + '/en/guide/intro')
      await cold.locator('.lang select:enabled').waitFor()
      const shell = await cold.locator('.app').elementHandle()
      const target = cold.locator('.nav a[href="/en/guide/public/apr-14"]')
      await target.click()
      const status = cold.locator('.book [role=status][aria-busy=true]')
      await status.waitFor()
      assert.match(await status.innerText(), /^(Gathering Light Orbs|Making a wish|Dango lining up|Walking up the hill)…$/)
      assert.ok(await shell.evaluate(el => el.isConnected))
      assert.ok(await cold.locator('.site-header').isVisible())
      assert.ok(await target.isVisible())
      assert.equal(await target.getAttribute('aria-current'), 'page')
      const heading = cold.locator('.chapter-header h1')
      assert.ok(await heading.isVisible())
      assert.equal(await heading.innerText(), 'Prologue – April 14')
      assert.equal(await cold.locator('.book [data-slot=skeleton]').count(), 0)
      release()
      await cold.locator('[data-node=apr14_0020] .node-main').waitFor()
      await status.waitFor({ state: 'detached' })
      assert.ok(await shell.evaluate(el => el.isConnected))
    } finally {
      release()
      await cold.close()
    }
  }

  // With Save-Data enabled, only explicit actions should fetch menus and the global index.
  {
    const slow = await browser.newPage({ viewport: { width: 1440, height: 900 }, serviceWorkers: 'block' })
    await slow.addInitScript(() => Object.defineProperty(navigator, 'connection', { value: { saveData: true } }))
    let release = () => {}
    const held = new Promise<void>(resolve => { release = resolve })
    const requests: string[] = []
    await slow.route(/\/assets\/(menus|node-index)-.*\.js$/, async route => {
      requests.push(route.request().url())
      await held
      await route.continue()
    })
    try {
      await slow.goto(url + '/en/guide/intro')
      await slow.locator('.lang select:enabled').waitFor()
      await slow.locator('.nav a[href="/en/guide/public/apr-14"]').click()
      const card = slow.locator('[data-node=apr14_0020] .node-main')
      await card.waitFor()
      assert.deepEqual(requests, [])
      await card.click()
      await slow.locator('.drawer-title').waitFor()
      await slow.locator('.drawer [data-slot=skeleton]').first().waitFor()
      await slow.locator('.drawer .close').click()
      await slow.locator('.chapter-reading summary').click()
      await slow.locator('.chapter-reading[open] [data-slot=skeleton]').first().waitFor()
      release()
      await slow.locator('.chapter-reading #apr14_0020 h2').waitFor()
      await slow.locator('.chapter-reading header button').click()
      await card.click()
      await slow.locator('.game-menu.current .menu-prompt').waitFor()
    } finally {
      release()
      await slow.close()
    }
  }

  // The server HTML paints before the client entry finishes loading its
  // catalogs. Selects stay disabled in that gap so a change made before React
  // binds can never be silently reset, then become usable once hydrated.
  {
    if (!browser) throw new Error('Browser not started')
    const firstPaintContext = await browser.newContext({
      viewport: { width: 1440, height: 900 },
      reducedMotion: 'reduce',
      serviceWorkers: 'block',
    })
    const firstPaint = await firstPaintContext.newPage()
    let releaseScripts = () => {}
    const heldScripts = new Promise<void>((resolve) => {
      releaseScripts = resolve
    })
    await firstPaint.route('**/*', async (route) => {
      if (route.request().resourceType() !== 'script') {
        await route.continue()
        return
      }
      await heldScripts
      await route.continue()
    })
    await firstPaint.goto(url + '/zh/guide/public/apr-20', { waitUntil: 'commit' })
    await firstPaint.locator('.node').first().waitFor()
    assert.ok(await firstPaint.locator('.lang select').isDisabled(), 'Language waits for hydration')
    releaseScripts()
    await firstPaint.waitForFunction(() =>
      !document.querySelector<HTMLSelectElement>('.lang select')?.disabled,
    )
    assert.ok(await firstPaint.locator('.lang select').isEnabled(), 'Language activates on hydration')
    await firstPaint.locator('.lang select').selectOption('en')
    await firstPaint.locator('.chapter h1').filter({ hasText: 'April 20' }).waitFor()
    await firstPaintContext.close()
  }

  // Browser history still returns to the previous chapter.
  await page.locator('.nav a').filter({ hasText: '4月21日' }).click()
  await page.locator('.chapter h1').filter({ hasText: '4月21日' }).waitFor()
  await page.goBack()
  await page.locator('.chapter h1').filter({ hasText: '4月14日' }).waitFor()

  // Hydration is active: a search performed immediately after the cards
  // appear opens a drawer without waiting for a client-side data fetch.
  const input = page.getByRole('combobox', { name: '搜索攻略' })
  assert.deepEqual(searchIndexRequests, [], 'Guide startup keeps all search indexes lazy')
  await page.locator('button.search').click()
  await input.fill('找篮球队友：新楼还是旧楼')
  const firstResult = page.getByRole('option', { name: /找篮球队友：新楼还是旧楼/ })
  await firstResult.first().locator('.cvg-event-icon').first().waitFor()
  await firstResult.first().locator('.cvg-route-icon').waitFor()
  await firstResult.first().click()
  await page.getByRole('heading', { name: '找篮球队友：新楼还是旧楼', exact: true }).waitFor()
  await page.locator('.drawer [data-note]').getByText('注释 · 寻找范围的确定', { exact: true }).waitFor()
  assert.equal(new URL(page.url()).searchParams.get('node'), 'nagisa_0300')
  assert.deepEqual(searchIndexRequests, ['zh'], 'First search loads only the active locale')
  assert.equal(await page.locator('.eventflags').count(), 2)
  const brokenIcons = await page.evaluate(async () => {
    const results = await Promise.all(
      [...document.images].map(async (img) => {
        try {
          await img.decode()
          return img.naturalWidth > 0 ? null : { src: img.src, reason: 'decoded with zero width' }
        } catch (error) {
          return { src: img.src, reason: String(error) }
        }
      }),
    )
    return results.filter((value): value is { src: string; reason: string } => value !== null)
  })
  assert.deepEqual(brokenIcons, [], 'Icon images must decode')

  // Existing progress still renders, but the detail drawer cannot edit it.
  const visitedUrl = page.url()
  assert.equal(await page.locator('.drawer input[type=checkbox]').count(), 0)
  await page.evaluate(() => localStorage.setItem('clannad:progress', JSON.stringify(['nagisa_0300', 'apr20_0360'])))
  await page.reload()
  await page.locator('.drawer-title').waitFor()
  await page.locator('[data-node=nagisa_0300].visited').waitFor()
  assert.equal(page.url(), visitedUrl)
  assert.equal(await page.locator('.drawer input[type=checkbox]').count(), 0)
  await page.locator('.drawer .close').click()
  await page.locator('.companion-btn').click()
  await page.locator('[data-companion-tab="progress"]').click()
  await page.getByLabel('当前光玉数', { exact: true }).fill('1')
  await page.locator('.drawer .close').click()

  await page.goto(url + '/zh/guide/public/apr-20')
  await page.locator('.node').first().waitFor()
  assert.equal(await page.locator('.tools > :not(.chapter-reading)').count(), 0)
  await page.getByRole('button', { name: '适宽', exact: true }).click()
  await page.screenshot({ path: path.join(os.tmpdir(), 'cvg-ssr-chart.png') })

  // Search: case-insensitive, multi-term, cap and empty state.
  await page.keyboard.press('/')
  await input.fill('true ending')
  await page.locator('.results > small').waitFor()
  assert.equal(await page.locator('.results').evaluate(el => el.tabIndex), 0)
  assert.ok((await page.locator('.results [role=option]').count()) > 0, 'Case-insensitive search')
  await input.fill('风子 升级')
  assert.ok((await page.locator('.results [role=option]').count()) > 0, 'Multi-term search')
  await input.fill('风子')
  assert.equal(await page.locator('.results [role=option]').count(), 60, 'Result list cap')
  assert.match(await page.locator('.results > small').innerText(), /显示前 60 条/)
  await input.fill('zzzz-no-match')
  await page.locator('.results .empty').waitFor()

  // An ordered multi-step path keeps every step on its openable parent.
  await input.fill('找篮球队友：新楼还是旧楼')
  await page.locator('.results [role=option]').first().click()
  await page.locator('.choice').first().waitFor()
  assert.equal(await page.locator('.drawer .choice').count(), 4)
  assert.deepEqual(await page.locator('.drawer .choices [aria-hidden]').allInnerTexts(), ['→', '→'])
  assert.equal(await page.locator('.drawer .eventflags').count(), 2)
  assert.equal(await page.locator('.drawer [title*="原版箭头"], .drawer .choice[title]').count(), 0)
  await page.locator('.drawer .close').click()
  const p56Parent = page.locator('[data-node="nagisa_0300"]')
  await p56Parent.waitFor()
  assert.equal(
    await p56Parent.locator('.node-actions button.comment').count(),
    1,
    'A multi-step path keeps its note on the parent',
  )
  assert.equal(
    await p56Parent.locator('.node-event').count(),
    1,
    'A multi-step event badge stays on the parent',
  )

  await page.goto(url + '/zh/guide/public/apr-15')
  await page.locator('[data-node="apr15_0110"]').waitFor()
  assert.ok((await page.locator('[data-node="apr15_0110"] .node-event').count()) > 0)
  assert.equal(
    await page.locator('[data-node="apr15_0120"] .node-event').count(),
    0,
    'The first step alone must not carry the path badges',
  )

  // A single-step event belongs exclusively to the child, even if the parent has other notes.
  for (const [chapter, parent, child, title, choice, note] of [
    ['apr-24', 'apr24_0780', 'apr24_0790', '朋也面对哭泣的渚', '保持这样', '若触发此选项，达成风子大师须选此项（未触发同样可行）'],
    ['apr-19', 'apr19_0120', 'apr19_0150', '快下雨的放学后', '去旧教学楼', '有纪宁有条件参与智代 64 连击'],
  ]) {
    await page.goto(url + '/zh/guide/public/' + chapter)
    const owner = page.locator(`[data-node="${parent}"]`)
    await owner.locator('.node-main').click()
    await page.getByRole('heading', { name: title, exact: true }).waitFor()
    const drawer = page.locator('.drawer')
    assert.equal(await drawer.locator('.choices, .eventflags, [title*="原版箭头"]').count(), 0)
    assert.doesNotMatch(await drawer.innerText(), /选项路径/)
    if (parent === 'apr24_0780') {
      assert.match(await drawer.innerText(), /须选保持这样或未触发此分支/)
    } else {
      assert.equal(await owner.locator('.node-actions .comment').count(), 0)
      assert.doesNotMatch(await drawer.locator('.drawer-eyebrow').innerText(), /注释/)
    }
    await drawer.locator('.close').click()
    const target = page.locator(`[data-node="${child}"]`)
    assert.ok(await target.locator('.node-event').count())
    await target.locator('.node-main').click()
    await page.getByRole('heading', { name: choice, exact: true }).waitFor()
    assert.equal(await drawer.locator('.choices, [title*="原版箭头"]').count(), 0)
    assert.equal(await drawer.locator('.eventflags').count(), 1)
    assert.ok((await drawer.locator('.eventflags').innerText()).includes(note))
    await drawer.locator('.close').click()
  }

  // The quick reference supports keyboard navigation and links to the full legend.
  await page.locator('.guide-help-btn').click()
  await page.locator('.guide-dialog').waitFor({ state: 'visible' })
  const dialog = page.locator('.guide-dialog')
  assert.notEqual(await dialog.locator('ol li').first().evaluate(el => getComputedStyle(el).userSelect), 'none')
  const tabs = dialog.getByRole('tab')
  assert.deepEqual(await tabs.allInnerTexts(), ['卡片示例', '卡片类型', '角标与标记'])
  assert.equal(await dialog.locator('details, .node.visited').count(), 0)
  assert.equal(await dialog.locator('ol li').count(), 3)
  assert.equal(await dialog.locator('.node.selection .node-event').count(), 1)
  assert.equal(await dialog.locator('.node.option').count(), 2)
  assert.equal(await dialog.locator('.node.selection .lucide-plus').count(), 0)
  assert.equal(await dialog.locator('.node.option').last().locator('.lucide-plus').count(), 1)
  const dialogHeight = await dialog.evaluate(el => el.clientHeight)
  await tabs.first().press('ArrowRight')
  await tabs.nth(1).and(dialog.locator('[aria-selected=true]:focus')).waitFor()
  assert.deepEqual(await dialog.locator('.node').evaluateAll(nodes => nodes.map(n => n.getAttribute('data-card-kind'))),
    ['date', 'selection', 'option', 'event', 'orb', 'condition', 'condition_branch', 'jump', 'quit', 'quit'])
  assert.equal(await dialog.locator('.quit .lucide-award, .quit .lucide-flag').count(), 2)
  for (const name of ['选项', '剧情事件', '光玉']) await dialog.locator('.node').getByText(name, { exact: true }).waitFor()
  assert.equal(await dialog.evaluate(el => el.clientHeight), dialogHeight)
  await page.keyboard.press('End')
  await dialog.getByText('✓ 关键选项').waitFor()
  assert.equal(await dialog.locator('span.node-source, span.node-jump, span.comment').count(), 3)
  assert.equal(await dialog.getByRole('tabpanel').locator('button').count(), 0)
  assert.equal(await dialog.locator('.event-legend li').count(), 8)
  assert.doesNotMatch(await dialog.innerText(), /已走过/)
  assert.equal(await dialog.evaluate(el => el.clientHeight), dialogHeight)
  const legend = dialog.getByRole('tabpanel')
  const keyBadge = legend.getByText('✓ 关键选项', { exact: true })
  assert.equal(await keyBadge.evaluate(el => getComputedStyle(el).backgroundColor), 'rgb(29, 106, 73)')
  assert.match(await legend.innerText(), /其他可行选项/)
  const trapCue = legend.getByText('避免', { exact: true })
  assert.equal(await trapCue.evaluate(el => getComputedStyle(el).outlineStyle), 'dashed')
  assert.equal(await trapCue.evaluate(el => getComputedStyle(el).outlineColor), 'rgb(175, 81, 99)')
  await page.keyboard.press('Home')
  await tabs.first().and(dialog.locator('[aria-selected=true]:focus')).waitFor()
  const guideShell = await page.locator('.app').elementHandle()
  await dialog.getByRole('link').click()
  await page.locator('.guide-dialog').waitFor({ state: 'hidden' })
  await page.waitForURL(url + '/zh/guide/intro')
  const intro = page.locator('.chapter-header + article.guide-intro')
  await intro.waitFor()
  assert.notEqual(await intro.locator('p').first().evaluate(el => getComputedStyle(el).userSelect), 'none')
  assert.equal(await page.locator('footer:visible').count(), 1)
  assert.ok(await statusBar.isVisible())
  assert.ok(await guideShell.evaluate(el => el.isConnected))
  assert.ok(await intro.evaluate(article => {
    const header = article.previousElementSibling!
    const top = header.getBoundingClientRect().top
    article.scrollTop = article.scrollHeight
    return article.scrollTop > 0 && header.getBoundingClientRect().top === top &&
      header.getBoundingClientRect().bottom <= article.getBoundingClientRect().top
  }), 'The introduction scrolls below the pinned chapter header')
  assert.equal(await page.locator('.nav a[aria-current=page]').innerText(), '前言')
  assert.equal(await page.locator('.event-legend svg').count(), 8)
  await setLang('en')
  await page.waitForURL(url + '/en/guide/intro')
  assert.equal(await page.locator('.guide-intro .node-met-mark').first().getAttribute('role'), 'img')
  assert.equal(await page.locator('.guide-intro span[aria-label]:not([role])').count(), 0)
  await page.locator('.companion-btn').click()
  await page.locator('.drawer .companion-panel').waitFor()
  const introHeader = await page.locator('.chapter-header').elementHandle()
  await page.locator('.guide-intro a[href="/en/guide/public/apr-14"]').click()
  await page.waitForURL(url + '/en/guide/public/apr-14')
  await page.locator('.chapter-header .chapter-reading').waitFor()
  assert.ok(await introHeader.evaluate(el => el.isConnected))

  await page.locator('.drawer').waitFor({ state: 'detached' })

  await page.goto(url + '/en/guide/nagisa')
  const viewport = page.locator('.viewport')
  assert.equal(await viewport.getAttribute('role'), 'region')
  assert.ok(await viewport.getAttribute('aria-label'))
  assert.ok(await viewport.evaluate(element => {
    const id = element.getAttribute('aria-describedby')
    return id && document.getElementById(id)?.textContent?.trim()
  }), 'The flowchart region describes keyboard navigation')
  assert.equal(await page.evaluate(() => document.documentElement.scrollHeight), await page.evaluate(() => innerHeight))
  const checkDrawer = async () => {
    await page.locator('div.drawer[role=dialog]').waitFor()
    assert.equal(await page.locator('aside[role=dialog]').count(), 0)
    assert.equal(await page.locator('header:not(article *, aside *, main *, nav *, section *)').count(), 1)
    await page.locator('.drawer .close').click()
    await page.locator('.drawer').waitFor({ state: 'detached' })
  }
  await page.locator('.companion-btn').click()
  await page.locator('.companion-panel').waitFor()
  await checkDrawer()

  const tabStops = await viewport.locator('.node button').evaluateAll(buttons => {
    const active = buttons.filter(button => button.tabIndex === 0)
    return {
      cards: new Set(active.map(button => button.closest('.node'))).size,
      count: active.length,
      skipped: buttons.filter(button => button.tabIndex === -1).length,
    }
  })
  assert.equal(tabStops.cards, 1)
  assert.ok(tabStops.count <= 4 && tabStops.skipped > 100)
  const activeCard = viewport.locator('.node-main[tabindex="0"]')
  const firstCard = await activeCard.elementHandle()
  await viewport.focus()
  await page.keyboard.press('Tab')
  assert.ok(await firstCard.evaluate(button => button === document.activeElement))
  assert.ok(await viewport.evaluate(element => {
    const hint = document.getElementById(element.getAttribute('aria-describedby')!)!
    const rect = hint.getBoundingClientRect()
    const zoom = document.querySelector('.zoom')!.getBoundingClientRect()
    return rect.width > 1 && rect.height > 1 && getComputedStyle(hint).clip === 'auto' &&
      rect.bottom <= zoom.top && document.documentElement.scrollHeight === innerHeight
  }), 'Tab reveals the keyboard hint without overlapping zoom controls or extending the page')
  await page.keyboard.press('ArrowDown')
  await viewport.locator('.node-main[tabindex="0"]:focus').waitFor()
  assert.equal(await firstCard.evaluate(button => button.tabIndex), -1)
  await page.keyboard.press('Home')
  assert.ok(await firstCard.evaluate(button => button === document.activeElement))
  await page.keyboard.press('Enter')
  await page.locator('.drawer-title').waitFor()
  await checkDrawer()

  await page.setViewportSize({ width: 600, height: 900 })
  await page.locator('.companion-btn').click()
  await page.locator('.drawer .companion-panel').waitFor()
  assert.ok(await page.locator('.zoom').isHidden())
  await activeCard.focus()
  for (const key of ['ArrowDown', 'Home', 'End']) {
    const previous = await activeCard.elementHandle()
    await page.keyboard.press(key)
    assert.equal(await previous.evaluate(button => button.tabIndex), -1, key)
    assert.ok(await viewport.evaluate(element => {
      const card = element.querySelector('.node:has(.node-main:focus)')!.getBoundingClientRect()
      const bounds = element.getBoundingClientRect()
      const sheet = document.querySelector('.drawer')!.getBoundingClientRect()
      return card.top >= bounds.top && card.bottom <= Math.min(bounds.bottom, sheet.top) &&
        document.documentElement.scrollHeight === innerHeight
    }), key + ' keeps the focused card visible above the mobile drawer')
  }
  await page.locator('.drawer .close').click()
  await page.setViewportSize({ width: 1440, height: 900 })

  // About page: credits and authentic historical logos.
  await page.goto(url + '/zh/about')
  await page.locator('.site-prose h1').waitFor()
  assert.equal(await page.locator('.app').count(), 0)
  const creditsText = await page.locator('.site-prose').innerText()
  assert.match(creditsText, /©/)
  assert.match(creditsText, /Hæleth/)
  assert.ok(!creditsText.includes('&copy;') && !creditsText.includes('&aelig;'))
  assert.match(creditsText, /http:\/\/www\.kamikey\.com/i)
  assert.equal(
    await page.locator('.site-prose a[href*="kamikey.com"], .site-prose a[href*="keyfc.net"], .site-prose a[href*="haeleth.net"]').count(),
    0,
    'Inactive 2008 domains must stay unlinked archived text',
  )
  assert.ok((await page.locator('.site-prose a[href="https://github.com/KagamiChan/clannad.moe"]').count()) > 0)
  const logos = page.locator('.site-prose img')
  assert.equal(await logos.count(), 3, 'Exactly three credit logos')
  assert.deepEqual(
    await logos.evaluateAll(images =>
      images.map(image => ({
        loaded: image instanceof HTMLImageElement && image.complete && image.naturalWidth > 0,
        alt: image.getAttribute('alt'),
        file: image.getAttribute('src')?.match(/Misc_Logo_0[123]/)?.[0] ?? null,
      })),
    ),
    [
      { loaded: true, alt: '神创工程组 / 神创主题馆', file: 'Misc_Logo_01' },
      { loaded: true, alt: 'Key Fans Club(KFC)', file: 'Misc_Logo_02' },
      { loaded: true, alt: 'Clannad中文化 / Key Fans Club(KFC)', file: 'Misc_Logo_03' },
    ],
    'All three credit logos loaded in original page0 order with expected alt text',
  )

  // Endings have no jump, while the route entry has an accessible target.
  await page.goto(url + '/zh/guide/public/apr-26')
  await page.locator('.node').first().waitFor()
  const badEnding = page.locator('[data-node="apr26_0220"]')
  assert.match(await badEnding.locator('.node-main strong').innerText(), /渚 Bad Ending/)
  assert.equal(await badEnding.locator('.node-actions .node-jump').count(), 0)
  await badEnding.locator('.node-main').click()
  await page.getByRole('heading', { name: '渚 Bad Ending' }).waitFor()
  assert.equal(await page.locator('.drawer .jump').count(), 0)
  await page.locator('.drawer .close').click()
  const nagisaEntry = page.locator('[data-node="apr26_0200"]')
  assert.equal(await nagisaEntry.locator('.node-actions button.node-jump').count(), 1)
  assert.match(
    (await nagisaEntry.locator('.node-actions button.node-jump').getAttribute('aria-label')) ?? '',
    /古河\s*渚/,
  )

  // Real viewport bounds include the navigation rail and the open detail drawer.
  for (const [chapter, width, height, ids] of [
    ['public/apr-17', 1550, 950, ['apr17_0270', 'apr17_0280']],
    ['fuuko?node=fuuko_0190', 1440, 920, ['fuuko_0190', 'fuuko_0200', 'fuuko_0210', 'fuuko_0410', 'fuuko_0420']],
  ] as const) {
    await page.setViewportSize({ width, height })
    await page.goto(url + '/zh/guide/' + chapter)
    await page.locator('.lang select:enabled').waitFor()
    const viewport = page.locator('.viewport')
    if (chapter.startsWith('public')) await viewport.evaluate(el => { el.scrollTop = 1850 })
    await page.waitForFunction(ids => {
      const bounds = document.querySelector('.viewport')!.getBoundingClientRect()
      return ids.every(id => {
        const card = document.querySelector('[data-node="' + id + '"]')!.getBoundingClientRect()
        return card.left >= bounds.left + 28 && card.right <= bounds.right &&
          card.top >= bounds.top && card.bottom <= bounds.bottom
      })
    }, ids)
  }
  await page.setViewportSize({ width: 1440, height: 900 })

  // Choice-path links keep their order and canonical labels across locale changes.
  await page.goto(url + '/zh/guide/public/apr-17?node=apr17_0450')
  const links = page.locator('.drawer a.choice')
  await links.first().waitFor()
  const targets = ['apr17_0460', 'apr17_0490', 'apr17_0530']
  for (const locale of ['zh', 'en', 'ja']) {
    if (locale !== 'zh') await setLang(locale)
    const index = nodeIndex(locale)
    const labels = targets.map(id => index[id].text)
    const markdown = await exportNode(url, '/' + locale + '/guide-markdown/public/apr-17', 'apr17_0450')
    assert.ok(markdown.replace(/\[([^\]]+)\]\(https:[^)]+\)/g, '$1').includes(labels.join(' → ')))
    assert.deepEqual(await links.allInnerTexts(), labels)
    assert.deepEqual(await links.evaluateAll(anchors =>
      anchors.map(a => new URL((a as HTMLAnchorElement).href).searchParams.get('node'))), targets)
    assert.equal((await page.locator('.drawer .choices').innerText()).replace(/\s/g, ''), labels.join('→').replace(/\s/g, ''))
  }
  await setLang('zh-CN')
  await links.nth(2).click()
  await page.getByRole('heading', { name: nodeIndex('zh')[targets[2]].text }).waitFor()
  assert.equal(new URL(page.url()).searchParams.get('node'), targets[2])

  // A cross-section direct choice token still lands on its canonical card.
  await page.goto(url + '/zh/guide/public/apr-17?node=apr17_0360')
  await page.locator('.drawer [data-note]').getByText('注释 · 与风子相遇（风子线保留版）').waitFor()
  await page.locator('.drawer .token-ref').filter({ hasText: '古河想重建演剧部' }).first().click()
  await page.getByRole('heading', { name: '古河想重建演剧部' }).waitFor()
  assert.match(page.url(), /\/zh\/guide\/public\/apr-16(\?|$)/)
  assert.equal(new URL(page.url()).searchParams.get('node'), 'apr16_0410')
  await page.locator('.drawer .close').click()

  // Both basketball blocks remain reachable without the block selector.
  await page.goto(url + '/zh/guide/nagisa')
  assert.equal(await page.locator('.tools select').count(), 0)
  assert.equal(await page.locator('.nav a[href*="/guide/public/"]').count(), 13)
  for (const entry of ['nagisa_0300', 'nagisa_1420']) {
    await page.goto(url + '/zh/guide/nagisa?node=' + entry)
    await page.locator(`[data-node="${entry}"].focused`).waitFor()
    assert.equal(new URL(page.url()).searchParams.get('node'), entry)
    await page.locator('.drawer .close').click()
  }

  // Language switching preserves the route and progress, and loads localized
  // search/menus on demand.
  async function setLang(value: string): Promise<void> {
    await page.locator('.lang select').selectOption(value)
    await page.waitForFunction(
      (next) => {
        const select = document.querySelector('.lang select')
        return select instanceof HTMLSelectElement &&
          select.value === next && !select.disabled && document.documentElement.lang === next
      },
      value,
      { timeout: 30000 },
    )
    await page.waitForTimeout(200)
  }
  await page.goto(url + '/zh/guide/public/apr-20?node=apr20_0360')
  await page.locator('.node').first().waitFor()
  await page.locator('[data-node=apr20_0360].visited').waitFor()
  await setLang('en')
  assert.equal(page.url(), url + '/en/guide/public/apr-20?node=apr20_0360')
  await page.locator('.drawer-title').waitFor()
  await page.locator('[data-node=apr20_0360].visited').waitFor()
  assert.equal(await page.locator('.drawer input[type=checkbox]').count(), 0)
  assert.match(await page.locator('.chapter h1').innerText(), /April 20/)
  await page.locator('.drawer .close').click()
  const enSearch = page.getByRole('combobox', { name: 'Search the guide' })
  const enSearchRequests = searchIndexRequests.length
  await page.locator('body').dispatchEvent('keydown', { key: 'k', ctrlKey: true, keyCode: 229 })
  assert.equal(await enSearch.count(), 0)
  await page.keyboard.press('Control+k')
  assert.equal(await enSearch.evaluate(input => input === document.activeElement), true)
  await enSearch.fill('伊吹風子 massage her nose')
  const mixedResult = page.getByRole('option', { name: /Massage her nose.*Fuko Ibuki.*April 30/ })
  await mixedResult.waitFor()
  assert.deepEqual(searchIndexRequests.slice(enSearchRequests), ['en'], 'Mixed query loads no alternate index')
  await enSearch.dispatchEvent('keydown', { key: 'Enter', isComposing: true })
  await enSearch.dispatchEvent('keydown', { key: 'Escape', isComposing: true })
  // WebKit can report the IME confirmation after compositionend.
  await enSearch.dispatchEvent('keydown', { key: 'Enter', isComposing: false, keyCode: 229 })
  await enSearch.dispatchEvent('keydown', { key: 'Escape', isComposing: false, keyCode: 229 })
  assert.equal(await enSearch.inputValue(), '伊吹風子 massage her nose')
  await enSearch.press('ArrowDown')
  assert.equal(await mixedResult.getAttribute('aria-selected'), 'true')
  await enSearch.press('Escape')
  await page.locator('.results').waitFor({ state: 'hidden' })
  assert.equal(await enSearch.inputValue(), '')
  await enSearch.fill("Nagisa's Bad Ending")
  const endings = page.locator('.results [role=option]').filter({
    has: page.locator('.result-text', { hasText: /^Nagisa’s Bad Ending$/ }),
  }).filter({ hasText: 'Common Route · April 26' })
  await endings.nth(1).waitFor()
  assert.equal(await endings.count(), 2)
  assert.equal(new Set(await endings.allInnerTexts()).size, 2)
  assert.equal(new Set(await endings.locator('.result-context').allInnerTexts()).size, 2)
  await page.getByRole('button', { name: 'Clear search' }).click()
  assert.ok(await enSearch.isVisible())
  assert.equal(await enSearch.inputValue(), '')
  await page.getByRole('button', { name: 'Close search' }).click()
  await enSearch.waitFor({ state: 'hidden' })
  await page.locator('button.search').click()
  await enSearch.fill('massage her')
  const selected = page.locator('.results [role=option][aria-selected=true]')
  await enSearch.press('ArrowDown')
  const firstMatchId = await selected.getAttribute('id')
  await enSearch.press('ArrowDown')
  assert.notEqual(await selected.getAttribute('id'), firstMatchId)
  await enSearch.press('ArrowUp')
  assert.equal(await selected.getAttribute('id'), firstMatchId)
  await enSearch.press('Escape')
  for (const [query, expected] of [
    ['Fuko', 'Fuko'],
    ['Just leave it', 'Just leave it'],
    ['Massage her nose', 'Massage her nose'],
  ]) {
    await enSearch.fill(query)
    await page.locator('.results > small').waitFor({ timeout: 30000 })
    assert.ok((await page.locator('.results [role=option]').count()) > 0, 'English search: ' + query)
    assert.match(await page.locator('.results').innerText(), new RegExp(expected))
  }
  await enSearch.fill('Fuko')
  const titles = page.locator('.results .result-text')
  assert.equal(await titles.first().innerText(), 'Fuko Ibuki')
  const rankedFirst = await titles.nth(1).innerText()
  await page.getByLabel('Sort results').selectOption('story')
  assert.equal(await titles.first().innerText(), 'Fuko Ibuki')
  assert.notEqual(await titles.nth(1).innerText(), rankedFirst)
  await page.getByLabel('Sort results').selectOption('relevance')
  await page.getByRole('button', { name: 'Group by route' }).click()
  assert.ok(await page.locator('.result-group').count() > 1)
  await page.getByLabel('Card kind').selectOption('event')
  assert.ok(await page.locator('.results [data-card-kind=event]').count() > 0)
  assert.equal(await page.locator('.results [data-card-kind]:not([data-card-kind=event])').count(), 0)
  await enSearch.press('Escape')
  await enSearch.press('Escape')
  await enSearch.waitFor({ state: 'hidden' })
  await setLang('ja')
  assert.match(await page.locator('.chapter h1').innerText(), /4月20日/)
  await page.locator('[data-node="apr20_0360"] .node-main').click()
  await page.locator('.drawer-title').waitFor()
  await page.locator('[data-node=apr20_0360].visited').waitFor()
  assert.equal(await page.locator('.drawer input[type=checkbox]').count(), 0)
  await page.locator('.drawer .close').click()
  await page.locator('button.search').click()
  const jaSearch = page.getByRole('combobox', { name: '攻略を検索' })
  for (const query of ['風子', '鼻を揉む']) {
    await jaSearch.fill(query)
    await page.locator('.results > small').waitFor({ timeout: 30000 })
    assert.ok((await page.locator('.results [role=option]').count()) > 0, 'Japanese search: ' + query)
  }
  await jaSearch.fill('はなをもむ')
  const reading = page.getByRole('option', { name: /鼻を揉む.*伊吹風子.*4月30日/ })
  await reading.waitFor()
  await jaSearch.press('ArrowDown')
  assert.equal(await reading.getAttribute('aria-selected'), 'true')
  await jaSearch.press('Enter')
  await page.waitForURL('**/ja/guide/fuuko?node=fuuko_0800')
  await page.locator('.drawer').getByText('鼻を揉む', { exact: true }).first().waitFor()
  await setLang('zh-CN')
  assert.equal(new URL(page.url()).searchParams.get('node'), 'fuuko_0800')

  // The text section is reachable and follows real chapter and node links with JavaScript disabled.
  {
    const noScript = await browser.newContext({
      javaScriptEnabled: false,
      extraHTTPHeaders: { Cookie: 'clannad:lang=ja', 'Accept-Language': 'zh-CN' },
    })
    try {
      const reader = await noScript.newPage()
      await reader.goto(url + '/en/guide/public/apr-20')
      assert.equal(await reader.locator('html').getAttribute('lang'), 'en')
      await reader.getByText('Read the chapter as text', { exact: true }).click()
      const reading = reader.locator('.chapter-reading')
      await reading.getByRole('heading', { name: 'Committed to Kotomi’s route' }).waitFor()
      const transition = reading.locator('a[href="/en/guide/kotomi#kotomi_0010"]')
      await transition.click()
      await reader.waitForURL('**/en/guide/kotomi#kotomi_0010')
      await reader.locator('.chapter-reading #kotomi_0010 h2').waitFor({ state: 'visible' })
      for (const lang of ['zh', 'en', 'ja']) {
        const index = nodeIndex(lang)
        const heading = (id: string) => reading.locator('#' + id + ' h2').textContent()
        const link = (id: string, target: string) =>
          reading.locator('#' + id + ' a[href$="#' + target + '"]').textContent()
        await reader.goto(url + '/' + lang + '/guide/public/apr-16')
        assert.notEqual(await heading('apr16_0110'), await heading('apr16_0320'))
        assert.equal(await link('apr16_0110', 'apr16_0130'), await heading('apr16_0130'))
        assert.notEqual(await heading('apr16_0130'), index.apr16_0130.text)
        await reader.goto(url + '/' + lang + '/guide/fuuko')
        for (const [option, parent] of [['fuuko_1480', 'fuuko_1450'], ['fuuko_1490', 'fuuko_1460']]) {
          assert.ok((await heading(option))?.includes(index[parent].text))
        }
        await reader.goto(url + '/' + lang + '/guide/after-story')
        for (const [answer, target, outcome] of [
          ['after_story_1380', 'after_story_1400', 'after_story_1430'],
          ['after_story_1390', 'after_story_1440', 'after_story_1500'],
        ]) assert.ok((await link(answer, target))?.includes(index[outcome].text))
        await reader.goto(url + '/' + lang + '/guide/kotomi')
        const checklist = reading.locator('#kotomi_0650 [data-group=checklist] li').first()
        for (const day of ['15', '16']) {
          const labels = await checklist.locator('a[href*="/apr-' + day + '#"]').allTextContents()
          assert.equal(labels.length, 2)
          assert.ok(labels.every(label => label.includes(day)))
        }
        await reader.goto(url + '/' + lang + '/guide/public/apr-20')
        const endings = reading.locator('li[id]:has(ul a[href$="#apr20_0370"]):has(ul a[href$="#apr20_0800"])')
        const labels = lang === 'zh' ? ['1 重来', '2 放弃'] : lang === 'ja' ? ['1 リトライ', '2 もうやめる'] : ['1 Retry', '2 Give up']
        assert.equal(await endings.count(), 11)
        for (const ending of await endings.all()) {
          const choices = ending.locator('ul li')
          assert.deepEqual((await choices.allTextContents()).map(value => value.split(' · ')[0]), labels)
          assert.deepEqual(await choices.locator('a').evaluateAll(links => links.map(link => (link as HTMLAnchorElement).hash)), ['#apr20_0370', '#apr20_0800'])
        }
        for (const [day, nodes] of [['15', ['0050']], ['21', ['0590']], ['23', ['0900', '0930']]] as const) {
          await reader.goto(url + '/' + lang + '/guide/public/apr-' + day)
          for (const node of nodes) {
            const id = 'apr' + day + '_' + node
            const distinctPrompts = day === '21' ? lang !== 'zh' : day === '23' && lang === 'en'
            assert.equal(await reading.locator('#' + id + ' > div > ol').count(), distinctPrompts ? 2 : 1, lang + ' ' + id)
          }
        }
      }
    } finally {
      await noScript.close()
    }
  }

  // A pending cross-chapter fragment must not pick up the previous chapter's query.
  await page.goto(url + '/en/guide/public/apr-20?node=apr20_0360')
  await page.locator('.lang select:enabled').waitFor()
  const chapterShell = await page.locator('.app').elementHandle()
  await page.locator('.chapter-reading summary').click()
  assert.notEqual(await page.locator('.chapter-reading #apr20_0360 h2').evaluate(el => getComputedStyle(el).userSelect), 'none')
  await page.locator('.chapter-reading a[href="/en/guide/kotomi#kotomi_0010"]').click()
  await page.waitForURL('**/en/guide/kotomi?node=kotomi_0010')
  await page.locator('.drawer').waitFor()
  assert.ok(await chapterShell.evaluate(el => el.isConnected))

  await page.goto(url + '/zh/guide/public/apr-21?node=apr21_0600')
  assert.equal(await page.locator('.drawer .jump').innerText(), '继续前往 · 美佐枝线 4月21日')
  await page.locator('.chapter-reading summary').click()
  const misaeLink = page.locator('.chapter-reading #apr21_0600 a[href="/zh/guide/misae#misae_0010"]')
  assert.equal(await misaeLink.innerText(), '美佐枝线 4月21日')

  await page.goto(url + '/zh/guide/nagisa?node=nagisa_2010')
  assert.match(await page.locator('.drawer').innerText(), /左侧「是」.*覆盖.*继承.*右侧「否」.*保留/)
  await page.goto(url + '/zh/guide/fuuko?node=fuuko_1460')
  assert.equal(await page.locator('.drawer .game-menu.current .menu-prompt').innerText(), '「那么…」')
  await page.goto(url + '/zh/guide/nagisa?node=nagisa_0300')
  const searchMenu = await page.locator('.drawer .game-menu.current').innerText()
  assert.match(searchMenu, /先去哪里呢。/)
  assert.match(searchMenu, /首次.*放弃邀请有纪宁/)
  assert.match(searchMenu, /见过美佐枝.*自问/)
  assert.match(searchMenu, /没见过美佐枝.*跳过.*走回走廊/)
  assert.match(searchMenu, /旧教学楼两处都找过后/)

  for (const [section, id, cue] of [
    ['public/apr-26', 'apr26_0100', /去问个清楚.*没兴趣.*业余棒球.*返回标题画面/],
    ['public/apr-26', 'apr26_0130', /独自一人.*不会进入风子线.*业余棒球.*返回标题画面/],
    ['public/apr-26', 'apr26_0170', /幽灵传闻.*对话.*结识风子.*剧情.*业余棒球.*返回标题画面/],
    ['gunfight', 'gunfight_0300', /芽衣.*智代.*平手.*业余棒球.*返回标题画面/],
    ['public/apr-14', 'apr14_0080', /没有角色配音.*第1项/],
    ['fuuko', 'fuuko_1180', /早苗教数学/],
  ] as const) {
    await page.goto(url + '/zh/guide/' + section + '?node=' + id)
    assert.match(await page.locator('.drawer').innerText(), cue)
    await page.locator('.chapter-reading summary').click()
    assert.match(await page.locator('.chapter-reading #' + id).innerText(), cue)
  }

  // Message 07002170 precedes the live menu. Message 07002200 jumps past it.
  for (const [lang, prompt, retry] of [
    ['zh', '还有古河…。', /Master.*回到本菜单.*改选 Lv1 或 Lv2/],
    ['en', "I suppose there's Furukawa...", /Master.*returns you to this menu.*Pick Lv1 or Lv2/],
    ['ja', '古河が居たな…。', /Master.*メニューに戻る.*Lv1 か Lv2/],
  ] as const) {
    await page.goto(url + '/' + lang + '/guide/sunohara?node=sunohara_0240')
    assert.equal(await page.locator('.drawer .game-menu.current .menu-prompt').innerText(), prompt)
    for (const [chapter, id] of [
      ['kappei', 'kappei_0120'], ['public/apr-23', 'apr23_1040'],
      ['public/apr-24', 'apr24_0700'], ['public/apr-25', 'apr25_0220'],
    ]) {
      await page.goto(url + '/' + lang + '/guide/' + chapter + '?node=' + id)
      assert.match(await page.locator('.drawer [data-note]').innerText(), retry)
      assert.doesNotMatch(await page.locator('[data-node=' + id + ']').innerText(), /MAX|Master|Lv1|Lv2/)
    }
    await page.goto(url + '/' + lang + '/guide/nagisa?node=nagisa_0790')
    const historyNote = page.locator('.drawer [data-note]')
    assert.match(await historyNote.innerText(), /未触发|not triggered|未発生/)
    const targets = await historyNote.locator('a.token-ref').evaluateAll(links =>
      links.map(link => new URL((link as HTMLAnchorElement).href).searchParams.get('node')))
    assert.deepEqual(targets, ['nagisa_0300', 'nagisa_0950', 'nagisa_0980', 'nagisa_1100'])
  }

  for (const id of ['gunfight_0200', 'gunfight_0210']) {
    await page.goto(url + '/en/guide/gunfight?node=' + id)
    await page.locator('.lang select:enabled').waitFor({ state: 'attached' })
    await page.locator('[data-node=' + id + '] .node-jump').click()
    await page.locator('[data-node=gunfight_0180].focused').waitFor()
  }

  // Exercise the same surface contract on all six node types.
  for (const [chapter, id, kind] of [
    ['misae', 'misae_0020', 'choice-menu'],
    ['misae', 'misae_0060', 'choice-menu'],
    ['public/apr-18', 'apr18_0770', 'condition'],
    ['kotomi', 'kotomi_0650', 'condition'],
    ['misae', 'misae_0040', 'choice-option'],
    ['public/apr-23', 'apr23_0250', 'choice-option'],
    ['public/apr-21', 'apr21_0560', 'condition'],
    ['public/apr-21', 'apr21_0540', 'condition-branch'],
    ['after-story', 'after_story_1860', 'ending'],
    ['public/apr-20', 'apr20_0810', 'event'],
  ]) {
    await page.goto(url + '/zh/guide/' + chapter + '?node=' + id)
    await page.locator('.node').first().waitFor()
    const panel = page.locator('.drawer')
    const pill = panel.locator('header [data-semantic-kind]')
    await pill.waitFor()
    assert.equal(await pill.getAttribute('data-semantic-kind'), kind)
    const card = page.locator('[data-node=' + id + ']')
    assert.equal(await pill.getAttribute('data-card-kind'), await card.getAttribute('data-card-kind'))
    assert.equal(await page.locator('.node :is(em, p, aside, .detail-aside, .script-note, .eventflags)').count(), 0)
    assert.deepEqual(await panel.evaluate(el => {
      const empty = [...el.querySelectorAll('[data-detail-card], section')].filter(box => !box.textContent?.trim())
      const orphan = [...el.querySelectorAll('strong, h3, h4')].filter(heading => {
        let next = heading.nextSibling
        while (next && !next.textContent?.trim()) next = next.nextSibling
        return !next
      })
      return [...empty, ...orphan].map(node => node.outerHTML)
    }), [], id)
    if (kind === 'condition-branch') assert.ok(await panel.getByRole('button', { name: /来源/ }).count() <= 1)
    if (kind === 'choice-menu') assert.equal(await panel.locator('.game-menu.current .menu-choice button').count(), 0)
    assert.doesNotMatch(await panel.locator('header').innerText(), /注释|～（三）/)
    for (const badge of await panel.locator('.node-event').all()) {
      assert.equal(await badge.innerText(), await badge.getAttribute('aria-label'))
    }
    if (id === 'misae_0020' || id === 'misae_0040') {
      const note = panel.locator('[data-note]')
      assert.equal(await note.locator('h3').first().innerText(), '注释 · 喜欢美佐枝的理由（一）～（三）')
      assert.match(await note.locator('h3 + ol').innerText(), /^美佐枝 Good Ending/)
      assert.match(await note.locator('p').last().innerText(), /朋也再次造访/)
      if (id === 'misae_0020') assert.equal(await card.locator('.comment').innerText(), '注')
    }
    if (id === 'apr18_0770') {
      const basis = panel.locator('[data-condition-basis]')
      assert.match(await basis.locator('li').last().innerText(), /进入「今后就和琴美一起吃午饭」.*进入「还是照旧和渚一起吃午饭」/)
      assert.equal(await basis.getByText('选择提示').count(), 1)
    }
    if (id === 'kotomi_0650') {
      const rows = panel.locator('[data-condition-basis] li')
      assert.equal(await rows.count(), 8)
      for (const day of ['15', '16']) {
        const links = rows.first().locator('a[href*="apr-' + day + '"]')
        assert.equal(await links.count(), 2)
        assert.ok((await links.allTextContents()).every(label => label.includes(day)))
      }
      assert.match(await rows.last().innerText(), /七项各.*总计须/)
    }
    if (id === 'misae_0060' || id === 'misae_0040') {
      const note = await panel.locator('.detail-aside').innerText()
      assert.ok(note.length > 0 && !(await card.innerText()).includes(note))
      assert.ok((await exportNode(url, '/zh/guide-markdown/misae', id)).includes(note))
    }
    if (id === 'apr23_0250') {
      // This parent retains a real caution even after its event groups move to the options.
      assert.match(await panel.innerText(), /注意事项/)
      for (const target of ['apr23_0250', 'apr23_0260']) {
        const option = page.locator('[data-node=' + target + ']')
        assert.ok(await option.evaluate(el => el.clientHeight - el.querySelector<HTMLElement>('.node-main')!.offsetHeight <= 20))
      }
    }
  }

  for (const [id, expected] of [
    ['apr22_0480', /18日，和琴美一起吃午饭\s*→\s*是/],
    ['apr23_0990', /独自雕刻的风子\s*→\s*转身离开/],
    ['apr24_0530', /芳野寻求帮手\s*→\s*帮忙/],
    ['apr17_0310', /中庭里的少女\s*→\s*还是算了/],
    ['apr18_0720', /中庭里的少女\s*→\s*还是算了/],
    ['apr18_0510', /中庭里的少女\s*→\s*还是算了/],
    ['apr24_0650', /走廊中看到风子\s*→\s*随她去吧/],
  ] as const) {
    await page.goto(url + '/zh/guide/public/apr-' + id.slice(3, 5) + '?node=' + id)
    const text = await page.locator('.drawer [data-skip-cause]').innerText()
    assert.match(text, expected)
    if (id === 'apr24_0530') assert.doesNotMatch(text, /拒绝/)
    if (id === 'apr24_0650') {
      assert.match(text, /继续等待/)
      const earlier = page.locator('[data-skip-cause] li').filter({ has: page.locator('a[href$="node=apr22_0640"]') })
      assert.match(await earlier.innerText(), /4月22日/)
    }
  }
  const skipHeadings = { zh: '未触发原因', en: 'Why this can be skipped', ja: '未発生となる条件' }
  const directLead = '未触发来源场景也会得到相同结果。'
  for (const [lang, chapter, id, entrance, lead] of [
    ['zh', 'public/apr-21', 'apr21_0550', 'apr20_0250', directLead],
    ['zh', 'after-story', 'after_story_1170', 'after_story_0810', '仅在来源场景未触发时进入此分支。'],
    ['zh', 'public/apr-24', 'apr24_0190', 'apr23_0880', directLead],
    ['zh', 'public/apr-18', 'apr18_0780', 'apr18_0470', '未触发来源场景时也可能进入此分支。'],
    ['en', 'public/apr-18', 'apr18_0780', 'apr18_0470', 'Skipping the source scene can also lead to this branch.'],
    ['ja', 'public/apr-18', 'apr18_0780', 'apr18_0470', '参照先の場面が発生しなかった場合にも、この分岐に進むことがあります。'],
  ] as const) {
    await page.goto(url + '/' + lang + '/guide/' + chapter + '?node=' + id)
    const cause = page.locator('.drawer [data-skip-cause]')
    assert.equal(await cause.locator('h3').innerText(), skipHeadings[lang])
    assert.equal(await cause.locator('p').first().innerText(), lead)
    assert.equal(await page.locator('.spoiler-btn').getAttribute('aria-pressed'), 'true')
    assert.doesNotMatch(await cause.innerText(), /汐|直幸|Ushio|Naoyuki/)
    assert.equal(await cause.locator('li a.token-ref').count(), 2)
    if (lang === 'zh' && id === 'apr18_0780') assert.match(await page.locator('.drawer').innerText(), /今后和谁一起吃午饭/)
    await cause.locator('a[href$="node=' + entrance + '"]').click()
    await page.waitForURL('**?node=' + entrance)
    await page.locator('[data-node="' + entrance + '"].focused').waitFor()
    if (id === 'apr21_0550') {
      await page.goto(url + '/zh/guide/public/apr-21?node=apr21_0530')
      await page.locator('[data-condition-basis]').waitFor()
      assert.equal(await cause.count(), 0)
    }
  }

  // Qualify automatic outcomes while keeping the link on the branch itself.
  await page.goto(url + '/zh/guide/after-story?node=after_story_0560')
  await page.locator('.drawer').getByRole('button', { name: /尚未获得秋生的光玉 → 是/ }).click()
  await page.locator('[data-node="after_story_0542"].focused').waitFor()

  // Live menus keep their cue and outcomes. Local options are already on the chart.
  await page.goto(url + '/zh/guide/public/apr-18?node=apr18_0520')
  const detail = page.locator('.drawer')
  await detail.locator('.game-menu.current .menu-choice').first().waitFor()
  assert.equal(await detail.locator('header [data-card-kind]').innerText(), '游戏内选择')
  assert.equal(await detail.locator('.menu-choice button').count(), 0)
  for (const id of ['apr21_0530', 'apr21_0560']) {
    await page.goto(url + '/zh/guide/public/apr-21?node=' + id)
    const basis = detail.locator('[data-condition-basis]')
    assert.equal(await basis.locator('h3').first().innerText(), '判定依据')
    assert.ok(await basis.locator('button, li').count() > 0)
  }
  await page.goto(url + '/zh/guide/public/apr-21?node=apr21_0540')
  await page.locator('.node').first().waitFor()
  const back = detail.getByRole('button', { name: '后退', exact: true })
  const forward = detail.getByRole('button', { name: '前进', exact: true })
  assert.ok(await back.isDisabled() && await forward.isDisabled())
  const source = detail.getByRole('button', { name: /来源选项/ })
  assert.equal(await source.count(), 1)
  assert.match(await source.innerText(), /询问是否能再来这里/)
  await source.click()
  await page.waitForURL('**/public/apr-20?node=apr20_0290')
  await detail.locator('[data-semantic-kind="choice-option"]').waitFor()
  assert.ok(await forward.isDisabled())
  await back.click()
  await page.waitForURL('**/public/apr-21?node=apr21_0540')
  await source.waitFor()
  assert.ok(await back.isDisabled())
  await forward.click()
  await page.waitForURL('**/public/apr-20?node=apr20_0290')
  await detail.locator('[data-semantic-kind="choice-option"]').waitFor()
  await back.click()
  await detail.getByRole('button', { name: /所属条件/ }).click()
  await page.waitForURL(/node=apr21_0530/)
  await detail.locator('[data-condition-basis]').waitFor()
  assert.ok(await forward.isDisabled())
  await back.click()
  await source.waitFor()

  await page.goto(url + '/zh/guide/public/apr-14?node=apr14_0020')
  await page.locator('.game-menu.current .menu-prompt').waitFor()
  for (const id of ['apr14_0060', 'apr14_0070']) {
    assert.equal(await page.locator('[data-node=' + id + ']').getAttribute('data-card-kind'), 'condition_branch')
  }
  const currentChoices = page.locator('.game-menu.current .menu-actions button')
  assert.equal(await currentChoices.count(), 0)
  await page.locator('[data-node=apr14_0030] .node-main').click()
  await page.waitForURL(/node=apr14_0030/)

  await page.goto(url + '/zh/guide/public/apr-15?node=apr15_0050')
  await page.locator('.menu-block.current').first().waitFor()
  assert.equal(await page.locator('.menu-block.current').count(), 1)
  assert.equal(await page.locator('.menu-alternative').count(), 0)
  await page.goto(url + '/zh/guide/public/apr-15?node=apr15_0060')
  await page.locator('.drawer ol').first().waitFor()
  assert.equal(await page.locator('.drawer ol').count(), 1)

  await page.goto(url + '/zh/guide/public/apr-25?node=apr25_0050')
  await page.locator('.drawer:focus').waitFor()
  await page.locator('.game-menu.historical summary').click()
  await page.locator('.game-menu.historical .menu-actions button').first().click()
  await page.waitForURL(/node=apr25_0060/)
  await page.locator('.drawer:focus').waitFor()
  await page.keyboard.press('Escape')
  await page.locator('.drawer').waitFor({ state: 'detached' })
  assert.ok(await page.locator('[data-node=apr25_0060] .node-main').evaluate(button => button === document.activeElement),
    'Escape restores focus to the current card after navigating inside the drawer')

  await page.goto(url + '/en/guide/public/apr-20')
  await page.locator('.lang select:enabled').waitFor({ state: 'attached' })
  await page.locator('[data-node=apr20_0410] .node-main').click()
  await page.waitForURL(/node=apr20_0410/)
  await page.locator('.drawer .replay').waitFor()
  await page.locator('.drawer [aria-busy="true"]').waitFor({ state: 'detached' })
  assert.match(await page.locator('.drawer .replay').innerText(), /^1 Retry · Waiting for Yukino at the gate$/)
  assert.match(await page.locator('.drawer .continue').innerText(), /^2 Give up · Continue to.*April 21/)
  await page.locator('.drawer .continue').click()
  await page.waitForURL(/node=apr20_0800/)

  // Return actions must not flash generic labels while the menu chunk is pending.
  {
    const slow = await browser.newPage({ serviceWorkers: 'block' })
    await slow.addInitScript(() => Object.defineProperty(navigator, 'connection', { value: { saveData: true } }))
    let release = () => {}
    const held = new Promise<void>(resolve => { release = resolve })
    try {
      await slow.goto(url + '/en/guide/public/apr-20')
      await slow.locator('.lang select:enabled').waitFor({ state: 'attached' })
      await slow.route(/\/assets\/menus-.*\.js$/, async route => {
        await held
        await route.abort('failed')
      })
      await slow.locator('[data-node=apr20_0410] .node-main').click()
      await slow.locator('.drawer [aria-busy="true"]').waitFor()
      assert.equal(await slow.locator('.drawer .replay, .drawer .continue').count(), 0)
      release()
      await slow.locator('.drawer .load-error').waitFor()
      assert.match(await slow.locator('.drawer .replay').innerText(), /^Replay from · Waiting for Yukino at the gate$/)
      assert.match(await slow.locator('.drawer .continue').innerText(), /^Continue to.*April 21/)
    } finally {
      release()
      await slow.close()
    }
  }

  await page.goto(url + '/en/guide/public/apr-18?node=apr18_0290')
  assert.equal(await page.locator('.menu-alternative').count(), 3)
  await page.locator('.drawer .close').click()
  await page.locator('.sidebar-collapse-btn').click()
  await page.locator('.rail-public-btn').click()
  await page.locator('.rail-public-popover a').first().and(page.locator(':focus')).waitFor()
  const popover = await page.locator('.rail-public-popover').boundingBox()
  const heading = await page.locator('.chapter h1').boundingBox()
  assert.ok(popover && heading && popover.y >= heading.y + heading.height)
  await page.keyboard.press('Escape')
  await page.locator('.rail-public-btn:focus[aria-expanded=false]').waitFor()
  await page.locator('.sidebar-collapse-btn').click()
  await page.setViewportSize({ width: 320, height: 640 })
  await page.locator('.guide-help-btn').click()
  await page.locator('.guide-dialog').waitFor()
  for (const tab of await tabs.all()) {
    await tab.click()
    assert.ok(await dialog.getByRole('tabpanel').evaluate(el => {
      el.scrollTop = el.scrollHeight
      return el.scrollWidth <= el.clientWidth && el.scrollHeight <= el.clientHeight + el.scrollTop + 1 &&
        [...el.querySelectorAll('.node, dt, dd, li')].every(item =>
          item.scrollWidth <= item.clientWidth + 1 && item.scrollHeight <= item.clientHeight + 1)
    }), 'Every mobile legend row fits and the last one is reachable')
  }
  assert.equal(await dialog.locator('.event-legend li').count(), 8)
  await page.keyboard.press('Escape')
  await page.locator('.guide-help-btn:focus').waitFor()
  await page.setViewportSize({ width: 1440, height: 900 })

  await page.goto(url + '/en/guide/misae?node=missing')
  await page.waitForURL(url + '/en/guide/misae')
  assert.equal(await page.locator('.chapter-eyebrow').innerText(), 'April 21')
  await page.setViewportSize({ width: 900, height: 768 })
  await page.locator('.companion-btn').press('Enter')
  await page.locator('.drawer:focus-within .companion-panel').waitFor()
  await page.locator('.site-header .menu').click()
  const mobileNav = page.locator('div.nav.open[role=dialog][aria-modal=true]')
  await mobileNav.locator('a[aria-current=page]:focus').waitFor()
  assert.ok(await statusBar.isHidden())
  assert.ok(await mobileNav.locator('footer time').isVisible())
  await mobileNav.locator('a').first().focus()
  await page.keyboard.press('Shift+Tab')
  await mobileNav.locator('button:focus').waitFor()
  assert.equal(await page.locator('.drawer').count(), 0)
  await page.keyboard.press('Escape')
  await page.locator('.site-header .menu:focus').waitFor()
  await page.goto(url + '/en/guide/misae#tomoyo_0950')
  await page.waitForURL('**/en/guide/tomoyo?node=tomoyo_0950')
  await page.locator('.drawer').waitFor()
  await page.setViewportSize({ width: 960, height: 768 })
  await page.locator('.companion-btn').press('Enter')
  await page.locator('.drawer:focus-within .companion-panel').waitFor()
  await page.locator('.sidebar-collapse-btn').click()
  await page.locator('.app[data-sidebar-collapsed=false]').waitFor()
  assert.equal(await page.locator('.drawer').count(), 0)
  await page.locator('.chapter-reading summary').click()
  await page.locator('.return-public-link').click()
  await page.locator('.chapter-reading:not([open])').waitFor()
  await page.goto(url + '/en/guide/public/apr-18')
  assert.equal(await page.locator('.tools > :not(.chapter-reading)').count(), 0)
  await page.locator('.chapter-reading summary').click()
  await page.locator('#apr18_0290 a[href$="#apr18_0310"]').first().click()
  await page.locator('.chapter-reading[open] #apr18_0310:focus').waitFor()
  await page.locator('.chapter-reading header button').click()
  await page.locator('.chapter-reading:not([open])').waitFor()
  // Simulate native find-in-page expansion without a summary click.
  const chapterReading = page.locator('details.chapter-reading')
  await chapterReading.evaluate((panel: HTMLDetailsElement) => new Promise<void>(resolve => {
    panel.addEventListener('toggle', () => resolve(), { once: true })
    panel.open = true
  }))
  await page.keyboard.press('Escape')
  await page.locator('.chapter-reading:not([open])').waitFor()
  await chapterReading.evaluate((panel: HTMLDetailsElement) => {
    panel.open = true
    // Close before the queued native toggle reaches React.
    panel.querySelector<HTMLButtonElement>('header button')!.click()
  })
  await page.locator('.chapter-reading:not([open]) summary:focus').waitFor()
  await page.setViewportSize({ width: 1440, height: 900 })

  // P49 live menu, retry and exit outcomes.
  await page.goto(url + '/zh/guide/fuuko?node=fuuko_0190')
  await page.locator('.node').first().waitFor()
  await page.locator('.drawer .menu-choice').first().waitFor()
  assert.equal(await page.locator('.drawer .menu-choice').count(), 5)
  const p49Choices = page.locator('.drawer .menu-choice')
  assert.match(await p49Choices.nth(0).innerText(), /用鼻子喝饮料/)
  assert.match(await p49Choices.nth(2).innerText(), /失败，返回本菜单/)
  assert.doesNotMatch(await p49Choices.nth(2).innerText(), /前进\/达成/)
  assert.match(await p49Choices.nth(2).innerText(), /重试：返回本菜单/)
  assert.match(await p49Choices.nth(4).innerText(), /离开菜单/)
  for (const [section, option, parent] of [
    ['public/apr-18', 'apr18_0430', 'apr18_0420'], ['public/apr-18', 'apr18_0450', 'apr18_0420'],
    ['gunfight', 'gunfight_0200', 'gunfight_0180'], ['gunfight', 'gunfight_0210', 'gunfight_0180'],
    ['nagisa', 'nagisa_0680', 'nagisa_0300'],
  ]) {
    const markdown = await exportNode(url, '/en/guide-markdown/' + section, option)
    assertWordingInOrder(markdown, ['Possible branches', 'Return to menu', '#' + parent + ')'])
  }
  const fuukoExport = await exportNode(url, '/zh/guide-markdown/fuuko', 'fuuko_0190')
  const choiceLabels = await p49Choices.locator('.menu-choice-text > span:first-of-type').allTextContents()
  assertWordingInOrder(fuukoExport, choiceLabels)
  for (const [index, outcome] of (await p49Choices.locator('small').allInnerTexts()).entries()) {
    const line = fuukoExport.split('\n').find(line => line.startsWith((index + 1) + '. ') && line.includes(choiceLabels[index]))
    assert.ok(line?.includes(outcome), 'Outcome stays with its own numbered choice: ' + outcome)
    if (index < 2) {
      assert.ok(line?.includes('条件性重试') && line.includes('/zh/guide-markdown/fuuko#fuuko_0190'), 'Conditional retry stays scoped')
    }
  }
  assert.equal(await p49Choices.locator('button').count(), 0)
  await page.locator('[data-node=fuuko_0220] .node-main').click()
  await page.waitForURL(/node=fuuko_0220/)
  await page.goto(url + '/zh/guide/fuuko?node=fuuko_0410')
  await page.locator('.node').first().waitFor()
  await page.locator('.drawer .retry-parent').waitFor()
  assert.equal(await page.locator('.drawer .jump').count(), 0)
  await page.locator('.drawer .retry-parent').click()
  await page.waitForFunction(() => new URL(location.href).searchParams.get('node') === 'fuuko_0190')

  // Repeated appearances of one physical menu must keep every chart option.
  await page.goto(url + '/zh/guide/fuuko')
  const occurrences = [
    ['fuuko_1030', ['fuuko_1040', 'fuuko_1050', 'fuuko_1060']],
    ['fuuko_1070', ['fuuko_1080', 'fuuko_1090', 'fuuko_1100']],
    ['fuuko_1110', ['fuuko_1120', 'fuuko_1130', 'fuuko_1140']],
  ] as const
  const choiceNodes = occurrences.flatMap(([, ids]) => [...ids])
  for (const [parent, ownChoices] of occurrences) {
    const successors = page.locator(`[data-kind="flow"][data-from="${parent}"]`)
    for (const own of ownChoices) {
      await page.locator(`[data-kind="flow"][data-from="${parent}"][data-to="${own}"]`)
        .waitFor({ state: 'attached' })
    }
    const targets = await successors.evaluateAll((edges) => edges.map((edge) => edge.getAttribute('data-to')))
    assert.deepEqual(targets.filter((id) => id && choiceNodes.some((choice) => choice === id)).sort(),
      [...ownChoices].sort(), parent + ' must connect only to its own options')
  }

  // Referenced conditional menus stay navigable in each locale.
  await page.goto(url + '/zh/guide/fuuko?node=fuuko_0090')
  await page.locator('.node').first().waitFor()
  await page.locator('.script-note').waitFor()
  assert.equal(await page.locator('p.script-note:visible').count(), 1)
  assert.equal(await page.locator('.game-menu.current').count(), 0)
  assert.equal(await page.locator('.game-menu.referenced').count(), 1)
  assert.match(await page.locator('.game-menu.referenced').innerText(), /相关条件选项/)
  assert.match(await page.locator('.game-menu.referenced').innerText(), /条件性返回/)
  assert.equal(await page.locator('.game-menu.referenced .menu-choice').count(), 5)
  await setLang('en')
  assert.match(await page.locator('.game-menu.referenced').innerText(), /Related condition choices/)
  assert.match(await page.locator('.game-menu.referenced').innerText(), /Make her drink juice/)
  await setLang('ja')
  assert.match(await page.locator('.game-menu.referenced').innerText(), /関連する条件選択肢/)
  assert.match(await page.locator('.game-menu.referenced').innerText(), /鼻からジュースを飲ませる/)
  await setLang('zh-CN')

  await page.locator('.game-menu.referenced .menu-actions button').first().click()
  await page.waitForURL(/node=fuuko_0200/)

  // Compare both choices of every final-shot variant against the rendered Steam menu, in every locale.
  await page.goto(url + '/zh/guide/nagisa?node=nagisa_1630')
  await page.locator('.node').first().waitFor()
  for (const [lang, prefix, activeLabel] of [
    ['en', 'en', 'Drawn in this guide'],
    ['ja', 'ja', 'この攻略図の分岐'],
    ['zh-CN', 'zh', '当前攻略图'],
  ] as const) {
    await setLang(lang)
    const variants = page.locator('.drawer .menu-variants')
    const list = variants.locator('ul > li')
    assert.equal(await list.count(), 4)
    assert.equal(await list.locator('ol button').count(), 8)
    const drawn = page.locator('.game-menu.current')
    assert.ok((await drawn.innerText()).includes(activeLabel))
    assert.equal(await drawn.locator('.menu-choice .menu-actions button').count(), 0)
    const variantLines = await list.evaluateAll(entries => entries.map(entry => [
      entry.querySelector('strong')?.textContent ?? '',
      entry.querySelector('blockquote')?.textContent ?? '',
      ...[...entry.querySelectorAll('ol > li')].map(choice => choice.textContent ?? ''),
    ]))
    const markdown = await exportNode(url, '/' + prefix + '/guide-markdown/nagisa', 'nagisa_1630')
    const activeChoices = await drawn.locator('.menu-choice-text > span:first-of-type').allTextContents()
    assertWordingInOrder(markdown, [activeLabel, ...activeChoices])
    assertWordingInOrder(markdown, ['#nagisa_1640)', '#nagisa_1650)'])
    const plainMarkdown = markdown.replace(/\[([^\]]+)\]\(https:[^)]+\)/g, '$1')
    let offset = 0
    assert.equal(variantLines.filter(([, prompt]) => prompt).length, 1)
    for (const [partner, prompt, first, second] of variantLines) {
      const lead = prompt ? '\n  ' + prompt + '\n' : ''
      const block = '- ' + partner + lead + '\n  1. ' + first + '\n  2. ' + second
      const index = plainMarkdown.indexOf(block, offset)
      assert.ok(index >= 0, prefix + ' variant stays grouped beneath ' + partner)
      offset = index + block.length
    }
  }

  // The baseball endings must remain distinguishable after switching locale.
  await page.goto(url + '/zh/guide/gunfight')
  await page.locator('.node').first().waitFor()
  await setLang('en')
  const baseballEndings = await page.locator('[data-node][data-card-kind="quit"] .node-main strong').allInnerTexts()
  assert.equal(new Set(baseballEndings).size, 7)
  await setLang('zh-CN')

  await page.goto(url + '/zh/guide/tomoyo')
  await page.locator('.lang select:enabled').waitFor()
  await page.evaluate(() => document.fonts.ready)
  for (const id of ['tomoyo_0720', 'tomoyo_0760']) {
    const card = page.locator('[data-node=' + id + ']')
    assert.equal(await card.getAttribute('data-card-kind'), 'event')
    assert.equal(await card.evaluate(el => (el as HTMLElement).offsetHeight), 39)
    assert.equal(await card.locator('strong').evaluate(el => (el as HTMLElement).offsetHeight), 19)
  }
  assert.equal(await page.locator('[data-node=tomoyo_0940]').getAttribute('data-card-kind'), 'orb')
  assert.equal(await page.locator('[data-node=tomoyo_0880]').getAttribute('data-card-kind'), 'option')

  // The May cat condition opens the actual April 20 event in every language.
  for (const locale of ['zh', 'en', 'ja']) {
    const index = nodeIndex(locale)
    const event = index.apr20_0810.text
    await page.goto(url + '/' + locale + '/guide/tomoyo?node=tomoyo_0840')
    await page.getByRole('heading', { name: index.tomoyo_0840.text, exact: true }).waitFor()
    assert.equal(await page.locator('[data-node="tomoyo_0850"] .node-main strong').innerText(), index.tomoyo_0850.text)
    assert.equal(await page.locator('[data-node="tomoyo_0860"] .node-main strong').innerText(), index.tomoyo_0860.text)
    await page.locator('.drawer').getByRole('button', { name: event }).click()
    await page.locator('[data-node="apr20_0810"].focused').waitFor()
    assert.equal(new URL(page.url()).pathname, '/' + locale + '/guide/public/apr-20')
    assert.equal(new URL(page.url()).searchParams.get('node'), 'apr20_0810')
    await page.getByRole('heading', { name: event, exact: true }).waitFor()

    await page.goto(url + '/' + locale + '/guide/tomoyo?node=tomoyo_0870')
    // The separate choice advice links to the actual menus and options, not the flag event.
    const tokens = page.locator('.drawer .token-ref')
    await tokens.first().waitFor()
    const links = await tokens.evaluateAll((anchors) =>
      anchors.map((anchor) => {
        const target = new URL((anchor as HTMLAnchorElement).href)
        return { id: target.searchParams.get('node'), path: target.pathname, label: anchor.textContent }
      }),
    )
    // English names the choice before the menu. Chinese and Japanese name the menu first.
    const pair = (menu: string, choice: string) => locale === 'en' ? [choice, menu] : [menu, choice]
    const expectedIds = [
      'apr18_0860', 'apr18_0870', 'apr20_0130', ...pair('apr20_0120', 'apr20_0170'),
      'apr20_0160', ...pair('apr20_0180', 'apr20_0190'), 'apr20_0200', ...pair('apr20_0210', 'apr20_0230'),
      'misae_0140', 'tomoyo_0880', 'tomoyo_0930',
    ]
    assert.deepEqual(
      links,
      expectedIds.map((id) => ({ id, path: '/' + locale + '/guide/' + index[id].sectionId, label: index[id].text })),
      locale + ' exact cat-route choice links',
    )
    await page.locator('.drawer .close').click()
  }
  // Linked advice and caution use the target card's locale text, not a prose copy.
  for (const [lang, locale] of [['zh-CN', 'zh'], ['en', 'en'], ['ja', 'ja']] as const) {
    await setLang(lang)
    const index = nodeIndex(locale)
    for (const [source, target] of [
      ['apr21_0560', 'apr18_0600'],
      ['apr21_0560', 'apr21_0480'],
      ['apr22_0820', 'apr21_0200'],
      ['apr22_0820', 'apr21_0070'],
      ['apr23_0500', 'apr19_0310'],
      ['apr24_0490', 'apr22_0140'],
      ['apr24_0490', 'apr24_0520'],
      ['nagisa_1330', 'after_story_1810'],
    ]) {
      await page.goto(url + '/' + locale + '/guide/' + index[source].sectionId + '?node=' + source)
      if (source === 'apr21_0560' || source === 'apr22_0820') {
        const outcome = page.locator('.drawer ol li').last()
        await outcome.waitFor()
        assert.match(await outcome.innerText(), {
          zh: /任一条件 → 进入「是」，均不满足 → 进入「否」/,
          en: /If any condition above is met, follow “Yes”; otherwise follow “No”/,
          ja: /いずれかを満たせば「はい」、満たさなければ「いいえ」へ進みます/,
        }[locale])
      }
      const targetPath = '/' + locale + '/guide/' + index[target].sectionId
      const link = page.locator('.drawer .token-ref[href*="node=' + target + '"]')
      await link.waitFor()
      assert.equal(await link.textContent(), index[target].text, lang + ' ' + target + ' exact option label')
      const destination = new URL((await link.getAttribute('href'))!, url)
      assert.equal(destination.pathname, targetPath)
      assert.equal(destination.searchParams.get('node'), target)
      await link.click()
      await page.locator('[data-node="' + target + '"].focused').waitFor()
      assert.equal(new URL(page.url()).pathname, targetPath)
    }
  }
  await setLang('zh-CN')

  // Current progress keys survive a reload without compatibility migration.
  await page.evaluate(() =>
    localStorage.setItem(
      'clannad:progress',
      JSON.stringify(['apr26_0010', 'apr21_0080', '光玉 1', 'FakeGF']),
    ),
  )
  await page.reload()
  await page.waitForFunction(() => {
    const saved = JSON.parse(localStorage.getItem('clannad:progress') || '[]')
    return saved.includes('apr21_0080') && saved.includes('apr26_0010')
  })
  assert.deepEqual(await page.evaluate(() => JSON.parse(localStorage.getItem('clannad:progress') || '[]')), [
    'apr26_0010',
    'apr21_0080',
    '光玉 1',
    'FakeGF',
  ])
  await page.locator('.companion-btn').click()
  await page.locator('[data-companion-tab="progress"]').click()
  await page.getByLabel('当前光玉数', { exact: true }).waitFor()
  assert.equal(await page.getByLabel('当前光玉数', { exact: true }).inputValue(), '1')
  await waitChecked('伪女友事件')
  assert.ok(await page.getByLabel('伪女友事件', { exact: true }).isChecked())
  await page.locator('.drawer .close').click()

  async function assertCentered(id: string) {
    await page.locator('.node.focused[data-node="' + id + '"]').waitFor()
    await page.evaluate(() => document.fonts.ready)
    await page.waitForFunction(() => {
      const pane = document.querySelector<HTMLElement>('.viewport')!
      const card = pane.querySelector('.node.focused')!.getBoundingClientRect()
      const bounds = pane.getBoundingClientRect()
      const bottom = Math.min(bounds.bottom, innerWidth <= 760
        ? document.querySelector('.drawer')!.getBoundingClientRect().top : innerHeight)
      const x = card.left + card.width / 2
      const y = card.top + card.height / 2
      return Math.abs(y - (bounds.top + bottom) / 2) < 3 &&
        x > bounds.left && x < bounds.right && document.elementFromPoint(x, y)?.closest('.node.focused')
    })
    assert.equal(await page.evaluate(() => document.documentElement.scrollHeight), await page.evaluate(() => innerHeight))
  }

  await page.evaluate(() => localStorage.setItem('clannad:zoom', '1.25'))
  await page.goto(url + '/en/guide/public/apr-20?node=apr20_0360')
  await page.locator('.zoom-reset').filter({ hasText: '125%' }).waitFor()
  await assertCentered('apr20_0360')
  await page.locator('.zoom-reset').click()
  await assertCentered('apr20_0360')
  await setLang('ja')
  await assertCentered('apr20_0360')
  const beforeClose = await page.locator('.viewport').evaluate(el => el.scrollTop)
  assert.ok(beforeClose > 300)
  await page.locator('.drawer .close').click()
  await page.locator('.drawer').waitFor({ state: 'detached' })
  assert.ok(Math.abs(await page.locator('.viewport').evaluate(el => el.scrollTop) - beforeClose) < 3)
  await page.goto(url + '/en/guide/public/apr-14?node=fuuko_0800')
  await page.waitForURL('**/en/guide/fuuko?node=fuuko_0800')
  await assertCentered('fuuko_0800')
  await page.goto(url + '/en/guide/fuuko#fuuko_0800')
  await page.waitForURL('**/en/guide/fuuko?node=fuuko_0800')
  await assertCentered('fuuko_0800')
  await page.locator('.chapter-reading:not([open])').waitFor()
  await page.locator('.chapter-reading summary').click()
  await page.locator('.chapter-reading #fuuko_0800 a[data-chart]').click()
  await assertCentered('fuuko_0800')
  for (const width of [760, 761, 960, 1440]) {
    await page.setViewportSize({ width, height: 900 })
    await assertCentered('fuuko_0800')
    assert.equal(await page.locator('.drawer').evaluate(el => el.clientWidth === innerWidth), width === 760,
      'Bottom sheet ends at 760px')
    if (width > 760) {
      assert.ok(await page.locator('.drawer').evaluate(el => {
        const sheet = el.getBoundingClientRect()
        const book = document.querySelector('.book')!.getBoundingClientRect()
        return getComputedStyle(el).position !== 'fixed' &&
          sheet.left === book.right && sheet.top === book.top && sheet.bottom === book.bottom
      }), 'Drawer shares the book row at ' + width + 'px')
    }
  }
  await page.evaluate(() => localStorage.removeItem('clannad:zoom'))

  // Mobile layout and localized controls.
  await page.setViewportSize({ width: 320, height: 740 })
  await page.goto(url + '/zh/guide/public/apr-20')
  await page.locator('.node').first().waitFor()
  // SSR renders the desktop label before client viewport hydration switches to narrow mode.
  await page.locator('.zoom button').last().filter({ hasText: '适宽' }).waitFor()
  const mobile = await page.evaluate(() => {
    const mast = document.querySelector<HTMLElement>('.site-header')
    const brand = document.querySelector<HTMLElement>('.brand')
    const search = document.querySelector<HTMLButtonElement>('button.search')
    const skip = document.querySelector<HTMLElement>('.skip-link')
    const zoomFit = [...document.querySelectorAll<HTMLElement>('.zoom button')].at(-1)
    if (!mast || !brand || !search || !skip) throw new Error('mobile controls missing')
    return {
      mastBg: getComputedStyle(mast).backgroundColor,
      brandColor: getComputedStyle(brand).color,
      searchWidth: search.clientWidth,
      skip: skip.getBoundingClientRect().toJSON(),
      zoomFit: zoomFit?.textContent,
    }
  })
  assert.match(mobile.mastBg, /^rgba?\(255, 255, 255/, 'Light translucent header surface')
  assert.equal(mobile.brandColor, 'rgb(27, 43, 58)', 'Deep twilight-slate brand ink')
  assert.ok(mobile.searchWidth > 200, 'Mobile search trigger must be usable')
  assert.ok(mobile.skip.top < 0, 'Skip link stays out of the layout until focused')
  assert.equal(mobile.zoomFit, '适宽')
  await page.locator('.skip-link').focus()
  await page.waitForTimeout(100)
  const skipBox = await page.locator('.skip-link').boundingBox()
  assert.ok(skipBox && skipBox.y >= 0, 'Skip link shows on focus')
  await setLang('en')
  assert.equal(await page.locator('.zoom button').last().innerText(), 'Fit width')
  assert.ok((await page.evaluate(() => document.documentElement.scrollWidth)) <= 320)
  await page.locator('button.search').click()
  await page.getByRole('combobox', { name: 'Search the guide' }).fill('massage her nose')
  const narrowResults = page.locator('.results')
  await narrowResults.getByRole('option').first().waitFor()
  const resultsBox = await narrowResults.boundingBox()
  assert.ok(resultsBox && resultsBox.x >= 0 && resultsBox.x + resultsBox.width <= 320, 'Search results fit at 320px')
  await narrowResults.getByRole('option').first().click()
  await page.waitForURL('**/en/guide/fuuko?node=fuuko_0800')
  await assertCentered('fuuko_0800')
  await page.locator('.viewport').evaluate(el => { el.scrollTop = 0 })
  await page.locator('button.search').click()
  await enSearch.fill('massage her nose')
  await narrowResults.getByRole('option').first().click()
  await assertCentered('fuuko_0800')
  await page.screenshot({ path: path.join(os.tmpdir(), 'cvg-ssr-mobile-en.png') })

  // Verify self-hosted IBM Plex fonts loaded per locale with zero Google Fonts requests.
  for (const [localePath, expectedFamily] of [
    ['/en/', 'IBM Plex Sans'],
    ['/zh/', 'IBM Plex Sans SC'],
    ['/ja/', 'IBM Plex Sans JP'],
  ] as const) {
    await page.goto(url + localePath, { waitUntil: 'load' })
    await page.evaluate(() => document.fonts.ready)
    const loadedFamilies = await page.evaluate(() =>
      [...document.fonts]
        .filter((face) => face.status === 'loaded')
        .map((face) => face.family.replace(/^['"]|['"]$/g, '')),
    )
    assert.ok(
      loadedFamilies.includes(expectedFamily),
      `${localePath} must load self-hosted ${expectedFamily} (loaded: ${[...new Set(loadedFamilies)].join(', ')})`,
    )
  }

  // Returning players see a client-side continue link on the homepage with zero hydration mismatch.
  await page.goto(url + '/zh/')
  await page.locator('.home-continue-link').waitFor()
  assert.match(await page.locator('.home-continue-link').innerText(), /继续上次标记的章节/)
  assert.equal(await page.locator('.home-continue-link').getAttribute('href'), '/zh/guide/public/apr-21')

  for (const width of [1440, 1024]) {
    await page.setViewportSize({ width, height: 900 })
    for (const lang of ['zh', 'en', 'ja']) {
      await page.goto(url + '/' + lang + '/buy')
      await page.evaluate(() => document.fonts.ready)
      const android = page.locator('.store-edition').filter({ hasText: 'Android' })
      assert.equal(await android.locator('a').getAttribute('href'), 'https://play.google.com/store/apps/details?id=jp.co.prot.clannad')
      assert.equal(await page.locator('tbody tr').filter({ hasText: 'Android' }).count(), 1)
      assert.equal(await page.locator('table th').count(), 3)
      assert.ok(await page.locator('table').evaluate(table => {
        const wrapper = table.parentElement!
        return wrapper.scrollWidth <= wrapper.clientWidth
      }), lang + ' Buy table fits at ' + width)
    }
  }

  // Compare the same localized navigation before and after entering a chapter.
  for (const [lang, guide, events] of [
    ['zh', '攻略手册', '特殊事件（14）'],
    ['en', 'Guide', 'Special Events (14)'],
    ['ja', '攻略ガイド', '特殊イベント（14）'],
  ]) {
    const navPage = await browser.newPage({ reducedMotion: 'reduce' })
    for (const height of [800, 577]) {
      await navPage.setViewportSize({ width: 1280, height })
      await navPage.goto(url + '/' + lang + '/guide/intro')
      await navPage.locator('.site-header select:enabled').waitFor()
      await navPage.evaluate(() => document.fonts.ready)
      const intro = navPage.locator('.guide-intro')
      assert.ok(await navPage.evaluate(() => document.documentElement.scrollHeight <= innerHeight))
      for (const key of ['End', 'Home', 'PageDown', 'PageUp']) {
        await navPage.keyboard.press(key)
        assert.equal(await navPage.evaluate(() => window.scrollY), 0)
        assert.equal(await intro.evaluate(el => el.scrollTop > 0), key === 'End' || key === 'PageDown',
          lang + ' intro at ' + height + ' after ' + key)
      }
    }
    let bannerLayout: { height: number; titleTop: number } | undefined
    for (const path of ['timeline', 'buy', 'about', 'staff']) {
      await navPage.goto(url + '/' + lang + '/' + path)
      const layout = await navPage.locator('.editorial-banner').evaluate(async banner => {
        await document.fonts.ready
        return {
          height: banner.getBoundingClientRect().height,
          titleTop: banner.querySelector('h1')!.getBoundingClientRect().top,
        }
      })
      bannerLayout ??= layout
      assert.deepEqual(layout, bannerLayout, lang + '/' + path + ' matches the desktop timeline banner')
    }
    await navPage.locator('.site-header select:enabled').waitFor()
    if (lang === 'en') {
      assert.ok(await navPage.locator('article em').first().evaluate(async title => {
        await document.fonts.ready
        return getComputedStyle(title).fontStyle === 'italic' && [...document.fonts].some(face =>
          face.family.replace(/["']/g, '') === 'IBM Plex Sans' && face.style === 'italic' && face.status === 'loaded')
      }), 'English titles use a loaded IBM Plex Sans italic face')
    }
    assert.equal(await navPage.locator('.staff-jumps a').count(), 6)
    assert.equal(await navPage.locator('table').nth(1).locator('tbody tr').count(), 25)
    assert.equal(await navPage.locator('article a').last().getAttribute('href'), '/' + lang + '/about')
    for (const width of [320, 375, 640, 960, 1280]) {
      await navPage.setViewportSize({ width, height: 900 })
      assert.ok(await navPage.evaluate(async () => {
        await document.fonts.ready
        const links = [...document.querySelectorAll('.site-header nav a')]
        return document.documentElement.scrollWidth <= innerWidth &&
          links.length === 5 && links.every(link => link.getBoundingClientRect().top === links[0].getBoundingClientRect().top) &&
          [...document.querySelectorAll('.site-header, .site-header nav, .editorial-table')]
            .every(element => element.scrollWidth <= element.clientWidth)
      }), lang + ' staff page, navigation and tables fit at ' + width)
    }
    await navPage.locator('.staff-jumps a[href="#film"]').click()
    await navPage.locator('#film').waitFor()
    assert.equal(new URL(navPage.url()).hash, '#film')
    for (const [width, height] of [[1024, 768], [390, 844], [320, 640]]) {
      await navPage.setViewportSize({ width, height })
      const header = navPage.locator('.site-header')
      const geometry = () => header.locator('.site-brand, nav a, select').evaluateAll(elements =>
        elements.map(el => {
          const { x, y, width, height } = el.getBoundingClientRect()
          return [el.textContent, el.getAttribute('href'), x, y, width, height]
        }))
      await navPage.goto(url + '/' + lang + '/')
      await navPage.evaluate(() => document.fonts.ready)
      if (width === 390) {
        const paragraphs = await navPage.locator('.site-prose-home > p:not([class])').evaluateAll(items =>
          items.map(el => {
            const { top, bottom } = el.getBoundingClientRect()
            return { top, bottom }
          }))
        assert.equal(paragraphs.length, 2)
        assert.ok(paragraphs[1].top - paragraphs[0].bottom >= 8, lang + ' mobile intro paragraphs have a visible gap')
        const top = await navPage.locator('.home-actions').evaluate(el => el.getBoundingClientRect().top)
        assert.ok(paragraphs.every(rect => rect.bottom <= top))
      }
      const home = await geometry()
      assert.equal(home.length, 7)
      assert.equal(home[1][0], guide)
      assert.equal(home[1][1], '/' + lang + '/guide/intro')
      for (const path of ['timeline', 'guide/intro', 'guide/public/apr-20']) {
        await navPage.goto(url + '/' + lang + '/' + path)
        await header.locator('select:enabled').waitFor()
        await navPage.evaluate(() => document.fonts.ready)
        if (path === 'guide/intro' && width < 960) {
          assert.ok(await navPage.locator('.app > footer').isHidden())
          const end = navPage.locator('.guide-intro > footer:last-child')
          await end.scrollIntoViewIfNeeded()
          assert.ok(await end.locator('time').isVisible())
          assert.equal(await navPage.locator('footer:visible').count(), 1)
          await header.locator('.menu').click()
          await navPage.locator('.nav.open footer').waitFor()
          assert.equal(await navPage.locator('footer:visible').count(), 1)
          await navPage.keyboard.press('Escape')
        }
        assert.deepEqual(await geometry(), home, lang + ' ' + width + ' ' + path)
        assert.equal(await header.locator('nav a').count(), 5)
        if (path.startsWith('guide/')) assert.equal(await header.locator('nav a[aria-current=page]').innerText(), guide)
        assert.equal(await header.locator('.search, .mast-btn').count(), 0)
        assert.ok(await navPage.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
      }
      assert.ok(await navPage.locator('.mast').evaluate(bar => {
        const rect = bar.getBoundingClientRect()
        let right = 0
        return rect.height === 44 && rect.top === document.querySelector('.site-header')!.getBoundingClientRect().bottom &&
          rect.bottom <= document.querySelector('.chapter')!.getBoundingClientRect().top &&
          (innerWidth < 960 || rect.bottom === 92) &&
          ['button.search', '.spoiler-btn', '.save-hints-btn', '.guide-help-btn', '.companion-btn'].every(selector => {
            const box = bar.querySelector(selector)!.getBoundingClientRect()
            const fits = box.width > 0 && box.left >= right && box.right <= innerWidth &&
              box.top >= rect.top && box.bottom <= rect.bottom
            right = box.right
            return fits
          })
      }), lang + ' toolbar at ' + width)
    }
    const reading = navPage.locator('.chapter-reading')
    await reading.locator('summary').click()
    assert.doesNotMatch(await reading.innerText(), /KamiKey|KeyFC|2008/)
    await reading.locator('section > p a small').waitFor()
    await reading.locator('header button').click()
    await navPage.evaluate(() => localStorage.setItem('clannad:progress',
      JSON.stringify(['sunohara_0130', 'fuuko_0850', '64HIT', 'nagisa_1330'])))
    await navPage.reload()
    await navPage.locator('.companion-btn').click()
    await navPage.getByRole('button', { name: events, exact: true }).click()
    assert.equal(await navPage.locator('[data-pick-target]').count(), 14)
    const incomplete = navPage.locator('[data-plan-filter=incomplete]')
    await incomplete.click()
    await incomplete.click()
    assert.equal(await incomplete.getAttribute('aria-pressed'), 'true')
    assert.equal(await navPage.locator('[data-plan-filter][aria-pressed=true]').count(), 1)
    const remaining = await navPage.locator('[data-pick-target]').evaluateAll(items =>
      items.map(item => item.getAttribute('data-pick-target')))
    assert.equal(remaining.length, 11)
    for (const id of ['sunohara_0130', 'tomoyo_0520', 'nagisa_1330']) assert.ok(!remaining.includes(id))
    for (const id of ['sunohara_0170', 'fuuko_0850', 'nagisa_1360']) assert.ok(remaining.includes(id))
    await navPage.close()
  }

  // Narrow mobile (320px): clean site navigation and zero horizontal overflow across locales.
  await page.setViewportSize({ width: 320, height: 640 })
  for (const narrowPath of [
    '/zh/',
    '/en/',
    '/ja/',
    '/zh/timeline',
    '/en/timeline',
    '/ja/timeline',
    '/zh/buy',
    '/en/buy',
    '/ja/buy',
    '/zh/about',
    '/en/about',
    '/ja/about',
    '/zh/guide/public/apr-20',
    '/en/guide/public/apr-20',
    '/ja/guide/public/apr-20',
  ]) {
    await page.goto(url + narrowPath, { waitUntil: 'load' })
    if (narrowPath.includes('/guide/')) {
      await page.locator('.node').first().waitFor()
      assert.ok(await page.evaluate(() => {
        const mast = document.querySelector('.mast')!
        const row = (selector: string) => document.querySelector(selector)!.getBoundingClientRect().top
        return document.documentElement.scrollHeight === innerHeight && mast.scrollWidth <= innerWidth &&
          Math.abs(row('.search') - row('.companion-btn')) < 3 && row('.search') > row('.menu')
      }), narrowPath + ' fits two header rows and one viewport')
    } else {
      await page.locator('.site-header nav a').first().waitFor()
      await page.evaluate(() => document.fonts.ready)
      if (narrowPath.endsWith('/timeline')) await checkTimeline()
      if (narrowPath.endsWith('/')) {
        assert.ok(await page.locator('.home-actions a').first().evaluate(link => {
          const rect = link.getBoundingClientRect()
          return rect.height > 0 && rect.top >= 0 && rect.bottom <= innerHeight
        }), narrowPath + ' walkthrough action above the fold')
      }
      if (narrowPath.endsWith('/buy')) {
        assert.ok(await page.locator('.comparison-hint').isVisible())
        const heading = page.locator('th').nth(2)
        const label = await heading.textContent() ?? ''
        assert.match(label, /^(Best for|适合|おすすめの遊び方)$/)
        assert.equal(await heading.innerText(), label.toUpperCase())
      }
      if (narrowPath === '/ja/about') assert.doesNotMatch(await page.locator('article').innerText(), /\*\*/)
      assert.ok(await page.locator('.site-header').evaluate(header => {
        const nav = header.querySelector('nav')!
        return header.clientHeight <= 100 && nav.scrollWidth <= nav.clientWidth
      }), narrowPath + ' header fits in two rows')
    }
    const narrowCheck = await page.evaluate(() => {
      const navLinks = [...document.querySelectorAll<HTMLAnchorElement>('.site-header nav a')]
      return {
        scrollWidth: document.documentElement.scrollWidth,
        navCount: navLinks.length,
        overflowingNav: navLinks
          .map((link) => {
            const rect = link.getBoundingClientRect()
            return { text: link.textContent?.trim() ?? '', right: rect.right, width: rect.width }
          })
          .filter((item) => item.width <= 0 || item.right > 320.5),
        externalArrowsInNav: navLinks.filter((link) => /↗/.test(link.textContent ?? '')).length,
      }
    })
    assert.ok(
      narrowCheck.scrollWidth <= 320,
      `${narrowPath} must not overflow 320px width (got ${narrowCheck.scrollWidth})`,
    )
    assert.deepEqual(
      narrowCheck.overflowingNav,
      [],
      `${narrowPath} header nav links must stay within 320px viewport`,
    )
    assert.equal(
      narrowCheck.externalArrowsInNav,
      0,
      `${narrowPath} internal header nav links must not include external arrows`,
    )
  }
  await page.setViewportSize({ width: 1440, height: 900 })

  // A rejected detail resource must surface a localized error, and retrying by
  // full reload must recover at the same URL including the node search.
  {
    const context = await browser.newContext({
      viewport: { width: 1440, height: 900 },
      reducedMotion: 'reduce',
      serviceWorkers: 'block',
    })
    const retryPage = await context.newPage()
    const retryErrors: string[] = []
    retryPage.on('pageerror', (error: Error) => retryErrors.push(error.message))
    try {
      await retryPage.goto(url + '/zh/guide/public/apr-20')
      await retryPage.locator('.node').first().waitFor()
      let failed = false
      const nodeIndexChunk = /\/assets\/node-index-[^/]+\.js/
      await retryPage.route(nodeIndexChunk, async (route) => {
        if (failed) return route.continue()
        failed = true
        await route.abort('failed')
      })
      await retryPage.locator('[data-node="apr20_0360"] .node-main').click()
      await retryPage.locator('.load-error').waitFor()
      assert.ok(failed, 'The node index chunk must fail once')
      const failedUrl = retryPage.url()
      assert.match(failedUrl, /node=apr20_0360/)
      assert.match(await retryPage.locator('.load-error').innerText(), /载入失败/)
      await retryPage.unroute(nodeIndexChunk)
      await retryPage.locator('.load-error button').click()
      await retryPage.getByRole('heading', { name: '心跳☆高中' }).waitFor()
      assert.equal(retryPage.url(), failedUrl)
      assert.equal(await retryPage.locator('.load-error').count(), 0)
      assert.deepEqual(retryErrors, [])
    } finally {
      await context.close()
    }
  }

  await page.goto(url + '/en/guide/after-story?node=after_story_0810')
  const badgeCard = page.locator('.node[data-node=after_story_0810]')
  await badgeCard.waitFor()
  await page.locator('.drawer').waitFor()
  assert.equal(await page.locator('.spoiler-btn').getAttribute('aria-pressed'), 'true')
  for (const area of [badgeCard, page.locator('.drawer'), page.locator('.chapter-reading')]) {
    for (const code of ['A', 'B']) assert.ok((await area.textContent())?.includes('Character ' + code))
  }
  const shielded = page.locator('.node, .drawer, .chapter-reading')
  assert.doesNotMatch((await shielded.allTextContents()).join(' '), /Ushio|汐/)
  assert.equal(await shielded.locator('[title*="Ushio"]').count(), 0)
  const birth = page.locator('[data-node="after_story_1610"] .node-main strong')
  assert.equal(await birth.innerText(), 'Late Arc')
  assert.doesNotMatch((await shielded.allTextContents()).join(' '), /Birth arc/)
  const branchLink = page.locator('.chapter-reading #after_story_1720 a[href$="#after_story_1750"]')
  assert.equal(await branchLink.textContent(), 'Late Branch')
  await page.locator('.drawer .close').click()
  for (const [id, letter] of [['1751', 'A'], ['1811', 'B'], ['1831', 'C']]) {
    const gate = 'after_story_' + id
    await page.goto(url + '/en/guide/after-story?node=' + gate)
    await page.locator('.drawer').waitFor()
    for (const area of [page.locator('.node[data-node=' + gate + ']'), page.locator('.drawer'), page.locator('.chapter-reading #' + gate)]) {
      assert.match(await area.textContent() ?? '', new RegExp('Late Orb ' + letter))
      assert.doesNotMatch(await area.textContent() ?? '', /(?:Naoyuki|Fuko|Kouko)’s Light Orb/)
    }
    await page.locator('.drawer .close').click()
  }
  await page.locator('.spoiler-btn').click()
  assert.match(await badgeCard.innerText(), /Ushio/)
  assert.equal(await branchLink.textContent(), 'Ushio')
  assert.equal(await birth.innerText(), 'Birth arc')

  const probe = await browser.newPage({ viewport: { width: 1440, height: 1000 }, reducedMotion: 'reduce' })
  const field = probe.locator('[role=dialog] input[role=combobox]')
  const options = probe.locator('.results [role=option]')
  const arcReading = probe.locator('.chapter-reading')
  const arcHeading = arcReading.locator('#after_story_1610 h2')
  for (const [lang, original, masked, ending, hidden, orb] of [
    ['zh', '诞生篇', '终盘篇章', '汐 Ending', 'AFTER STORY 隐藏结局', '后段光玉 A'],
    ['ja', '誕生編', '終盤エピソード', '汐エンド', 'AFTER STORY 隠しエンド', '後半の光の玉 A'],
    ['en', 'Birth arc', 'Late Arc', 'Ushio Ending', 'Hidden Ending', 'Late Orb A'],
  ]) {
    await probe.goto(url + '/' + lang + '/guide/after-story')
    assert.equal(await probe.locator('.chapter h1').innerText(), 'AFTER STORY')
    assert.equal(await probe.locator('.chapter-eyebrow').count(), 0)
    await probe.locator('.lang select:enabled').waitFor()
    for (const [step, revealed] of [false, true, false].entries()) {
      if (step === 1) await probe.locator('.spoiler-banner button').click()
      if (step === 2) await probe.locator('.spoiler-btn').click()
      const expected = revealed ? original : masked
      assert.equal(await probe.locator('.spoiler-btn').getAttribute('aria-pressed'), String(!revealed))
      assert.equal(await probe.locator('.spoiler-banner').count(), revealed ? 0 : 1)
      assert.equal(await probe.locator('[data-node=after_story_1610] .node-main strong').innerText(), expected)
      assert.equal(await arcHeading.textContent(), expected)
      await probe.locator('[data-node=after_story_0640] .node-main').click()
      const drawer = probe.locator('.drawer')
      const link = drawer.locator('a[href*="after_story_1860"]')
      assert.equal(await link.innerText(), revealed ? ending : hidden)
      if (!revealed) assert.ok(!(await drawer.innerText()).includes(ending))
      await drawer.locator('.close').click()
      await probe.locator('button.search').click()
      await field.fill(revealed ? ending : hidden)
      await options.locator('.result-text').filter({ hasText: revealed ? ending : hidden }).first().waitFor()
      if (!revealed) {
        await field.fill(ending)
        await options.first().waitFor({ state: 'detached' })
        await field.fill(orb)
        await options.locator('.result-text').filter({ hasText: orb }).first().waitFor()
      }
      await field.fill(expected)
      await options.locator('.result-text').filter({ hasText: expected }).first().waitFor()
      assert.equal(await options.first().locator('.result-text').textContent(), expected)
      if (!revealed) {
        assert.ok(!(await arcReading.textContent())?.includes(original))
        assert.ok(!(await options.allTextContents()).join(' ').includes(original))
      }
      await field.press('Escape')
      await field.press('Escape')
    }
  }
  await probe.locator('button.search').click()
  await field.fill('Late Orb B')
  const protectedPreview = options.locator('.result-snippet').filter({ hasText: /Late Orb B/ })
  await protectedPreview.first().waitFor()
  assert.doesNotMatch((await options.allTextContents()).join(' '), /(?:Naoyuki|Fuko|Kouko)’s Light Orb|Ushio/)
  assert.equal(await options.locator('mark').first().evaluate(el => getComputedStyle(el).color), 'rgb(27, 43, 58)')
  await probe.getByRole('button', { name: 'Group by route' }).click()
  await probe.getByLabel('Sort results').selectOption('story')
  await field.fill('Ushio')
  await options.first().waitFor({ state: 'detached' })
  await field.fill('Character B')
  await options.locator('.result-snippet').filter({ hasText: 'Character B' }).first().waitFor()
  assert.doesNotMatch((await options.allTextContents()).join(' '), /Ushio|汐/)
  for (const query of ['AFTERSTORY', 'Fūko', 'Ryo', 'Master']) {
    await field.fill(query)
    await options.first().waitFor()
  }
  await field.press('ArrowDown')
  assert.ok(await field.getAttribute('aria-activedescendant'))
  await field.press('Escape')
  await field.press('Escape')
  await probe.locator('.lang select').selectOption('ja')
  await probe.waitForURL('**/ja/guide/after-story')
  await probe.locator('button.search').click()
  await field.fill('Master')
  await options.filter({ hasText: '風子マスター' }).first().waitFor()
  assert.equal(await field.getAttribute('aria-activedescendant'), null)
  await field.press('Escape')
  await field.press('Escape')
  await probe.locator('.lang select').selectOption('en')
  await probe.waitForURL('**/en/guide/after-story')
  const shield = probe.locator('.spoiler-btn')
  const localReveals = probe.locator('.companion-panel').getByRole('button', {
    name: /spoiler|reveal|hide orb sources/i, includeHidden: true,
  })
  await probe.getByRole('button', { name: 'Turn off Spoiler Shield' }).click()
  await probe.locator('.companion-btn').click()
  await probe.locator('[data-pick-target=fuuko_1860]').click()
  assert.match(await probe.locator('.planner-panel').innerText(), /Call out to Fuko in the hall/)
  await shield.click()
  assert.doesNotMatch(await probe.locator('.planner-panel').innerText(), /Call out to Fuko in the hall/)
  assert.equal(await localReveals.count(), 0)
  assert.doesNotMatch(await arcReading.textContent() ?? '', /Ushio/)
  await probe.locator('[data-companion-tab=progress]').click()
  const orbList = probe.locator('details').filter({ has: probe.locator('[data-orb-source]') })
  await orbList.locator('summary').click()
  assert.equal(await orbList.locator('[data-orb-source]').count(), 14)
  assert.doesNotMatch(await orbList.innerText(), /Fuko’s Light Orb/)
  assert.equal(await localReveals.count(), 0)
  await shield.click()
  assert.match(await orbList.innerText(), /Fuko’s Light Orb/)
  assert.doesNotMatch(await orbList.innerText(), /Obtain /)
  await shield.click()
  assert.doesNotMatch(await orbList.innerText(), /Fuko’s Light Orb/)
  await probe.close()

  const offlinePage = await browser.newPage({ viewport: { width: 1440, height: 1000 }, reducedMotion: 'reduce' })
  const plannerRequests: string[] = []
  offlinePage.on('request', request => {
    if (/companion-panel-|guide-planner-data/.test(request.url())) plannerRequests.push(request.url())
  })
  await offlinePage.goto(url + '/en/guide/misae')
  await offlinePage.waitForFunction(() => !!navigator.serviceWorker.controller)
  assert.deepEqual(plannerRequests, [])
  await offlinePage.context().setOffline(true)
  await offlinePage.locator('.companion-btn').click()
  const retry = offlinePage.getByRole('button', { name: 'Retry', exact: true })
  await retry.waitFor()
  const planTab = offlinePage.locator('[data-companion-tab=plan]')
  const progressTab = offlinePage.locator('[data-companion-tab=progress]')
  await planTab.press('ArrowRight')
  await progressTab.and(offlinePage.locator('[aria-selected=true]:focus')).waitFor()
  await offlinePage.locator('.orb-count button').last().click()
  assert.equal(await offlinePage.locator('.orb-count input').inputValue(), '1')
  const events = offlinePage.locator('.progress-panel .check input')
  assert.equal(await events.count(), 8)
  await events.first().check()
  assert.equal(await offlinePage.getByText('0 cards visited').count(), 0)
  await offlinePage.locator('.offline-guide[data-saved=false][data-offline-state=available]').waitFor()
  const fields = new Array<number>(120).fill(0)
  fields[0] = 6
  await offlinePage.locator('.save-import input[accept=".sav"]').setInputFiles({
    name: 'offline.sav', mimeType: 'application/octet-stream', buffer: Buffer.from(syntheticGlobal(fields)),
  })
  await offlinePage.locator('.save-result[data-kind=global]').waitFor()
  assert.equal(await offlinePage.locator('.orb-count input').inputValue(), '6')
  await progressTab.press('Home')
  await offlinePage.context().setOffline(false)
  await retry.click()
  await offlinePage.locator('[data-plan-target]').waitFor()
  // A stalled status port must not leave progress controls bound to the previous locale.
  await offlinePage.clock.install()
  await offlinePage.evaluate(() => {
    const post = ServiceWorker.prototype.postMessage
    ServiceWorker.prototype.postMessage = function (message, transfer) {
      if (message.type === 'status') {
        const port = (transfer as MessagePort[])[0]
        if (message.lang === 'en') port.postMessage({ type: 'status', lang: 'en', savedAt: 42 })
        else {
          ServiceWorker.prototype.postMessage = post
          port.postMessage({ type: 'status', lang: 'en', savedAt: 42 })
          setTimeout(() => port.postMessage({ type: 'progress', lang: 'ja', completed: 1, total: 2 }), 20_000)
        }
        return
      }
      post.call(this, message, transfer as StructuredSerializeOptions)
    }
  })
  await progressTab.click()
  await offlinePage.locator('.offline-guide[data-saved=true]').waitFor()
  await offlinePage.locator('.lang select').selectOption('ja')
  await offlinePage.locator('.offline-guide[data-saved=false][data-offline-state=loading]').waitFor()
  await offlinePage.clock.fastForward(20_000)
  await offlinePage.locator('.offline-guide').getByRole('progressbar').waitFor()
  await offlinePage.clock.fastForward(15_000)
  assert.equal(await offlinePage.locator('.offline-guide').getAttribute('data-offline-state'), 'busy')
  await offlinePage.clock.fastForward(16_000)
  await offlinePage.locator('.offline-guide[data-offline-state=error]').waitFor()
  await offlinePage.evaluate(() => window.dispatchEvent(new Event('online')))
  await offlinePage.locator('.offline-guide[data-offline-state=available][data-saved=false]').waitFor()
  await offlinePage.close()

  // Companion drawer (planner + progress) loads on demand and the overlay survives a cross-chapter jump.
  const plannerPage = await browser.newPage({ viewport: { width: 1440, height: 900 }, reducedMotion: 'reduce' })
  const bundles: string[] = []
  const plannerErrors: string[] = []
  plannerPage.on('request', request => {
    if (/\/assets\/companion-panel-[^/]+\.js/.test(request.url())) bundles.push(request.url())
    assert.ok(!request.url().includes('reachability.bdd'))
  })
  plannerPage.on('pageerror', error => plannerErrors.push(error.message))
  await plannerPage.goto(url + '/en/guide/public/apr-14')
  await plannerPage.locator('.node').first().waitFor()
  assert.deepEqual(bundles, [], 'companion graph is absent from initial guide requests')
  await plannerPage.locator('.companion-btn').click()
  const target = plannerPage.locator('[data-plan-target]')
  await target.waitFor()
  const cards = plannerPage.locator('[data-pick-target]')
  const active = plannerPage.locator('[data-active-target]')
  const changeTarget = plannerPage.locator('[data-change-target]')
  const pick = (id: string) => plannerPage.locator('[data-pick-target="' + id + '"]').click()
  const targetLabels = await cards.evaluateAll(items => items.map(item => item.getAttribute('aria-label')))
  assert.equal(targetLabels.length, 48)
  assert.equal(await plannerPage.locator('[data-recommend-target]').first().getAttribute('data-recommend-target'), 'misae_0140')
  await plannerPage.locator('[data-plan-filter=bad]').click()
  assert.equal(await cards.count(), 29)
  await plannerPage.locator('[data-plan-filter=all]').click()
  await target.fill('Misae')
  assert.equal(await cards.count(), 2)
  await target.clear()
  assert.equal(new Set(targetLabels).size, targetLabels.length, 'ending targets have distinct labels')
  for (const [id, recipe, safeTag] of [
    ['fuuko_1860', /April 23, 24 or 25.*Stay like this.*May 11.*Can we stay like this”/, 'Apr 24 · Stay like this'],
    ['fuuko_1870', /April 23 or 24.*Embrace her.*May 11.*Can we stay like this\?”/, 'Apr 24 · Embrace her'],
    ['after_story_1860', /fewer than 13.*Say nothing.*exactly 13/],
  ] as const) {
    if (safeTag) {
      const card = plannerPage.locator('[data-pick-target="' + id + '"]')
      assert.equal(await plannerPage.locator('.spoiler-btn').getAttribute('aria-pressed'), 'true')
      assert.equal(await card.getByText(safeTag, { exact: true }).count(), 1)
      assert.ok((await card.getAttribute('aria-label'))?.endsWith(' · ' + safeTag))
    }
    await pick(id)
    assert.equal(await active.getByRole('button', { name: /spoiler|reveal/i }).count(), 0)
    if (safeTag) {
      const summaryTag = active.locator('div:has(> strong) + p')
      assert.equal(await summaryTag.textContent(), safeTag)
      assert.doesNotMatch(await summaryTag.innerText(), /Good Ending|dating Nagisa/i)
    }
    assert.doesNotMatch(await active.innerText(), recipe)
    await plannerPage.locator('.spoiler-btn').click()
    assert.match(await active.innerText(), recipe)
    if (id.startsWith('fuuko_')) assert.match(await active.innerText(), /Be THE man/)
    await plannerPage.locator('.spoiler-btn').click()
    assert.doesNotMatch(await active.innerText(), recipe)
    await changeTarget.click()
  }
  const overlayToggle = active.locator('[data-planner-overlay-toggle]')
  const pill = plannerPage.locator('.planner-target-pill')
  await pick('fuuko_1700')
  await active.locator('[data-plan-step] [data-plan-node=apr23_0940]').waitFor()
  assert.equal(await active.locator('[data-plan-node=fuuko_0200], [data-plan-node=fuuko_0500]').count(), 0)
  await active.locator('[data-plan-step] [data-plan-node=apr18_0350]').click()
  const keyCard = plannerPage.locator('.node.focused[data-node=apr18_0350][data-planner-node=critical]')
  await keyCard.getByText('✓ Key choice', { exact: true }).waitFor()
  await plannerPage.locator('[data-node=apr18_0330][data-planner-node=path]').waitFor()
  assert.equal(await plannerPage.locator('[data-planner-node=critical]:not([data-card-kind=option])').count(), 0)
  await active.locator('[data-plan-step]').last().scrollIntoViewIfNeeded()
  await pill.locator('button').first().click()
  assert.equal(await plannerPage.locator('.companion-panel').evaluate(el => el.parentElement?.scrollTop), 0)
  assert.equal(await overlayToggle.getAttribute('aria-pressed'), 'true')
  assert.equal(await overlayToggle.innerText(), 'Shown on flowchart')
  await overlayToggle.click()
  assert.equal(await pill.count(), 0)
  assert.equal(await plannerPage.locator('[data-planner-node], [data-planner-edge]').count(), 0)
  await overlayToggle.click()
  await pill.waitFor()
  await keyCard.waitFor()
  await changeTarget.click()
  await pick('tomoyo_0470')
  await plannerPage.locator('[data-plan-step] [data-plan-node=apr15_0120]').waitFor()
  await changeTarget.click()
  await pick('after_story_0590')
  await plannerPage.locator('.planner-panel[data-plan-status=blocked]').waitFor()
  const banner = plannerPage.locator('.planner-panel [role=status]')
  assert.equal(await banner.innerText(), 'Prerequisites')
  assert.equal(await plannerPage.locator('[data-plan-history], [data-plan-step]').count(), 0)
  await plannerPage.locator('[data-plan-unlock] summary').click()
  await plannerPage.locator('[data-plan-pivot=nagisa_2010]').waitFor()
  await plannerPage.locator('[data-plan-pivot=misae_0140]').click()
  assert.equal(await active.getAttribute('data-active-target'), 'misae_0140')
  await plannerPage.locator('.planner-panel[data-plan-status=conditional]').waitFor()
  assert.equal(bundles.length, 1, 'companion graph is requested exactly once on open')
  const decisions = plannerPage.locator('[data-plan-step]')
  assert.equal(await decisions.count(), 34)
  const conditionalLabel = 'Follow these 34 choices (additional route conditions apply)'
  assert.equal(await banner.innerText(), conditionalLabel)
  const freeNote = plannerPage.getByText('Other choices may change which menus appear later', { exact: false })
  assert.equal(await freeNote.count(), 0)
  assert.equal(await plannerPage.locator('[data-plan-history]').count(), 0)
  const step = plannerPage.locator('[data-plan-step=critical] [data-plan-node=misae_0030]')
  const plannerLabels = nodeIndex('en')
  const notes = plannerPage.locator('[data-plan-notes]')
  const solver = createPathPlanner(generatePlanner())
  async function checkConditions(id: string) {
    const conditions = solver.plan(id, []).conditions
    const checks = [...conditions.filter(c => c.prior), ...conditions.filter(c => !c.prior)]
    assert.ok(checks.some(check => check.basis === 'aggregate'))
    assert.ok(checks.some(check => check.basis === 'routeState'))
    assert.ok(checks.some(check => check.basis === 'sourceGuard'))
    assert.equal(await notes.locator('summary').innerText(), 'Route notes (' + checks.length + ')')
    assert.equal(await notes.evaluate(el => el.hasAttribute('open')), false)
    await notes.locator('summary').click()
    assert.deepEqual(await notes.locator('h4').allTextContents(), ['Assumed by this path'])
    const rows = await notes.locator('li').allTextContents()
    for (const [index, check] of checks.entries()) {
      if (check.date) assert.ok(rows[index].startsWith(plannerLabels[check.date].text), check.node)
    }
    const links = await notes.locator('a').evaluateAll(items => items.map(link => [
      link.getAttribute('href'), link.textContent?.trim(),
    ]))
    assert.deepEqual(links, checks.flatMap(({ node, branch }) =>
      (node === branch ? [node] : [node, branch]).map(key => [
        '/en/guide/' + plannerLabels[key].sectionId + '?node=' + key, plannerLabels[key].text,
      ])))
  }
  await checkConditions('misae_0140')
  // Desktop coexistence: clicking a step pans/focuses the card while keeping My Guide open!
  await notes.locator('[data-plan-node=apr18_0260]').click()
  await plannerPage.locator('.node.focused[data-node=apr18_0260]').waitFor()
  assert.equal(await plannerPage.locator('.companion-panel').count(), 1, 'Desktop keeps My Guide open when jumping to a step')
  assert.equal((await step.innerText()).trim(), plannerLabels.misae_0030.text)
  assert.equal(await target.count(), 0)
  assert.equal(await plannerPage.locator('.planner-panel [aria-pressed]:not([data-planner-overlay-toggle])').count(), 0)
  assert.equal(await active.getAttribute('data-active-target'), 'misae_0140')
  assert.equal(await plannerPage.locator('[data-plan-step=free]').count(), 0)
  await active.locator('[data-plan-step=recommended] [data-plan-node=apr14_0040]').waitFor()
  assert.equal(await active.locator('[data-plan-node=apr14_0050]').count(), 0)
  assert.equal(await decisions.locator('[data-plan-node=misae_0040], strong').count(), 0)
  assert.equal(await decisions.locator('a').count(), await decisions.count())
  assert.doesNotMatch((await decisions.allInnerTexts()).join(' '), /✕|Avoid|Required|Recommended/)
  await step.click()
  const trapCard = plannerPage.locator('.node[data-node=misae_0040]')
  await plannerPage.locator('.node[data-node=misae_0040][data-planner-node=trap]').waitFor()
  const trapButton = trapCard.getByRole('button', { name: /\bAvoid\b/ })
  await trapButton.waitFor()
  assert.ok((await trapButton.innerText()).includes(plannerLabels.misae_0040.text))
  await plannerPage.waitForURL('**/en/guide/misae?node=misae_0030')
  await plannerPage.locator('.node.focused[data-node=misae_0030][data-planner-node=critical]').waitFor()
  await plannerPage.waitForFunction(() => {
    const card = document.querySelector('.node.focused')!
    const style = getComputedStyle(card)
    return style.opacity === '1' && Number(style.zIndex) > 2 &&
      style.boxShadow.includes('rgb(255, 255, 255)') && style.boxShadow.includes('rgb(219, 135, 0)')
  })
  // Clicking the card on canvas opens Node Details with the back-strip to My Guide.
  await plannerPage.locator('[data-node=misae_0030] .node-main').click()
  await plannerPage.locator('[data-start-plan]').waitFor()
  await plannerPage.locator('.back-to-companion').waitFor()
  await plannerPage.locator('.back-to-companion').click()
  await plannerPage.locator('.companion-panel').waitFor()
  const pathEdge = plannerPage.locator('[data-planner-edge=path]').first()
  const trapEdge = plannerPage.locator('[data-planner-edge=trap]').first()
  await pathEdge.waitFor({ state: 'attached' })
  await trapEdge.waitFor({ state: 'attached' })
  assert.equal(await pathEdge.getAttribute('stroke-width'), '2.8')
  assert.equal(await trapEdge.getAttribute('stroke-dasharray'), '5 4')
  const trapLayout = () => trapCard.evaluate((el: HTMLElement) => [el.offsetLeft, el.offsetTop, el.offsetWidth, el.offsetHeight])
  const highlightedLayout = await trapLayout()
  await plannerPage.locator('.planner-clear-overlay').click()
  assert.equal(await trapButton.count(), 0)
  assert.deepEqual(await trapLayout(), highlightedLayout)
  assert.equal(await pill.count(), 0)
  assert.equal(await overlayToggle.getAttribute('aria-pressed'), 'false')
  assert.equal(await overlayToggle.innerText(), 'Show on flowchart')
  assert.equal(await plannerPage.locator('[data-planner-node], [data-planner-edge]').count(), 0)
  await overlayToggle.click()
  await pill.waitFor()
  await pathEdge.waitFor({ state: 'attached' })
  await overlayToggle.click()
  assert.equal(await plannerPage.locator('[data-planner-node], [data-planner-edge]').count(), 0)

  assert.equal(await active.getAttribute('data-active-target'), 'misae_0140', 'target survives cross-chapter navigation')
  for (const [width, height] of [[820, 900], [390, 844]]) {
    await plannerPage.setViewportSize({ width, height })
    await plannerPage.locator('.planner-panel').waitFor()
    assert.ok(await plannerPage.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
  }
  await plannerPage.setViewportSize({ width: 1440, height: 900 })
  await changeTarget.click()
  await plannerPage.getByRole('button', { name: /^Light Orbs/ }).click()
  assert.equal(await cards.locator('svg [id^=orb-halo-]').count(), 14)
  for (const name of ['Misae’s Light Orb', 'Koumura’s Light Orb']) {
    assert.equal(await cards.getByText(name, { exact: true }).count(), 1)
  }
  await plannerPage.getByRole('button', { name: /^Special Events/ }).click()
  assert.equal(await cards.locator('.cvg-event-icon').count(), 13)
  assert.equal(await cards.locator('.lucide-sparkles').count(), 1)
  const branches = await plannerPage.locator('[data-pick-target=nagisa_1330], [data-pick-target=nagisa_1360]').allTextContents()
  assert.equal(new Set(branches).size, 2)
  await pick('fuuko_0850')
  await active.locator('.cvg-event-master').waitFor()
  const masterSteps = await decisions.locator('[data-plan-node]').evaluateAll(items => items.map(item => item.getAttribute('data-plan-node')))
  const schedule = [
    'apr21_0320', 'apr22_0770', 'apr23_1050', 'apr24_0720', 'apr24_0790', 'apr25_0240',
    'fuuko_0210', 'fuuko_0270', 'fuuko_0470', 'fuuko_0530', 'fuuko_0610', 'fuuko_0710', 'fuuko_0800',
  ]
  assert.deepEqual(masterSteps.filter(id => id && schedule.includes(id)), schedule)
  await decisions.first().locator('input').check()
  await checkConditions('fuuko_0850')
  await notes.locator('[data-plan-node=fuuko_0850]').waitFor()
  await plannerPage.evaluate(() => localStorage.setItem('clannad:progress', JSON.stringify(['Master'])))
  await plannerPage.reload()
  await plannerPage.locator('.companion-btn').click()
  assert.equal(await active.getAttribute('data-active-target'), 'fuuko_0850', 'target restored on reload')
  assert.equal(await plannerPage.locator('[data-planner-node], [data-planner-edge]').count(), 0)
  assert.match(await banner.innerText(), /^Achieved/)
  assert.equal(await decisions.count(), 0)
  await plannerPage.setViewportSize({ width: 390, height: 844 })
  await plannerPage.getByRole('button', { name: 'View replay route' }).click()
  assert.equal(await decisions.first().locator('input').isChecked(), false)
  if (await overlayToggle.getAttribute('aria-pressed') === 'false') await overlayToggle.click()
  const replayStep = plannerPage.locator('[data-plan-step=critical] [data-plan-node]').first()
  const replayId = await replayStep.getAttribute('data-plan-node')
  await replayStep.click()
  await plannerPage.locator('.node.focused[data-node="' + replayId + '"][data-planner-node=critical]').waitFor()
  await pathEdge.waitFor({ state: 'attached' })
  await plannerPage.locator('.mobile-companion-bar').waitFor()
  assert.equal(await plannerPage.locator('.planner-target-pill:visible').count(), 0)
  await plannerPage.locator('.mobile-companion-bar button').first().click()
  await plannerPage.getByRole('button', { name: 'Hide replay route' }).waitFor()
  await plannerPage.setViewportSize({ width: 1440, height: 900 })
  // The same target needs no earlier route checks when starting inside Misae's chapter.
  await plannerPage.goto(url + '/en/guide/misae?node=misae_0060')
  await plannerPage.locator('.companion-btn').click()
  await changeTarget.click()
  await plannerPage.getByRole('button', { name: /^Endings/ }).click()
  await pick('misae_0140')
  await plannerPage.locator('[data-plan-from-card]').click()
  await plannerPage.locator('.planner-panel[data-plan-status=reachable]').waitFor()
  assert.equal(await banner.innerText(), 'Follow these 2 key choices to reach this target')
  assert.equal(await freeNote.count(), 1)
  assert.equal(await notes.count(), 0)
  await decisions.first().locator('input').check()
  await plannerPage.reload()
  await plannerPage.locator('.companion-btn').click()
  assert.equal(await banner.innerText(), 'Follow these 2 key choices to reach this target')
  assert.equal(await decisions.first().locator('input').isChecked(), true)
  await plannerPage.locator('.planner-clear-overlay').click()
  await changeTarget.click()
  assert.deepEqual(await plannerPage.evaluate(() => JSON.parse(localStorage.getItem('clannad:plannerHistory')!)), {})
  await pick('misae_0150')
  await active.getByText('Start: April 14', { exact: true }).waitFor()
  assert.equal(await active.locator('[data-plan-from-title]').count(), 0)
  assert.equal(await overlayToggle.getAttribute('aria-pressed'), 'true')
  await pill.waitFor()
  await plannerPage.locator('[data-plan-from-card]').click()
  const recommended = plannerPage.locator('[data-plan-step=recommended]')
  assert.deepEqual(await recommended.locator('a').evaluateAll(links => links.map(a => a.getAttribute('href'))), [
    '/en/guide/misae?node=misae_0070',
    '/en/guide/misae?node=misae_0130',
  ], 'Only the planned choice is a quick jump')
  await recommended.locator('[data-plan-node=misae_0130]').click()
  await plannerPage.locator('.node.focused[data-node=misae_0130][data-planner-node=critical]').waitFor()
  await plannerPage.locator('[data-plan-from-title]').click()
  await plannerPage.setViewportSize({ width: 320, height: 640 })
  for (const [locale, title] of [['en', 'My Guide'], ['zh', '我的攻略'], ['ja', '攻略ナビ']]) {
    await plannerPage.goto(url + '/' + locale + '/guide/public/apr-14')
    await plannerPage.locator('.companion-btn').click()
    await changeTarget.click()
    await pick('misae_0140')
    await plannerPage.getByRole('heading', { name: title }).waitFor()
    assert.equal(await banner.innerText(), locale === 'en' ? conditionalLabel
      : locale === 'zh' ? '按以下 34 个关键选项推进（需留意附加条件）' : '以下の34個の選択で進行（追加条件あり）')
    assert.ok(await plannerPage.evaluate(() => {
      const contents = document.querySelector<HTMLElement>('.companion-panel')!.parentElement!
      return document.documentElement.scrollWidth <= 320 && contents.scrollWidth <= contents.clientWidth
    }), 'companion fits at 320px in ' + locale)
  }
  await plannerPage.setViewportSize({ width: 1440, height: 900 })
  await plannerPage.goto(url + '/zh/guide/public/apr-20?node=apr20_0210')
  await plannerPage.locator('.companion-btn').click()
  await active.locator('[data-plan-node=apr20_0230]').waitFor()
  assert.equal(await active.locator('[data-plan-node=apr20_0130], [data-plan-node=apr21_0640]').count(), 0)
  for (const id of ['apr16_0430', 'apr20_0230']) {
    const row = decisions.filter({ has: plannerPage.locator('[data-plan-node=' + id + ']') })
    assert.match(await row.locator('[data-plan-conditional]').innerText(), /未出现可继续，无需读档/)
  }
  assert.equal((await active.locator('[data-plan-node=apr20_0230]').innerText()).trim(), '拒绝')
  await notes.locator('summary').click()
  assert.deepEqual(await notes.locator('h4').allTextContents(), ['本方案假设'])
  await active.locator('[data-plan-from-card]').click()
  const unanswered = active.locator('label:has([data-plan-history]) > span:first-child')
  await unanswered.first().waitFor()
  const labels = await unanswered.allTextContents()
  assert.ok(labels.includes('4月18日 · 宿舍走廊遇见美佐枝'))
  assert.ok(labels.every(label => /^4月\d+日 · .+/.test(label)), labels.join(', '))
  await active.locator('[data-plan-history=apr18_0860]').selectOption('apr18_0870')
  await active.getByText('你已确认的选择').waitFor()
  await active.locator('[data-plan-from-title]').click()
  await plannerPage.goto(url + '/en')
  const resume = plannerPage.locator('.home-continue-link')
  assert.match(await resume.innerText(), /Resume plan.*Misae/)
  await resume.click()
  await plannerPage.locator('[data-active-target=misae_0140]').waitFor()
  assert.deepEqual(plannerErrors, [])
  await plannerPage.setViewportSize({ width: 390, height: 844 })
  await plannerPage.goto(url + '/en/guide/public/apr-20?node=apr20_0410')
  await plannerPage.locator('.lang select:enabled').waitFor()
  await plannerPage.locator('.companion-btn').click()
  await plannerPage.locator('[data-plan-step=critical] [data-plan-node]').first().click()
  await plannerPage.locator('.mobile-companion-bar button').last().click()
  await plannerPage.goBack()
  await plannerPage.locator('.drawer .replay').waitFor()
  await plannerPage.goto(url + '/en/guide/tomoyo')
  await plannerPage.locator('.companion-btn').click()
  await changeTarget.click()
  const chapterGoals = plannerPage.locator('[data-chapter-goals]')
  await chapterGoals.locator('[data-entry-target=tomoyo_0950]').waitFor()
  await chapterGoals.locator('[data-entry-target=tomoyo_0930]').waitFor()
  assert.match(await chapterGoals.innerText(), /Followed by Tomoyo’s Good Ending/)
  await chapterGoals.locator('[data-here-target=tomoyo_0940]').click()
  await active.locator('[data-plan-history]').first().waitFor()
  assert.equal(await banner.innerText(), 'Confirm earlier choices in this run')
  await active.locator('[data-plan-from-title]').click()
  await active.locator('[data-plan-step=critical] [data-plan-node=apr16_0430]').waitFor()
  await plannerPage.close()

  const resumePage = await browser.newPage({ viewport: { width: 1440, height: 900 }, reducedMotion: 'reduce' })
  const historyLabels = resumePage.locator('label:has([data-plan-history]) > span:first-child')
  await resumePage.goto(url + '/zh/guide/public/apr-21?node=apr21_0060')
  await resumePage.locator('.companion-btn').click()
  await resumePage.locator('[data-pick-target=sunohara_0560]').click()
  await resumePage.locator('[data-plan-from-card]').click()
  await historyLabels.first().waitFor()
  assert.equal(await resumePage.locator('[data-plan-history=apr21_0030]').count(), 0)
  await resumePage.goto(url + '/zh/guide/public/apr-21?node=apr21_0371')
  await resumePage.locator('.companion-btn').click()
  await resumePage.locator('[data-plan-from-card]').click()
  await resumePage.locator('[data-plan-history=apr21_0030]').waitFor()
  assert.ok((await historyLabels.allTextContents()).includes('4月21日 · 已进入渚线或风子线 → 是'))
  await resumePage.close()

  assert.deepEqual(externalFontRequests, [], 'Must make zero Google Fonts network requests')
  assert.deepEqual(errors, [])
  assert.ok(
    !consoleErrors.some((message) => /hydrat/i.test(message)),
    'Hydration errors: ' + consoleErrors.filter((message) => /hydrat/i.test(message)).join('\n'),
  )
  console.log(
    'Normal flows passed: SSR entry, hydration, routing, search, progress, language switch, comments, options, menus/variants, assets, browser back/forward, target planner and mobile layout.',
  )
  await checkPwaBrowser(browser, url)
} finally {
  await browser?.close()
  worker?.stop()
}
