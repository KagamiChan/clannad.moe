import { test, expect } from './fixtures.ts'
import { waitForHydration, nodeIndex, exportNode, assertWordingInOrder } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('first search loads only the active index and restores visited cards', async ({ page, guide, companion, search }) => {
  const searchIndexRequests: string[] = []
  page.on('request', request => {
    const reqUrl = request.url()
    const searchLocale = /guide-search-(en|ja|zh)[-.]/.exec(reqUrl)?.[1]
    if (searchLocale) searchIndexRequests.push(searchLocale)
  })
  await page.goto('/zh/guide/public/apr-14')
  await expect(page.locator('.node').first()).toBeVisible()
  // Hydration is active: a search performed immediately after the cards
  // appear opens a drawer without waiting for a client-side data fetch.
  expect(searchIndexRequests, 'Guide startup keeps all search indexes lazy').toEqual([])
  await search.open()
  await search.query('找篮球队友：新楼还是旧楼')
  const firstResult = page.getByRole('option', { name: /找篮球队友：新楼还是旧楼/ })
  await expect(firstResult.first().locator('.cvg-event-icon').first()).toBeVisible()
  await expect(firstResult.first().locator('.cvg-route-icon')).toBeVisible()
  await search.pick('nagisa_0300', /找篮球队友：新楼还是旧楼/)
  await expect(page.getByRole('heading', { name: '找篮球队友：新楼还是旧楼', exact: true })).toBeVisible()
  await expect(guide.drawer.locator('[data-note] h3').first()).toHaveText(/^注释 · .+/)
  expect(new URL(page.url()).searchParams.get('node')).toBe('nagisa_0300')
  expect(searchIndexRequests, 'First search loads only the active locale').toEqual(['zh'])
  await expect(page.locator('.eventflags')).toHaveCount(2)
  const brokenIcons = await page.evaluate(async () => {
    const results = await Promise.all(
      [...document.images].map(async img => {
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
  expect(brokenIcons, 'Icon images must decode').toEqual([])

  // Existing progress still renders, but the detail drawer cannot edit it.
  const visitedUrl = page.url()
  await expect(guide.drawer.locator('input[type=checkbox]')).toHaveCount(0)
  await companion.seedProgress(['nagisa_0300', 'apr20_0360'])
  await expect(page.locator('.drawer-title')).toBeVisible()
  await expect(page.locator('[data-node=nagisa_0300].visited')).toBeVisible()
  await expect(page).toHaveURL(visitedUrl)
  await expect(guide.drawer.locator('input[type=checkbox]')).toHaveCount(0)
  await guide.closeDrawer()
  await companion.open()
  await companion.tab('progress').click()
  await page.getByLabel('当前光玉数', { exact: true }).fill('1')
  await guide.closeDrawer()
})

test('keyboard search handles multiple terms, caps results and opens ordered paths', async ({ page, guide, search }) => {
  await guide.gotoChapter('zh', 'public/apr-20')
  await expect(page.locator('.node').first()).toBeVisible()
  await expect(page.locator('.tools > :not(.chapter-reading)')).toHaveCount(0)
  await page.getByRole('button', { name: '适宽', exact: true }).click()
  // Search: case-insensitive, multi-term, cap and empty state.
  await page.keyboard.press('/')
  await search.query('true ending')
  await expect(page.locator('.results > small')).toBeVisible()
  await expect(search.results).toHaveJSProperty('tabIndex', 0)
  await expect(search.options.first(), 'Case-insensitive search').toBeVisible()
  await search.query('风子 升级')
  await expect(search.options.first(), 'Multi-term search').toBeVisible()
  await search.query('风子')
  await expect(search.options, 'Result list cap').toHaveCount(60)
  await expect(page.locator('.results > small')).toHaveText(/显示前 60 条/, { useInnerText: true })
  await search.query('zzzz-no-match')
  await expect(page.locator('.results .empty')).toBeVisible()

  // An ordered multi-step path keeps every step on its openable parent.
  await search.query('找篮球队友：新楼还是旧楼')
  await search.options.first().click()
  await expect(page.locator('.choice').first()).toBeVisible()
  await expect(guide.drawer.locator('.choice')).toHaveCount(4)
  expect(await guide.drawer.locator('.choices [aria-hidden]').allInnerTexts()).toEqual(['→', '→'])
  await expect(guide.drawer.locator('.eventflags')).toHaveCount(2)
  await expect(guide.drawer.locator('[title*="原版箭头"], .choice[title]')).toHaveCount(0)
  await guide.closeDrawer()
  const pathParent = guide.chartCard('nagisa_0300')
  await expect(pathParent).toBeVisible()
  await expect(pathParent.locator('.node-actions button.comment'), 'A multi-step path keeps its note on the parent').toHaveCount(1)
  await expect(pathParent.locator('.node-event'), 'A multi-step event badge stays on the parent').toHaveCount(1)

  await guide.gotoChapter('zh', 'public/apr-15')
  await expect(guide.chartCard('apr15_0110')).toBeVisible()
  await expect(guide.chartCard('apr15_0110').locator('.node-event').first()).toBeVisible()
  await expect(
    page.locator('[data-node="apr15_0120"] .node-event'),
    'The first step alone must not carry the path badges',
  ).toHaveCount(0)
})

test('choice links follow localized Markdown order and canonical targets', async ({ page, guide, origin: url }) => {
  // Choice-path links keep their order and canonical labels across locale changes.
  await guide.gotoChapter('zh', 'public/apr-17', 'apr17_0450')
  const links = guide.drawer.locator('a.choice')
  await expect(links.first()).toBeVisible()
  const targets = ['apr17_0460', 'apr17_0490', 'apr17_0530']
  for (const locale of ['zh', 'en', 'ja']) {
    if (locale !== 'zh') await guide.switchLanguage(locale)
    const index = nodeIndex(locale)
    const labels = targets.map(id => index[id].text)
    const markdown = await exportNode(url, '/' + locale + '/guide-markdown/public/apr-17', 'apr17_0450')
    expect(markdown.replace(/\[([^\]]+)\]\(https:[^)]+\)/g, '$1').includes(labels.join(' → '))).toBeTruthy()
    expect(await links.allInnerTexts()).toEqual(labels)
    expect(
      await links.evaluateAll(anchors => anchors.map(a => new URL((a as HTMLAnchorElement).href).searchParams.get('node'))),
    ).toEqual(targets)
    expect((await guide.drawer.locator('.choices').innerText()).replace(/\s/g, '')).toBe(labels.join('→').replace(/\s/g, ''))
  }
  await guide.switchLanguage('zh-CN')
  await links.nth(2).click()
  await expect(page.getByRole('heading', { name: nodeIndex('zh')[targets[2]].text })).toBeVisible()
  expect(new URL(page.url()).searchParams.get('node')).toBe(targets[2])

  // A cross-section direct choice token still lands on its canonical card.
  await guide.gotoChapter('zh', 'public/apr-17', 'apr17_0360')
  await expect(guide.drawer.locator('[data-note]').getByText('注释 · 与风子相遇（风子线保留版）')).toBeVisible()
  await guide.drawer.locator('.token-ref').filter({ hasText: '古河想重建演剧部' }).first().click()
  await expect(page.getByRole('heading', { name: '古河想重建演剧部' })).toBeVisible()
  await expect(page).toHaveURL(/\/zh\/guide\/public\/apr-16(\?|$)/)
  expect(new URL(page.url()).searchParams.get('node')).toBe('apr16_0410')
  await guide.closeDrawer()
})

test('locale changes preserve progress, search ranking, IME and keyboard selection', async ({ page, guide, search }) => {
  const searchIndexRequests: string[] = []
  page.on('request', request => {
    const reqUrl = request.url()
    const searchLocale = /guide-search-(en|ja|zh)[-.]/.exec(reqUrl)?.[1]
    if (searchLocale) searchIndexRequests.push(searchLocale)
  })
  await page.addInitScript(() => localStorage.setItem('clannad:progress', '["apr20_0360"]'))
  await guide.gotoChapter('zh', 'public/apr-20', 'apr20_0360')
  await expect(page.locator('.node').first()).toBeVisible()
  await expect(page.locator('[data-node=apr20_0360].visited')).toBeVisible()
  await guide.switchLanguage('en')
  await expect(page).toHaveURL('/en/guide/public/apr-20?node=apr20_0360')
  await expect(page.locator('.drawer-title')).toBeVisible()
  await expect(page.locator('[data-node=apr20_0360].visited')).toBeVisible()
  await expect(guide.drawer.locator('input[type=checkbox]')).toHaveCount(0)
  await expect(page.locator('.chapter h1')).toHaveText(/April 20/, { useInnerText: true })
  await guide.closeDrawer()
  const enSearch = page.getByRole('combobox', { name: 'Search the guide' })
  const enSearchRequests = searchIndexRequests.length
  await page.locator('body').dispatchEvent('keydown', { key: 'k', ctrlKey: true, keyCode: 229 })
  await expect(enSearch).toHaveCount(0)
  await page.keyboard.press('Control+k')
  await expect(enSearch).toBeFocused()
  await enSearch.fill('伊吹風子 massage her nose')
  const mixedResult = page.getByRole('option', { name: /Massage her nose.*Fuko Ibuki.*April 30/ })
  await expect(mixedResult).toBeVisible()
  expect(searchIndexRequests.slice(enSearchRequests), 'Mixed query loads no alternate index').toEqual(['en'])
  await enSearch.dispatchEvent('keydown', { key: 'Enter', isComposing: true })
  await enSearch.dispatchEvent('keydown', { key: 'Escape', isComposing: true })
  // WebKit can report the IME confirmation after compositionend.
  await enSearch.dispatchEvent('keydown', { key: 'Enter', isComposing: false, keyCode: 229 })
  await enSearch.dispatchEvent('keydown', { key: 'Escape', isComposing: false, keyCode: 229 })
  await expect(enSearch).toHaveValue('伊吹風子 massage her nose')
  await enSearch.press('ArrowDown')
  await expect(mixedResult).toHaveAttribute('aria-selected', 'true')
  await enSearch.press('Escape')
  await expect(search.results).toBeHidden()
  await expect(enSearch).toHaveValue('')
  await enSearch.fill("Nagisa's Bad Ending")
  const endings = search.options
    .filter({
      has: page.locator('.result-text', { hasText: /^Nagisa’s Bad Ending$/ }),
    })
    .filter({ hasText: 'Common Route · April 26' })
  await expect(endings.nth(1)).toBeVisible()
  await expect(endings).toHaveCount(2)
  expect(new Set(await endings.allInnerTexts()).size).toBe(2)
  expect(new Set(await endings.locator('.result-context').allInnerTexts()).size).toBe(2)
  await page.getByRole('button', { name: 'Clear search' }).click()
  await expect(enSearch).toBeVisible()
  await expect(enSearch).toHaveValue('')
  await page.getByRole('button', { name: 'Close search' }).click()
  await expect(enSearch).toBeHidden()
  await search.open()
  await enSearch.fill('massage her')
  const selected = page.locator('.results [role=option][aria-selected=true]')
  await enSearch.press('ArrowDown')
  const firstMatchId = (await selected.getAttribute('id'))!
  await enSearch.press('ArrowDown')
  await expect(selected).not.toHaveAttribute('id', firstMatchId)
  await enSearch.press('ArrowUp')
  await expect(selected).toHaveAttribute('id', firstMatchId)
  await enSearch.press('Escape')
  for (const [query, expected] of [
    ['Fuko', 'Fuko'],
    ['Just leave it', 'Just leave it'],
    ['Massage her nose', 'Massage her nose'],
  ]) {
    await enSearch.fill(query)
    await expect(page.locator('.results > small')).toBeVisible({ timeout: 30000 })
    await expect(search.options.first(), 'English search: ' + query).toBeVisible()
    await expect(search.results).toHaveText(new RegExp(expected), { useInnerText: true })
  }
  await enSearch.fill('Fuko')
  const titles = page.locator('.results .result-text')
  await expect(titles.first()).toHaveText('Fuko Ibuki', { useInnerText: true })
  const rankedFirst = await titles.nth(1).innerText()
  await page.getByLabel('Sort results').selectOption('story')
  await expect(titles.first()).toHaveText('Fuko Ibuki', { useInnerText: true })
  await expect(titles.nth(1)).not.toHaveText(rankedFirst, { useInnerText: true })
  await page.getByLabel('Sort results').selectOption('relevance')
  await page.getByRole('button', { name: 'Group by route' }).click()
  await expect(page.locator('.result-group').nth(1)).toBeAttached()
  await page.getByLabel('Card kind').selectOption('event')
  await expect(search.results.locator('[data-card-kind=event]').first()).toBeVisible()
  await expect(page.locator('.results [data-card-kind]:not([data-card-kind=event])')).toHaveCount(0)
  await enSearch.press('Escape')
  await enSearch.press('Escape')
  await expect(enSearch).toBeHidden()
  await guide.switchLanguage('ja')
  await expect(page.locator('.chapter h1')).toHaveText(/4月20日/, { useInnerText: true })
  await guide.openNode('apr20_0360')
  await expect(page.locator('.drawer-title')).toBeVisible()
  await expect(page.locator('[data-node=apr20_0360].visited')).toBeVisible()
  await expect(guide.drawer.locator('input[type=checkbox]')).toHaveCount(0)
  await guide.closeDrawer()
  await search.open()
  const jaSearch = page.getByRole('combobox', { name: '攻略を検索' })
  for (const query of ['風子', '鼻を揉む']) {
    await jaSearch.fill(query)
    await expect(page.locator('.results > small')).toBeVisible({ timeout: 30000 })
    await expect(search.options.first(), 'Japanese search: ' + query).toBeVisible()
  }
  await jaSearch.fill('はなをもむ')
  const reading = page.getByRole('option', { name: /鼻を揉む.*伊吹風子.*4月30日/ })
  await expect(reading).toBeVisible()
  await jaSearch.press('ArrowDown')
  await expect(reading).toHaveAttribute('aria-selected', 'true')
  await jaSearch.press('Enter')
  await expect(page).toHaveURL('/ja/guide/fuuko?node=fuuko_0800')
  await expect(guide.drawer.getByText('鼻を揉む', { exact: true }).first()).toBeVisible()
  await guide.switchLanguage('zh-CN')
  expect(new URL(page.url()).searchParams.get('node')).toBe('fuuko_0800')
})

test.describe(() => {
  test.use({ javaScriptEnabled: false, extraHTTPHeaders: { Cookie: 'clannad:lang=ja', 'Accept-Language': 'zh-CN' } })

  test('chapter links and upstream menu context without JavaScript', async ({ page, guide }) => {
    await page.goto('/en/guide/public/apr-20')
    await expect(page.locator('html')).toHaveAttribute('lang', 'en')
    await page.getByText('Read the chapter as text', { exact: true }).click()
    const reading = guide.reading
    await expect(reading.getByRole('heading', { name: 'Committed to Kotomi’s route' })).toBeVisible()
    const transition = reading.locator('a[href="/en/guide/kotomi#kotomi_0010"]')
    await transition.click()
    await expect(page).toHaveURL('/en/guide/kotomi#kotomi_0010')
    await expect(page.locator('.chapter-reading #kotomi_0010 h2')).toBeVisible()
    for (const lang of ['zh', 'en', 'ja']) {
      const index = nodeIndex(lang)
      const heading = (id: string) => reading.locator('#' + id + ' h2').textContent()
      const link = (id: string, target: string) => reading.locator('#' + id + ' a[href$="#' + target + '"]').textContent()
      await page.goto('/' + lang + '/guide/public/apr-16')
      expect(await heading('apr16_0110')).not.toBe(await heading('apr16_0320'))
      expect(await link('apr16_0110', 'apr16_0130')).toBe(await heading('apr16_0130'))
      expect(await heading('apr16_0130')).not.toBe(index.apr16_0130.text)
      await page.goto('/' + lang + '/guide/fuuko')
      for (const [option, parent] of [
        ['fuuko_1480', 'fuuko_1450'],
        ['fuuko_1490', 'fuuko_1460'],
      ]) {
        expect((await heading(option))?.includes(index[parent].text)).toBeTruthy()
      }
      await page.goto('/' + lang + '/guide/after-story')
      for (const [answer, target, outcome] of [
        ['after_story_1380', 'after_story_1400', 'after_story_1430'],
        ['after_story_1390', 'after_story_1440', 'after_story_1500'],
      ])
        expect((await link(answer, target))?.includes(index[outcome].text)).toBeTruthy()
      await page.goto('/' + lang + '/guide/kotomi')
      const checklist = reading.locator('#kotomi_0650 [data-group=checklist] li').first()
      for (const day of ['15', '16']) {
        const labels = await checklist.locator('a[href*="/apr-' + day + '#"]').allTextContents()
        expect(labels.length).toBe(2)
        expect(labels.every(label => label.includes(day))).toBeTruthy()
      }
      await page.goto('/' + lang + '/guide/public/apr-20')
      const endings = reading.locator('li[id]:has(ul a[href$="#apr20_0370"]):has(ul a[href$="#apr20_0800"])')
      const labels =
        lang === 'zh' ? ['1 重来', '2 放弃'] : lang === 'ja' ? ['1 リトライ', '2 もうやめる'] : ['1 Retry', '2 Give up']
      await expect(endings).toHaveCount(11)
      for (const ending of await endings.all()) {
        const choices = ending.locator('ul li')
        expect((await choices.allTextContents()).map(value => value.split(' · ')[0])).toEqual(labels)
        expect(await choices.locator('a').evaluateAll(links => links.map(link => (link as HTMLAnchorElement).hash))).toEqual([
          '#apr20_0370',
          '#apr20_0800',
        ])
      }
      for (const [day, nodes] of [
        ['15', ['0050']],
        ['21', ['0590']],
        ['23', ['0900', '0930']],
      ] as const) {
        await page.goto('/' + lang + '/guide/public/apr-' + day)
        for (const node of nodes) {
          const id = 'apr' + day + '_' + node
          const distinctPrompts = day === '21' ? lang !== 'zh' : day === '23' && lang === 'en'
          await expect(reading.locator('#' + id + ' > div > ol'), lang + ' ' + id).toHaveCount(distinctPrompts ? 2 : 1)
        }
      }
    }
  })
})

test('menu retry and exit actions match Markdown labels and anchors', async ({ page, guide, origin: url }) => {
  await guide.gotoChapter('zh', 'fuuko', 'fuuko_0190')
  await expect(page.locator('.node').first()).toBeVisible()
  await expect(guide.drawer.locator('.menu-choice').first()).toBeVisible()
  await expect(guide.drawer.locator('.menu-choice')).toHaveCount(5)
  const menuChoices = guide.drawer.locator('.menu-choice')
  await expect(menuChoices.nth(0)).toHaveText(/用鼻子喝饮料/, { useInnerText: true })
  await expect(menuChoices.nth(2)).toHaveText(/失败，返回本菜单/, { useInnerText: true })
  await expect(menuChoices.nth(2)).not.toHaveText(/前进\/达成/, { useInnerText: true })
  await expect(menuChoices.nth(2)).toHaveText(/重试：返回本菜单/, { useInnerText: true })
  await expect(menuChoices.nth(4)).toHaveText(/离开菜单/, { useInnerText: true })
  for (const [section, option, parent] of [
    ['public/apr-18', 'apr18_0430', 'apr18_0420'],
    ['public/apr-18', 'apr18_0450', 'apr18_0420'],
    ['gunfight', 'gunfight_0200', 'gunfight_0180'],
    ['gunfight', 'gunfight_0210', 'gunfight_0180'],
    ['nagisa', 'nagisa_0680', 'nagisa_0300'],
  ]) {
    const markdown = await exportNode(url, '/en/guide-markdown/' + section, option)
    assertWordingInOrder(markdown, ['Possible branches', 'Return to menu', '#' + parent + ')'])
  }
  const fuukoExport = await exportNode(url, '/zh/guide-markdown/fuuko', 'fuuko_0190')
  const choiceLabels = await menuChoices.locator('.menu-choice-text > span:first-of-type').allTextContents()
  assertWordingInOrder(fuukoExport, choiceLabels)
  for (const [index, outcome] of (await menuChoices.locator('small').allInnerTexts()).entries()) {
    const line = fuukoExport.split('\n').find(line => line.startsWith(index + 1 + '. ') && line.includes(choiceLabels[index]))
    expect(line?.includes(outcome), 'Outcome stays with its own numbered choice: ' + outcome).toBeTruthy()
    if (index < 2) {
      expect(
        line?.includes('条件性重试') && line.includes('/zh/guide-markdown/fuuko#fuuko_0190'),
        'Conditional retry stays scoped',
      ).toBeTruthy()
    }
  }
  await expect(menuChoices.locator('button')).toHaveCount(0)
  await guide.openNode('fuuko_0220')
  await expect(page).toHaveURL(/node=fuuko_0220/)
  await guide.gotoChapter('zh', 'fuuko', 'fuuko_0410')
  await expect(page.locator('.node').first()).toBeVisible()
  await expect(guide.drawer.locator('.retry-parent')).toBeVisible()
  await expect(guide.drawer.locator('.jump')).toHaveCount(0)
  await guide.drawer.locator('.retry-parent').click()
  await expect(page).toHaveURL(/node=fuuko_0190/)
})

test.describe(() => {
  test.use({ viewport: { width: 1440, height: 1000 } })

  for (const [lang, original, masked, ending, hidden, orb] of [
    ['zh', '诞生篇', '终盘篇章', '汐 Ending', 'AFTER STORY 隐藏结局', '后段光玉 A'],
    ['ja', '誕生編', '終盤エピソード', '汐エンド', 'AFTER STORY 隠しエンド', '後半の光の玉 A'],
    ['en', 'Birth arc', 'Late Arc', 'Ushio Ending', 'Hidden Ending', 'Late Orb A'],
  ]) {
    test(`shield masks chapter headings, ending links and search results in ${lang}`, async ({ page, guide, search }) => {
      const field = page.locator('[role=dialog] input[role=combobox]')
      const options = search.options
      const arcReading = guide.reading
      const arcHeading = arcReading.locator('#after_story_1610 h2')
      await guide.gotoChapter(lang, 'after-story')
      await expect(page.locator('.chapter h1')).toHaveText('AFTER STORY', { useInnerText: true })
      await expect(page.locator('.chapter-eyebrow')).toHaveCount(0)
      await waitForHydration(page)
      for (const [step, revealed] of [false, true, false].entries()) {
        if (step === 1) await page.locator('.spoiler-banner button').click()
        if (step === 2) await guide.toggleSpoilerShield()
        const expected = revealed ? original : masked
        await expect(guide.shield).toHaveAttribute('aria-pressed', String(!revealed))
        await expect(page.locator('.spoiler-banner')).toHaveCount(revealed ? 0 : 1)
        await expect(page.locator('[data-node=after_story_1610] .node-main strong')).toHaveText(expected, { useInnerText: true })
        await expect(arcHeading).toHaveText(expected)
        await guide.openNode('after_story_0640')
        const drawer = guide.drawer
        const link = drawer.locator('a[href*="after_story_1860"]')
        await expect(link).toHaveText(revealed ? ending : hidden, { useInnerText: true })
        if (!revealed) expect(!(await drawer.innerText()).includes(ending)).toBeTruthy()
        await drawer.locator('.close').click()
        await search.open()
        await field.fill(revealed ? ending : hidden)
        await expect(
          options
            .locator('.result-text')
            .filter({ hasText: revealed ? ending : hidden })
            .first(),
        ).toBeVisible()
        if (!revealed) {
          await field.fill(ending)
          await expect(options.first()).not.toBeAttached()
          await field.fill(orb)
          await expect(options.locator('.result-text').filter({ hasText: orb }).first()).toBeVisible()
        }
        await field.fill(expected)
        await expect(options.locator('.result-text').filter({ hasText: expected }).first()).toBeVisible()
        await expect(options.first().locator('.result-text')).toHaveText(expected)
        if (!revealed) {
          expect(!(await arcReading.textContent())?.includes(original)).toBeTruthy()
          expect(!(await options.allTextContents()).join(' ').includes(original)).toBeTruthy()
        }
        await field.press('Escape')
        await field.press('Escape')
      }
    })
  }

  test('shield protects grouped search, aliases, companion targets and orb sources', async ({ page, guide, companion, search }) => {
    await guide.gotoChapter('en', 'after-story')
    const field = page.locator('[role=dialog] input[role=combobox]')
    const options = search.options
    const arcReading = guide.reading
    await search.open()
    await field.fill('Late Orb B')
    const protectedPreview = options.locator('.result-snippet').filter({ hasText: /Late Orb B/ })
    await expect(protectedPreview.first()).toBeVisible()
    expect((await options.allTextContents()).join(' ')).not.toMatch(/(?:Naoyuki|Fuko|Kouko)’s Light Orb|Ushio/)
    await expect(options.locator('mark').first()).toHaveCSS('color', 'rgb(27, 43, 58)')
    await page.getByRole('button', { name: 'Group by route' }).click()
    await page.getByLabel('Sort results').selectOption('story')
    await field.fill('Ushio')
    await expect(options.first()).not.toBeAttached()
    await field.fill('Character B')
    await expect(options.locator('.result-snippet').filter({ hasText: 'Character B' }).first()).toBeVisible()
    expect((await options.allTextContents()).join(' ')).not.toMatch(/Ushio|汐/)
    for (const query of ['AFTERSTORY', 'Fūko', 'Ryo', 'Master']) {
      await field.fill(query)
      await expect(options.first()).toBeVisible()
    }
    await field.press('ArrowDown')
    await expect(field).toHaveAttribute('aria-activedescendant')
    await field.press('Escape')
    await field.press('Escape')
    await guide.language.selectOption('ja')
    await expect(page).toHaveURL('/ja/guide/after-story')
    await search.open()
    await field.fill('Master')
    await expect(options.filter({ hasText: '風子マスター' }).first()).toBeVisible()
    expect(await field.getAttribute('aria-activedescendant')).toBe(null)
    await field.press('Escape')
    await field.press('Escape')
    await guide.language.selectOption('en')
    await expect(page).toHaveURL('/en/guide/after-story')
    const shield = guide.shield
    const localReveals = companion.panel.getByRole('button', {
      name: /spoiler|reveal|hide orb sources/i,
      includeHidden: true,
    })
    await page.getByRole('button', { name: 'Turn off Spoiler Shield' }).click()
    await companion.open()
    await companion.pickTarget('fuuko_1860')
    await expect(page.locator('.planner-panel')).toHaveText(/Call out to Fuko in the hall/, { useInnerText: true })
    await shield.click()
    await expect(page.locator('.planner-panel')).not.toHaveText(/Call out to Fuko in the hall/, { useInnerText: true })
    await expect(localReveals).toHaveCount(0)
    expect((await arcReading.textContent()) ?? '').not.toMatch(/Ushio/)
    await companion.tab('progress').click()
    const orbList = page.locator('details').filter({ has: page.locator('[data-orb-source]') })
    await orbList.locator('summary').click()
    await expect(orbList.locator('[data-orb-source]')).toHaveCount(14)
    await expect(orbList).not.toHaveText(/Fuko’s Light Orb/, { useInnerText: true })
    await expect(localReveals).toHaveCount(0)
    await shield.click()
    await expect(orbList).toHaveText(/Fuko’s Light Orb/, { useInnerText: true })
    await expect(orbList).not.toHaveText(/Obtain /, { useInnerText: true })
    await shield.click()
    await expect(orbList).not.toHaveText(/Fuko’s Light Orb/, { useInnerText: true })
  })
})
