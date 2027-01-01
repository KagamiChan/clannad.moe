import { loadGuide } from '../scripts/planner/guide-loader.ts'
import { nodeIndex } from './helpers.ts'
import { test, expect } from './fixtures.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('first search loads only the active index and restores visited cards', async ({
  page,
  guide,
  companion,
  search,
}) => {
  const searchIndexRequests: string[] = []
  page.on('request', (request) => {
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
  const query = nodeIndex('zh').nagisa_0300.text
  await search.query(query)
  const firstResult = search.options.filter({ hasText: query })
  await expect(firstResult.first().locator('.cvg-event-icon').first()).toBeVisible()
  await expect(firstResult.first().locator('.cvg-route-icon')).toBeVisible()
  await firstResult.first().click()
  await expect(guide.drawer.locator('.drawer-title')).toHaveText(query)
  await expect(guide.drawer.locator('[data-note] h3').first()).toHaveText(/\S/)
  expect(new URL(page.url()).searchParams.get('node')).toBe('nagisa_0300')
  expect(searchIndexRequests, 'First search loads only the active locale').toEqual(['zh'])
  await expect(page.locator('.eventflags')).toHaveCount(2)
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
  await companion.open('progress')
  await expect(companion.panel.getByRole('spinbutton')).toHaveCount(0)
  await expect(companion.panel.getByRole('checkbox')).toHaveCount(0)
  await guide.closeDrawer()
})

test('keyboard search handles multiple terms, caps results and opens ordered paths', async ({
  page,
  guide,
  search,
}) => {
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
  await expect(page.locator('.results > small')).toContainText('60')
  await search.query('zzzz-no-match')
  await expect(page.locator('.results .empty')).toBeVisible()

  // An ordered multi-step path keeps every step on its openable parent.
  await search.query(nodeIndex('zh').nagisa_0300.text)
  await search.options.first().click()
  await expect(page.locator('.choice').first()).toBeVisible()
  await expect(guide.drawer.locator('.choice')).toHaveCount(4)
  expect(await guide.drawer.locator('.choices > span > [aria-hidden]').allInnerTexts()).toEqual(['→', '→'])
  await expect(guide.drawer.locator('.eventflags')).toHaveCount(2)
  await expect(guide.drawer.locator('[title*="原版箭头"], .choice[title]')).toHaveCount(0)
  await guide.closeDrawer()
  const pathParent = guide.chartCard('nagisa_0300')
  await expect(pathParent).toBeVisible()
  await expect(
    pathParent.locator('.node-actions button.comment'),
    'A multi-step path keeps its note on the parent',
  ).toHaveCount(1)
  await expect(pathParent.locator('.node-event'), 'A multi-step event badge stays on the parent').toHaveCount(1)

  await guide.gotoChapter('zh', 'public/apr-15')
  await expect(guide.chartCard('apr15_0110')).toBeVisible()
  await expect(guide.chartCard('apr15_0110').locator('.node-event').first()).toBeVisible()
  await expect(
    page.locator('[data-node="apr15_0120"] .node-event'),
    'The first step alone must not carry the path badges',
  ).toHaveCount(0)
})

test('locale changes preserve progress, search ranking, IME and keyboard selection', async ({
  page,
  guide,
  search,
}) => {
  const searchIndexRequests: string[] = []
  page.on('request', (request) => {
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
  await expect(page.locator('html')).toHaveAttribute('lang', 'en')
  await guide.closeDrawer()
  const enSearch = page.getByRole('combobox', { name: 'Search the guide' })
  const enSearchRequests = searchIndexRequests.length
  await page.locator('body').dispatchEvent('keydown', { key: 'k', ctrlKey: true, keyCode: 229 })
  await expect(enSearch).toHaveCount(0)
  await page.keyboard.press('Control+k')
  await expect(enSearch).toBeFocused()
  await enSearch.fill('伊吹風子 massage her nose')
  const mixedResult = search.options.filter({ hasText: nodeIndex('en').fuuko_0800.text })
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
  const commonRoute = loadGuide().chunkValues('en', 'core')['route.public.label']
  const april26 = nodeIndex('en').apr26_0010.text
  await enSearch.fill(nodeIndex('en').apr26_0140.text.replace('’', "'"))
  const endings = search.options
    .filter({ has: page.locator('.result-text', { hasText: nodeIndex('en').apr26_0140.text }) })
    .filter({ has: page.locator('.result-context', { hasText: commonRoute + ' · ' + april26 }) })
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
  await expect(enSearch).toHaveAttribute('aria-activedescendant', firstMatchId)
  await enSearch.press('ArrowDown')
  await expect(selected).not.toHaveAttribute('id', firstMatchId)
  await enSearch.press('ArrowUp')
  await expect(selected).toHaveAttribute('id', firstMatchId)
  await enSearch.press('Escape')
  await enSearch.fill('Fuko')
  const titles = page.locator('.results .result-text')
  await expect(search.options.first().locator('.cvg-route-icon')).toBeVisible()
  const route = await titles.first().innerText()
  const rankedFirst = await titles.nth(1).innerText()
  await page.getByLabel('Sort results').selectOption('story')
  await expect(titles.first()).toHaveText(route)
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
  await expect(page).toHaveURL('/ja/guide/public/apr-20')
  await guide.openNode('apr20_0360')
  await expect(page.locator('.drawer-title')).toBeVisible()
  await expect(page.locator('[data-node=apr20_0360].visited')).toBeVisible()
  await expect(guide.drawer.locator('input[type=checkbox]')).toHaveCount(0)
  await guide.closeDrawer()
  await search.open()
  const jaSearch = page.getByRole('combobox', { name: '攻略を検索' })
  const choice = nodeIndex('ja').fuuko_0800.text
  await jaSearch.fill(choice)
  const japaneseOption = search.options.filter({ hasText: choice })
  await expect(japaneseOption).toBeVisible()
  await expect(jaSearch).not.toHaveAttribute('aria-activedescendant')
  await jaSearch.press('ArrowDown')
  await expect(japaneseOption).toHaveAttribute('aria-selected', 'true')
  await jaSearch.press('Enter')
  await expect(page).toHaveURL('/ja/guide/fuuko?node=fuuko_0800')
  await expect(guide.drawer.locator('li[aria-current=true]')).toBeVisible()
  await guide.switchLanguage('zh-CN')
  expect(new URL(page.url()).searchParams.get('node')).toBe('fuuko_0800')
})

test.describe(() => {
  test.use({ javaScriptEnabled: false, extraHTTPHeaders: { Cookie: 'clannad:lang=ja', 'Accept-Language': 'zh-CN' } })

  test('chapter navigation without JavaScript', async ({ page, guide }) => {
    await page.goto('/en/guide/public/apr-20')
    await expect(page.locator('html')).toHaveAttribute('lang', 'en')
    await guide.reading.locator('summary').click()
    const reading = guide.reading
    const transition = reading.locator('a[href="/en/guide/kotomi#kotomi_0010"]')
    await transition.click()
    await expect(page).toHaveURL('/en/guide/kotomi#kotomi_0010')
    const target = reading.locator('#kotomi_0010:target')
    await expect(target.locator('h2')).toBeVisible()
    await expect(target.locator('a[data-chart]')).toHaveAttribute('href', '#kotomi_0010')
    await page.goto('/en/guide/intro')
    await page.goto('/en/guide/kotomi#kotomi_0010')
    await expect(target).toBeVisible()
  })
})

test('aggregate achievement search opens Route Plan with target selection without jumping to a card', async ({
  page,
  guide,
  companion,
  search,
}) => {
  await guide.gotoChapter('en', 'public/apr-14')
  const url = page.url()
  await search.open()
  await search.query('CLANNAD')
  await expect(search.options.first().locator('.result-context')).toContainText('Route Plan')
  await search.input.press('Enter')
  await expect(companion.tab('plan')).toHaveAttribute('aria-selected', 'true')
  const active = companion.panel.locator('[data-active-target="ACH_SCENARIO_CLEAR"]')
  await expect(active).toBeVisible()
  await expect(active.locator('[data-achievement-summary]')).toBeVisible()
  await expect(page).toHaveURL(url)

  // Selecting the same aggregate achievement while browsing targets exits picker mode.
  await companion.change.click()
  await expect(active).toHaveCount(0)
  await search.open()
  await search.query('CLANNAD')
  await search.input.press('Enter')
  await expect(active).toBeVisible()
  await expect(active.locator('[data-achievement-summary]')).toBeVisible()
  await expect(page).toHaveURL(url)

  // Selecting an aggregate achievement clears any active route target overlay.
  await companion.change.click()
  await companion.panel.locator('[data-category=ending]').click()
  await companion.panel.locator('[data-pick-target]').first().click()
  await expect(page.locator('.companion-active-dot')).toHaveCount(1)
  await search.open()
  await search.query('CLANNAD')
  await search.input.press('Enter')
  await expect(active).toBeVisible()
  await expect(active.locator('[data-achievement-summary]')).toBeVisible()
  await expect(page.locator('.companion-active-dot')).toHaveCount(0)
  await expect(page).toHaveURL(url)
})

for (const [lang, alias, title] of [
  ['zh', '小游戏', '光荣的古河烘焙师！'],
  ['en', 'minigame', 'The glorious Furukawa Bakers!'],
  ['ja', 'ミニゲーム', '栄光の古河ベイカーズ！'],
]) {
  test(`minigame alias and Steam title in ${lang}`, async ({ page, guide, search }) => {
    await guide.gotoChapter(lang, 'intro')
    await search.open()
    await search.query(alias)
    await search.options.first().click()
    await expect(page).toHaveURL('/' + lang + '/guide/gunfight?node=gunfight_0760')
    await guide.closeDrawer()
    await search.open()
    await search.query(title)
    await search.options.first().click()
    await expect(page).toHaveURL('/' + lang + '/guide/gunfight?node=gunfight_0760')
  })
}

test('search explains match modes and lets an empty AND search recover with OR', async ({ page, guide, search }) => {
  await guide.gotoChapter('en', 'public/apr-20')
  await search.open()
  const dialog = page.getByRole('dialog')
  await expect(dialog.locator('p:has(+ p)')).toHaveText(/\S/)
  await expect(dialog.getByText(/site:clannad\.moe/)).toBeVisible()
  const modes = dialog.getByRole('radiogroup', { name: 'Match mode' })
  const any = modes.getByRole('radio', { name: 'Any (OR)' })
  const all = modes.getByRole('radio', { name: 'All (AND)' })
  await expect(any).toBeChecked()
  await all.click()
  await expect(all).toBeChecked()
  await any.click()
  await search.query('Fuko zzzqxwxyz')
  await expect(search.options.first()).toBeVisible()
  await all.click()
  await dialog.locator('.results button').click()
  await expect(any).toBeChecked()
  await expect(search.input).toBeFocused()
  await expect(search.options.first()).toBeVisible()
})
