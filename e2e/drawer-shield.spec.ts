import { test, expect } from './fixtures.ts'
import { waitForHydration, nodeIndex, exportNode, assertWordingInOrder } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test('localized notes deduplicate dates and quote the correct menu and choice', async ({ page, guide }) => {
  const drawer = guide.drawer
  await guide.gotoChapter('ja', 'fuuko', 'fuuko_0190')
  await expect(drawer.locator('.menu-choice').first()).toBeVisible()
  await expect(drawer).not.toHaveText(/略去/, { useInnerText: true })
  await guide.gotoChapter('ja', 'nagisa', 'nagisa_1020')
  await expect(drawer).toContainText('4月29日')
  expect((await drawer.innerText()).match(/4月29日/g)?.length).toBe(1)
  await guide.toggleSpoilerShield()
  for (const lang of ['zh', 'en', 'ja']) {
    const index = nodeIndex(lang)
    const quote = (id: string) => (lang === 'en' ? '“' + index[id].text + '”' : '「' + index[id].text + '」')
    for (const [ending, menu, choice] of [
      ['fuuko_1860', 'fuuko_1450', 'fuuko_1480'],
      ['fuuko_1870', 'fuuko_1460', 'fuuko_1490'],
    ] as const) {
      await page.goto('/' + lang + '/guide/fuuko?node=' + ending)
      await expect(drawer.getByText(quote(menu)).filter({ hasText: quote(choice) })).toBeVisible()
    }
  }
})

test.describe(() => {
  test.use({ serviceWorkers: 'block' })

  test('Save-Data defers menus and indexes until requested', async ({ page, guide }) => {
    await page.addInitScript(() => Object.defineProperty(navigator, 'connection', { value: { saveData: true } }))
    let release = () => {}
    const held = new Promise<void>(resolve => {
      release = resolve
    })
    const requests: string[] = []
    await page.route(/\/assets\/(menus|node-index)-.*\.js$/, async route => {
      requests.push(route.request().url())
      await held
      await route.continue()
    })
    try {
      await page.goto('/en/guide/intro')
      await waitForHydration(page)
      await page.locator('.nav a[href="/en/guide/public/apr-14"]').click()
      const card = page.locator('[data-node=apr14_0020] .node-main')
      await expect(card).toBeVisible()
      expect(requests).toEqual([])
      await card.click()
      await expect(page.locator('.drawer-title')).toBeVisible()
      await expect(guide.drawer.locator('[data-slot=skeleton]').first()).toBeVisible()
      await guide.closeDrawer()
      await guide.openChapterReading()
      await expect(page.locator('.chapter-reading[open] [data-slot=skeleton]').first()).toBeVisible()
      release()
      await expect(page.locator('.chapter-reading #apr14_0020 h2')).toBeVisible()
      await page.locator('.chapter-reading header button').click()
      await card.click()
      await expect(page.locator('.game-menu.current .menu-prompt')).toBeVisible()
    } finally {
      release()
    }
  })
})

test('single-step events belong to the child option', async ({ page, guide }) => {
  // A single-step event belongs exclusively to the child, even if the parent has other notes.
  for (const [chapter, parent, child, title, choice] of [
    ['apr-24', 'apr24_0780', 'apr24_0790', '朋也面对哭泣的渚', '保持这样'],
    ['apr-19', 'apr19_0120', 'apr19_0150', '快下雨的放学后', '去旧教学楼'],
  ]) {
    await guide.gotoChapter('zh', 'public/' + chapter)
    const owner = page.locator(`[data-node="${parent}"]`)
    await owner.locator('.node-main').click()
    await expect(page.getByRole('heading', { name: title, exact: true })).toBeVisible()
    const drawer = guide.drawer
    await expect(drawer.locator('.choices, .eventflags, [title*="原版箭头"]')).toHaveCount(0)
    await expect(drawer).not.toHaveText(/选项路径/, { useInnerText: true })
    if (parent === 'apr24_0780') {
      await expect(drawer.locator('[data-note]')).toBeVisible()
    } else {
      await expect(owner.locator('.node-actions .comment')).toHaveCount(0)
      await expect(drawer.locator('.drawer-eyebrow')).not.toHaveText(/注释/, { useInnerText: true })
    }
    await drawer.locator('.close').click()
    const target = page.locator(`[data-node="${child}"]`)
    await expect(target.locator('.node-event').first()).toBeVisible()
    await target.locator('.node-main').click()
    await expect(page.getByRole('heading', { name: choice, exact: true })).toBeVisible()
    await expect(drawer.locator('.choices, [title*="原版箭头"]')).toHaveCount(0)
    await expect(drawer.locator('.eventflags')).toHaveCount(1)
    await expect(drawer.locator('.eventflags p')).not.toBeEmpty()
    await drawer.locator('.close').click()
  }
})

test('Steam prompts precede the current Fuko and Nagisa menus in zh', async ({ guide }) => {
  await guide.gotoChapter('zh', 'fuuko', 'fuuko_1460')
  await expect(guide.drawer.locator('.game-menu.current .menu-prompt')).toHaveText('「那么…」', { useInnerText: true })
  await guide.gotoChapter('zh', 'nagisa', 'nagisa_0300')
  const searchMenu = guide.drawer.locator('.game-menu.current')
  await expect(searchMenu.locator('.menu-prompt')).toContainText('先去哪里呢。')
  await expect(searchMenu.locator('.menu-choice')).not.toHaveCount(0)
})

// Message 07002170 precedes the live menu. Message 07002200 jumps past it.
for (const [lang, prompt, retry] of [
  ['zh', '还有古河…。', /Master.*回到本菜单.*改选 Lv1 或 Lv2/],
  ['en', "I suppose there's Furukawa...", /Master.*returns you to this menu.*Pick Lv1 or Lv2/],
  ['ja', '古河が居たな…。', /Master.*メニューに戻る.*Lv1 か Lv2/],
] as const) {
  test(`Steam prompt, retry note placement and history links in ${lang}`, async ({ page, guide }) => {
    await page.goto('/' + lang + '/guide/sunohara?node=sunohara_0240')
    await expect(guide.drawer.locator('.game-menu.current .menu-prompt')).toHaveText(prompt, { useInnerText: true })
    for (const [chapter, id] of [
      ['kappei', 'kappei_0120'],
      ['public/apr-23', 'apr23_1040'],
      ['public/apr-24', 'apr24_0700'],
      ['public/apr-25', 'apr25_0220'],
    ]) {
      await guide.gotoChapter(lang, chapter, id)
      await expect(guide.drawer.locator('[data-note]')).toHaveText(retry, { useInnerText: true })
      await expect(guide.chartCard(id)).not.toHaveText(/MAX|Master|Lv1|Lv2/, { useInnerText: true })
    }
    await page.goto('/' + lang + '/guide/nagisa?node=nagisa_0790')
    const historyNote = guide.drawer.locator('[data-note]')
    await expect(historyNote).toHaveText(/未触发|not triggered|未発生/, { useInnerText: true })
    const targets = await historyNote
      .locator('a.token-ref')
      .evaluateAll(links => links.map(link => new URL((link as HTMLAnchorElement).href).searchParams.get('node')))
    expect(targets).toEqual(['nagisa_0300', 'nagisa_0950', 'nagisa_0980', 'nagisa_1100'])
  })
}

test('six semantic types share card and drawer structure and condition order', async ({ page, guide, origin: url }) => {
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
    await guide.gotoChapter('zh', chapter, id)
    await expect(page.locator('.node').first()).toBeVisible()
    const panel = guide.drawer
    const pill = panel.locator('header [data-semantic-kind]')
    await expect(pill).toBeVisible()
    await expect(pill).toHaveAttribute('data-semantic-kind', kind)
    const card = guide.chartCard(id)
    expect(await pill.getAttribute('data-card-kind')).toBe(await card.getAttribute('data-card-kind'))
    await expect(page.locator('.node :is(em, p, aside, .detail-aside, .script-note, .eventflags)')).toHaveCount(0)
    expect(
      await panel.evaluate(el => {
        const empty = [...el.querySelectorAll('[data-detail-card], section')].filter(box => !box.textContent?.trim())
        const orphan = [...el.querySelectorAll('strong, h3, h4')].filter(heading => {
          let next = heading.nextSibling
          while (next && !next.textContent?.trim()) next = next.nextSibling
          return !next
        })
        return [...empty, ...orphan].map(node => node.outerHTML)
      }),
      id,
    ).toEqual([])
    if (kind === 'condition-branch') expect((await panel.getByRole('button', { name: /来源/ }).count()) <= 1).toBeTruthy()
    if (kind === 'choice-menu') await expect(panel.locator('.game-menu.current .menu-choice button')).toHaveCount(0)
    await expect(panel.locator('header')).not.toHaveText(/注释|～（三）/, { useInnerText: true })
    for (const badge of await panel.locator('.node-event').all()) {
      expect(await badge.innerText()).toBe(await badge.getAttribute('aria-label'))
    }
    if (id === 'misae_0020' || id === 'misae_0040') {
      const note = panel.locator('[data-note]')
      await expect(note.locator('h3').first()).toHaveText('注释 · 喜欢美佐枝的理由（一）～（三）', { useInnerText: true })
      await expect(note.locator('h3 + ol')).toHaveText(/^美佐枝 Good Ending/, { useInnerText: true })
      await expect(note.locator('p').last()).not.toBeEmpty()
      if (id === 'misae_0020') await expect(card.locator('.comment')).toHaveText('注', { useInnerText: true })
    }
    if (id === 'apr18_0770') {
      const basis = panel.locator('[data-condition-basis]')
      await expect(basis.locator('li').last()).toHaveText(/进入「今后就和琴美一起吃午饭」.*进入「还是照旧和渚一起吃午饭」/, {
        useInnerText: true,
      })
      await expect(basis.getByText('选择提示')).toHaveCount(1)
    }
    if (id === 'kotomi_0650') {
      const rows = panel.locator('[data-condition-basis] li')
      await expect(rows).toHaveCount(8)
      for (const day of ['15', '16']) {
        const links = rows.first().locator('a[href*="apr-' + day + '"]')
        await expect(links).toHaveCount(2)
        expect((await links.allTextContents()).every(label => label.includes(day))).toBeTruthy()
      }
      await expect(rows.last()).toHaveText(/七项各.*总计须/, { useInnerText: true })
    }
    if (id === 'misae_0060' || id === 'misae_0040') {
      const note = await panel.locator('.detail-aside').innerText()
      expect(note.length > 0 && !(await card.innerText()).includes(note)).toBeTruthy()
      expect((await exportNode(url, '/zh/guide-markdown/misae', id)).includes(note)).toBeTruthy()
    }
    if (id === 'apr23_0250') {
      // This parent retains a real caution even after its event groups move to the options.
      await expect(panel).toHaveText(/注意事项/, { useInnerText: true })
      for (const target of ['apr23_0250', 'apr23_0260']) {
        const option = page.locator('[data-node=' + target + ']')
        expect(
          await option.evaluate(el => el.clientHeight - el.querySelector<HTMLElement>('.node-main')!.offsetHeight <= 20),
        ).toBeTruthy()
      }
    }
  }
})

test('skip causes show bypass choices and qualify automatic outcomes in zh', async ({ page, guide }) => {
  await guide.gotoChapter('zh', 'public/apr-24', 'apr24_0650')
  const cause = guide.drawer.locator('[data-skip-cause]')
  await expect(cause.locator('a[href$="node=apr22_0710"]')).toHaveCount(0)
  const earlier = cause.locator('li').filter({ has: page.locator('a[href$="node=apr22_0640"]') })
  await expect(earlier.locator('b')).toBeVisible()
  const chip = await earlier.locator('b').innerText()
  expect(await earlier.innerText()).toContain(chip + ' · ')
  await earlier.locator('a').last().click()
  await expect(page).toHaveURL(url => url.searchParams.get('node') === 'apr22_0640')

  // Qualify automatic outcomes while keeping the link on the branch itself.
  await guide.gotoChapter('zh', 'after-story', 'after_story_0560')
  await guide.drawer.getByRole('button', { name: /尚未获得秋生的光玉 → 是/ }).click()
  await expect(page.locator('[data-node="after_story_0542"].focused')).toBeVisible()
})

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
  test(`skip cause links to the source of ${id} in ${lang}`, async ({ page, guide }) => {
    await guide.gotoChapter(lang, chapter, id)
    const cause = guide.drawer.locator('[data-skip-cause]')
    await expect(cause.locator('h3')).toHaveText(skipHeadings[lang], { useInnerText: true })
    await expect(cause.locator('p').first()).toHaveText(lead, { useInnerText: true })
    await expect(guide.shield).toHaveAttribute('aria-pressed', 'true')
    await expect(cause).not.toHaveText(/汐|直幸|Ushio|Naoyuki/, { useInnerText: true })
    await expect(cause.locator('li a.token-ref')).toHaveCount(2)
    await cause.locator('a[href$="node=' + entrance + '"]').click()
    await expect(page).toHaveURL(url => url.searchParams.get('node') === entrance)
    await expect(page.locator('[data-node="' + entrance + '"].focused')).toBeVisible()
    if (id === 'apr21_0550') {
      await guide.gotoChapter('zh', 'public/apr-21', 'apr21_0530')
      await expect(page.locator('[data-condition-basis]')).toBeVisible()
      await expect(cause).toHaveCount(0)
    }
  })
}

test('drawer history follows a source option and discards stale forward entries', async ({ page, guide }) => {
  // Live menus keep their cue and outcomes. Local options are already on the chart.
  await guide.gotoChapter('zh', 'public/apr-18', 'apr18_0520')
  const detail = guide.drawer
  await expect(detail.locator('.game-menu.current .menu-choice').first()).toBeVisible()
  await expect(detail.locator('header [data-card-kind]')).toHaveText('游戏内选择', { useInnerText: true })
  await expect(detail.locator('.menu-choice button')).toHaveCount(0)
  for (const id of ['apr21_0530', 'apr21_0560']) {
    await page.goto('/zh/guide/public/apr-21?node=' + id)
    const basis = detail.locator('[data-condition-basis]')
    await expect(basis.locator('h3').first()).toHaveText('判定依据', { useInnerText: true })
    await expect(basis.locator('button, li').first()).toBeAttached()
  }
  await guide.gotoChapter('zh', 'public/apr-21', 'apr21_0540')
  await expect(page.locator('.node').first()).toBeVisible()
  const back = guide.back
  const forward = guide.forward
  await expect(back).toHaveAccessibleName('后退')
  await expect(forward).toHaveAccessibleName('前进')
  await expect(back).toBeDisabled()
  await expect(forward).toBeDisabled()
  const source = detail.getByRole('button', { name: /来源选项/ })
  await expect(source).toHaveCount(1)
  await expect(source).toHaveText(/询问是否能再来这里/, { useInnerText: true })
  await source.click()
  await expect(page).toHaveURL(url => url.href.endsWith('/public/apr-20?node=apr20_0290'))
  await expect(detail.locator('[data-semantic-kind="choice-option"]')).toBeVisible()
  await expect(forward).toBeDisabled()
  await back.click()
  await expect(page).toHaveURL(url => url.href.endsWith('/public/apr-21?node=apr21_0540'))
  await expect(source).toBeVisible()
  await expect(back).toBeDisabled()
  await forward.click()
  await expect(page).toHaveURL(url => url.href.endsWith('/public/apr-20?node=apr20_0290'))
  await expect(detail.locator('[data-semantic-kind="choice-option"]')).toBeVisible()
  await back.click()
  await detail.getByRole('button', { name: /所属条件/ }).click()
  await expect(page).toHaveURL(/node=apr21_0530/)
  await expect(detail.locator('[data-condition-basis]')).toBeVisible()
  await expect(forward).toBeDisabled()
  await back.click()
  await expect(source).toBeVisible()
})

test('current and historical menus keep choice actions and Escape focus', async ({ page, guide }) => {
  await guide.gotoChapter('zh', 'public/apr-14', 'apr14_0020')
  await expect(page.locator('.game-menu.current .menu-prompt')).toBeVisible()
  for (const id of ['apr14_0060', 'apr14_0070']) {
    await expect(guide.chartCard(id)).toHaveAttribute('data-card-kind', 'condition_branch')
  }
  const currentChoices = page.locator('.game-menu.current .menu-actions button')
  await expect(currentChoices).toHaveCount(0)
  await guide.openNode('apr14_0030')
  await expect(page).toHaveURL(/node=apr14_0030/)

  await guide.gotoChapter('zh', 'public/apr-15', 'apr15_0050')
  await expect(page.locator('.menu-block.current').first()).toBeVisible()
  await expect(page.locator('.menu-block.current')).toHaveCount(1)
  await expect(page.locator('.menu-alternative')).toHaveCount(0)
  await guide.gotoChapter('zh', 'public/apr-15', 'apr15_0060')
  await expect(guide.drawer.locator('ol').first()).toBeVisible()
  await expect(guide.drawer.locator('ol')).toHaveCount(1)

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
  await expect(page).toHaveURL(url => url.pathname.endsWith('/public/apr-23'))
  await expect(guide.drawer.locator('.drawer-title')).toHaveText(label)
})

test('retry and continue show resolved menu labels', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'public/apr-20')
  await guide.openNode('apr20_0410')
  await expect(page).toHaveURL(/node=apr20_0410/)
  await expect(guide.drawer.locator('.replay')).toBeVisible()
  await expect(guide.drawer.locator('[aria-busy="true"]')).not.toBeAttached()
  await expect(guide.drawer.locator('.replay')).toHaveText(/^1 Retry · Waiting for Yukino at the gate$/, { useInnerText: true })
  await expect(guide.drawer.locator('.continue')).toHaveText(/^2 Give up · Continue to.*April 21/, { useInnerText: true })
  await guide.drawer.locator('.continue').click()
  await expect(page).toHaveURL(/node=apr20_0800/)
})

test.describe(() => {
  test.use({ serviceWorkers: 'block', expectedConsoleError: /ERR_FAILED|Failed to fetch dynamically imported module/ })

  test('pending return actions fall back after menu failure', async ({ page, guide }) => {
    await page.addInitScript(() => Object.defineProperty(navigator, 'connection', { value: { saveData: true } }))
    let release = () => {}
    const held = new Promise<void>(resolve => {
      release = resolve
    })
    try {
      await page.goto('/en/guide/public/apr-20')
      await waitForHydration(page)
      await page.route(/\/assets\/menus-.*\.js$/, async route => {
        await held
        await route.abort('failed')
      })
      await guide.openNode('apr20_0410')
      await expect(guide.drawer.locator('[aria-busy="true"]')).toBeVisible()
      await expect(guide.drawer.locator('.replay, .continue')).toHaveCount(0)
      release()
      await expect(guide.drawer.locator('.load-error')).toBeVisible()
      await expect(guide.drawer.locator('.replay')).toHaveText(/^Replay from · Waiting for Yukino at the gate$/, {
        useInnerText: true,
      })
      await expect(guide.drawer.locator('.continue')).toHaveText(/^Continue to.*April 21/, { useInnerText: true })
    } finally {
      release()
    }
  })
})

test('repeated menus preserve their own choices and localized references', async ({ page, guide }) => {
  // Repeated appearances of one physical menu must keep every chart option.
  await guide.gotoChapter('zh', 'fuuko')
  const occurrences = [
    ['fuuko_1030', ['fuuko_1040', 'fuuko_1050', 'fuuko_1060']],
    ['fuuko_1070', ['fuuko_1080', 'fuuko_1090', 'fuuko_1100']],
    ['fuuko_1110', ['fuuko_1120', 'fuuko_1130', 'fuuko_1140']],
  ] as const
  const choiceNodes = occurrences.flatMap(([, ids]) => [...ids])
  for (const [parent, ownChoices] of occurrences) {
    const successors = page.locator(`[data-kind="flow"][data-from="${parent}"]`)
    for (const own of ownChoices) {
      await expect(page.locator(`[data-kind="flow"][data-from="${parent}"][data-to="${own}"]`)).toBeAttached()
    }
    const targets = await successors.evaluateAll(edges => edges.map(edge => edge.getAttribute('data-to')))
    expect(
      targets.filter(id => id && choiceNodes.some(choice => choice === id)).sort(),
      parent + ' must connect only to its own options',
    ).toEqual([...ownChoices].sort())
  }

  // Referenced conditional menus stay navigable in each locale.
  await guide.gotoChapter('zh', 'fuuko', 'fuuko_0090')
  await expect(page.locator('.node').first()).toBeVisible()
  await expect(page.locator('.script-note')).toBeVisible()
  await expect(page.locator('p.script-note:visible')).toHaveCount(1)
  await expect(page.locator('.game-menu.current')).toHaveCount(0)
  await expect(page.locator('.game-menu.referenced')).toHaveCount(1)
  await expect(page.locator('.game-menu.referenced')).toHaveText(/相关条件选项/, { useInnerText: true })
  await expect(page.locator('.game-menu.referenced')).toHaveText(/条件性返回/, { useInnerText: true })
  await expect(page.locator('.game-menu.referenced .menu-choice')).toHaveCount(5)
  await guide.switchLanguage('en')
  await expect(page.locator('.game-menu.referenced')).toHaveText(/Related condition choices/, { useInnerText: true })
  await expect(page.locator('.game-menu.referenced')).toHaveText(/Make her drink juice/, { useInnerText: true })
  await guide.switchLanguage('ja')
  await expect(page.locator('.game-menu.referenced')).toHaveText(/関連する条件選択肢/, { useInnerText: true })
  await expect(page.locator('.game-menu.referenced')).toHaveText(/鼻からジュースを飲ませる/, { useInnerText: true })
  await guide.switchLanguage('zh-CN')

  await page.locator('.game-menu.referenced .menu-actions button').first().click()
  await expect(page).toHaveURL(/node=fuuko_0200/)
})

test('teammate variants match Steam choices and Markdown in every locale', async ({ page, guide, origin: url }) => {
  // Compare both choices of every final-shot variant against the rendered Steam menu, in every locale.
  await guide.gotoChapter('zh', 'nagisa', 'nagisa_1630')
  await expect(page.locator('.node').first()).toBeVisible()
  for (const [lang, prefix, activeLabel] of [
    ['en', 'en', 'Drawn in this guide'],
    ['ja', 'ja', 'この攻略図の分岐'],
    ['zh-CN', 'zh', '当前攻略图'],
  ] as const) {
    await guide.switchLanguage(lang)
    const variants = guide.drawer.locator('.menu-variants')
    const list = variants.locator('ul > li')
    await expect(list).toHaveCount(4)
    await expect(list.locator('ol button')).toHaveCount(8)
    const drawn = page.locator('.game-menu.current')
    await expect(drawn).toContainText(activeLabel, { useInnerText: true })
    await expect(drawn.locator('.menu-choice .menu-actions button')).toHaveCount(0)
    const variantLines = await list.evaluateAll(entries =>
      entries.map(entry => [
        entry.querySelector('strong')?.textContent ?? '',
        entry.querySelector('blockquote')?.textContent ?? '',
        ...[...entry.querySelectorAll('ol > li')].map(choice => choice.textContent ?? ''),
      ]),
    )
    const markdown = await exportNode(url, '/' + prefix + '/guide-markdown/nagisa', 'nagisa_1630')
    const activeChoices = await drawn.locator('.menu-choice-text > span:first-of-type').allTextContents()
    assertWordingInOrder(markdown, [activeLabel, ...activeChoices])
    expect([...markdown.matchAll(/#(nagisa_16[45]0)\)/g)].map(match => match[1]))
      .toEqual(Array.from({ length: variantLines.length + 1 }, () => ['nagisa_1640', 'nagisa_1650']).flat())
    expect(markdown).not.toContain('#nagisa_1660)')
    expect(markdown).not.toContain('#nagisa_1720)')
    const plainMarkdown = markdown.replace(/\[([^\]]+)\]\(https:[^)]+\)/g, '$1')
    let offset = 0
    expect(variantLines.filter(([, prompt]) => prompt).length).toBe(1)
    for (const [partner, prompt, first, second] of variantLines) {
      const lead = prompt ? '\n  ' + prompt + '\n' : ''
      const block = '- ' + partner + lead + '\n  1. ' + first + '\n  2. ' + second
      const index = plainMarkdown.indexOf(block, offset)
      expect(index >= 0, prefix + ' variant stays grouped beneath ' + partner).toBeTruthy()
      offset = index + block.length
    }
  }
  const choices = guide.drawer.locator('.menu-variants ol button')
  for (const [index, target] of ['nagisa_1640', 'nagisa_1650'].entries()) {
    await choices.nth(index).click()
    await expect(page).toHaveURL(url => url.searchParams.get('node') === target)
    await expect(guide.drawer.locator('.drawer-title')).toHaveText(nodeIndex('zh')[target].text)
    await guide.back.click()
    await expect(choices).toHaveCount(8)
  }
})

test('cat condition and choice links open canonical localized targets', async ({ page, guide }) => {
  // The May cat condition opens the actual April 20 event in every language.
  for (const locale of ['zh', 'en', 'ja']) {
    const index = nodeIndex(locale)
    const event = index.apr20_0810.text
    await guide.gotoChapter(locale, 'tomoyo', 'tomoyo_0840')
    await expect(page.getByRole('heading', { name: index.tomoyo_0840.text, exact: true })).toBeVisible()
    await expect(page.locator('[data-node="tomoyo_0850"] .node-main strong')).toHaveText(index.tomoyo_0850.text, {
      useInnerText: true,
    })
    await expect(page.locator('[data-node="tomoyo_0860"] .node-main strong')).toHaveText(index.tomoyo_0860.text, {
      useInnerText: true,
    })
    await guide.drawer.getByRole('button', { name: event }).click()
    await expect(page.locator('[data-node="apr20_0810"].focused')).toBeVisible()
    expect(new URL(page.url()).pathname).toBe('/' + locale + '/guide/public/apr-20')
    expect(new URL(page.url()).searchParams.get('node')).toBe('apr20_0810')
    await expect(page.getByRole('heading', { name: event, exact: true })).toBeVisible()

    await guide.gotoChapter(locale, 'tomoyo', 'tomoyo_0870')
    // The separate choice advice links to the actual menus and options, not the flag event.
    const tokens = guide.drawer.locator('.token-ref')
    await expect(tokens.first()).toBeVisible()
    const links = await tokens.evaluateAll(anchors =>
      anchors.map(anchor => {
        const target = new URL((anchor as HTMLAnchorElement).href)
        return { id: target.searchParams.get('node'), path: target.pathname, label: anchor.textContent }
      }),
    )
    // English names the choice before the menu. Chinese and Japanese name the menu first.
    const pair = (menu: string, choice: string) => (locale === 'en' ? [choice, menu] : [menu, choice])
    const expectedIds = [
      'apr18_0860',
      'apr18_0870',
      'apr20_0130',
      ...pair('apr20_0120', 'apr20_0170'),
      'apr20_0160',
      ...pair('apr20_0180', 'apr20_0190'),
      'apr20_0200',
      ...pair('apr20_0210', 'apr20_0230'),
      'misae_0140',
      'tomoyo_0880',
      'tomoyo_0930',
    ]
    expect(links, locale + ' exact cat-route choice links').toEqual(
      expectedIds.map(id => ({ id, path: '/' + locale + '/guide/' + index[id].sectionId, label: index[id].text })),
    )
    await guide.closeDrawer()
  }
})

for (const [lang, locale] of [
  ['zh-CN', 'zh'],
  ['en', 'en'],
  ['ja', 'ja'],
] as const) {
  test(`advice links follow the localized target in ${locale}`, async ({ page, guide, origin: url }) => {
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
      await guide.gotoChapter(locale, index[source].sectionId, source)
      if (source === 'apr21_0560' || source === 'apr22_0820') {
        const outcome = guide.drawer.locator('ol li').last()
        await expect(outcome).toBeVisible()
        await expect(outcome).toHaveText(
          {
            zh: /任一条件 → 进入「是」，均不满足 → 进入「否」/,
            en: /If any condition above is met, follow “Yes”; otherwise follow “No”/,
            ja: /いずれかを満たせば「はい」、満たさなければ「いいえ」へ進みます/,
          }[locale],
          { useInnerText: true },
        )
      }
      const targetPath = '/' + locale + '/guide/' + index[target].sectionId
      const link = guide.drawer.locator('.token-ref[href*="node=' + target + '"]')
      await expect(link).toBeVisible()
      await expect(link, lang + ' ' + target + ' exact option label').toHaveText(index[target].text)
      const destination = new URL((await link.getAttribute('href'))!, url)
      expect(destination.pathname).toBe(targetPath)
      expect(destination.searchParams.get('node')).toBe(target)
      await link.click()
      await expect(page.locator('[data-node="' + target + '"].focused')).toBeVisible()
      expect(new URL(page.url()).pathname).toBe(targetPath)
    }
  })
}
test.describe(() => {
  test.use({ serviceWorkers: 'block', expectedConsoleError: /ERR_FAILED|Failed to fetch dynamically imported module/ })

  test('retrying a failed index preserves the node URL', async ({ page, guide }) => {
    await page.goto('/zh/guide/public/apr-20')
    await expect(page.locator('.node').first()).toBeVisible()
    let failed = false
    const nodeIndexChunk = /\/assets\/node-index-[^/]+\.js/
    await page.route(nodeIndexChunk, async route => {
      if (failed) return route.continue()
      failed = true
      await route.abort('failed')
    })
    await guide.openNode('apr20_0360')
    await expect(page.locator('.load-error')).toBeVisible()
    expect(failed, 'The node index chunk must fail once').toBeTruthy()
    const failedUrl = page.url()
    expect(failedUrl).toMatch(/node=apr20_0360/)
    await expect(page.locator('.load-error')).toHaveText(/载入失败/, { useInnerText: true })
    await page.unroute(nodeIndexChunk)
    await page.locator('.load-error button').click()
    await expect(page.getByRole('heading', { name: '心跳☆高中' })).toBeVisible()
    await expect(page).toHaveURL(failedUrl)
    await expect(page.locator('.load-error')).toHaveCount(0)
  })
})

test('shield distinguishes characters, branches and late orbs until revealed', async ({ page, guide }) => {
  await guide.gotoChapter('en', 'after-story', 'after_story_0810')
  const badgeCard = guide.chartCard('after_story_0810')
  await expect(badgeCard).toBeVisible()
  await expect(guide.drawer).toBeVisible()
  await expect(guide.shield).toHaveAttribute('aria-pressed', 'true')
  for (const area of [badgeCard, guide.drawer, guide.reading]) {
    for (const code of ['A', 'B']) expect((await area.textContent())?.includes('Character ' + code)).toBeTruthy()
  }
  const shielded = page.locator('.node, .drawer, .chapter-reading')
  expect((await shielded.allTextContents()).join(' ')).not.toMatch(/Ushio|汐/)
  await expect(shielded.locator('[title*="Ushio"]')).toHaveCount(0)
  const birth = page.locator('[data-node="after_story_1610"] .node-main strong')
  await expect(birth).toHaveText('Late Arc', { useInnerText: true })
  expect((await shielded.allTextContents()).join(' ')).not.toMatch(/Birth arc/)
  const branchLink = page.locator('.chapter-reading #after_story_1720 a[href$="#after_story_1750"]')
  await expect(branchLink).toHaveText('Late Branch')
  await guide.closeDrawer()
  for (const [id, letter] of [
    ['1751', 'A'],
    ['1811', 'B'],
    ['1831', 'C'],
  ]) {
    const gate = 'after_story_' + id
    await page.goto('/en/guide/after-story?node=' + gate)
    await expect(guide.drawer).toBeVisible()
    for (const area of [page.locator('.node[data-node=' + gate + ']'), guide.drawer, page.locator('.chapter-reading #' + gate)]) {
      expect((await area.textContent()) ?? '').toMatch(new RegExp('Late Orb ' + letter))
      expect((await area.textContent()) ?? '').not.toMatch(/(?:Naoyuki|Fuko|Kouko)’s Light Orb/)
    }
    await guide.closeDrawer()
  }
  await guide.toggleSpoilerShield()
  await expect(badgeCard).toHaveText(/Ushio/, { useInnerText: true })
  await expect(branchLink).toHaveText('Ushio')
  await expect(birth).toHaveText('Birth arc', { useInnerText: true })
})

test('shield masks late scenes and orb owners without hiding School Life badges', async ({ guide, search }) => {
  const titles = nodeIndex('en')
  for (const id of ['after_story_1720', 'after_story_1730']) {
    await guide.gotoChapter('en', 'after-story', id)
    const masked = await guide.chartCard(id).locator('strong').innerText()
    expect(masked).not.toBe(titles[id].text)
    await expect(guide.drawer.locator('.drawer-title')).toHaveText(masked)
    await expect(guide.reading.locator('#' + id + ' h2')).toHaveText(masked)
    await guide.closeDrawer()
    await search.open()
    await search.query(masked)
    await expect(search.options.first()).toContainText(masked)
    await search.query(titles[id].text)
    await expect(search.options.filter({ hasText: titles[id].text })).toHaveCount(0)
  }
  for (const id of ['after_story_1690', 'after_story_1700', 'after_story_1810', 'after_story_1820']) {
    await guide.gotoChapter('en', 'after-story', id)
    for (const area of [guide.chartCard(id), guide.drawer, guide.reading.locator('#' + id)]) {
      await expect(area).toContainText('Character C')
      await expect(area).toContainText('Character D')
      await expect(area).not.toContainText(/Fuko|Kouko/)
    }
  }
  await guide.toggleSpoilerShield()
  await expect(guide.drawer).toContainText('Fuko')
  await expect(guide.drawer).toContainText('Kouko')
  await guide.toggleSpoilerShield()
  await guide.gotoChapter('en', 'fuuko', 'fuuko_0120')
  for (const area of [guide.chartCard('fuuko_0120'), guide.drawer, guide.reading.locator('#fuuko_0120')]) {
    await expect(area).toContainText('Fuko')
    await expect(area).not.toContainText('Character C')
  }
})

test('shield preserves mechanical ending guidance and hides plot notes', async ({ guide }) => {
  for (const id of ['misae_0140', 'tomoyo_0950', 'yukine_0620', 'sunohara_0570']) {
    await guide.gotoChapter('en', id.split('_')[0], id)
    await expect(guide.shield).toHaveAttribute('aria-pressed', 'true')
    await expect(guide.drawer.locator('.ending-meta-box')).toBeVisible()
  }
  await guide.gotoChapter('en', 'after-story', 'after_story_1740')
  await expect(guide.drawer).toBeVisible()
  await expect(guide.drawer.locator('.ending-meta-box')).toHaveCount(0)
  await guide.toggleSpoilerShield()
  await expect(guide.drawer.locator('.ending-meta-box')).toBeVisible()
})
