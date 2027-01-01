import { test, expect } from './fixtures.ts'
import { nodeIndex } from './helpers.ts'

test.use({ viewport: { width: 1440, height: 900 } })

test.describe(() => {
  test.use({ viewport: { width: 1360, height: 920 } })

  test('companion dragover, summary progressbars, target filters and blocked prerequisite pivot', async ({
    guide,
    companion,
  }) => {
    const panel = companion.panel
    const active = companion.active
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
    await companion.change.click()
  })
})

test('persisted progress restores the summary, individual event filters and home continue link', async ({
  page,
  guide,
  companion,
}) => {
  await guide.gotoChapter('zh', 'public/apr-21')
  await companion.seedProgress([
    'sunohara_0130',
    'fuuko_0850',
    '64HIT',
    'nagisa_1330',
    'apr26_0010',
    'apr21_0080',
    '光玉 1',
  ])
  await companion.open('progress')
  await expect(companion.orbSummary).toHaveAttribute('data-summary-orbs', '1')
  await companion.open('plan')
  await companion.openCatalog()
  await companion.panel.locator('[data-category=event]').click()
  await expect(companion.panel.locator('[data-pick-target]')).toHaveCount(14)
  const incomplete = companion.panel.locator('[data-plan-filter=incomplete]')
  await incomplete.click()
  await incomplete.click()
  await expect(incomplete).toHaveAttribute('aria-pressed', 'true')
  await expect(companion.panel.locator('[data-plan-filter][aria-pressed=true]')).toHaveCount(1)
  const remaining = await companion.panel
    .locator('[data-pick-target]')
    .evaluateAll((items) => items.map((item) => item.getAttribute('data-pick-target')))
  expect(remaining).toHaveLength(11)
  for (const id of ['sunohara_0130', 'tomoyo_0520', 'nagisa_1330']) expect(remaining).not.toContain(id)
  expect(remaining).toEqual(expect.arrayContaining(['sunohara_0170', 'fuuko_0850', 'nagisa_1360']))
  await guide.closeDrawer()
  // Returning players see a client-side continue link on the homepage with zero hydration mismatch.
  await page.goto('/zh/')
  await expect(page.locator('.home-continue-link')).toBeVisible()
  await expect(page.locator('.home-continue-link')).toHaveAttribute('href', '/zh/guide/public/apr-21')
})

test('target picker loads once and shows ending recipes', async ({ page, guide, companion }) => {
  const bundles: string[] = []
  page.on('request', (request) => {
    if (/\/assets\/companion-panel-[^/]+\.js/.test(request.url())) bundles.push(request.url())
    expect(request.url()).not.toContain('reachability.bdd')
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
  const labels = nodeIndex('en')
  for (const [id, requiredLinks] of Object.entries({
    fuuko_1860: ['apr23_0940', 'apr24_0210', 'apr25_0120', 'fuuko_1390', 'fuuko_1480'],
    after_story_1860: [
      'after_story_1740',
      'after_story_1700',
      'after_story_1760',
      'after_story_1830',
      'after_story_1840',
    ],
  })) {
    const { safeTag } = labels[id].endingMeta!
    const card = companion.target(id)
    await expect(card.getByText(safeTag, { exact: true })).toHaveCount(1)
    expect(await card.getAttribute('aria-label')).toBeNull()
    await companion.pickTarget(id)
    const summaryTag = active.locator('[data-ending-safe-tag]')
    await expect(summaryTag).toHaveText(safeTag)
    await expect(active).toHaveAttribute('data-active-target', id)
    const note = active.locator('[data-ending-guide-note]')
    await expect(note).toBeVisible()
    const links = await note.locator('a').evaluateAll((anchors) =>
      anchors.map((a) => ({
        href: a.getAttribute('href')!,
        text: a.textContent ?? '',
      })),
    )
    const ids = links.map(({ href }) => new URL(href, page.url()).searchParams.get('node')!)
    expect(ids).toEqual(expect.arrayContaining(requiredLinks))
    for (const [i, targetId] of ids.entries()) {
      const { sectionId, text } = labels[targetId]
      expect(links[i].href).toBe('/en/guide/' + sectionId + '?node=' + targetId)
      expect(links[i].text).toContain(text)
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
  await companion.seedProgress(['clear:13'])
  await companion.open('plan')
  await companion.change.click()
  await panel.locator('[data-category=orb]').click()
  await companion.pickTarget('tomoyo_0930')
  await expect(preview.locator('[data-goal-prior=met]')).toBeVisible()
  await preview.locator('[data-goal-observation] a').click()
  await expect(page).toHaveURL(/apr-20\?node=apr20_0810$/)
  expect(await companion.readProgress()).toEqual(['clear:13'])
})

test('inherited Light Orb choices show parent menu before choice in preview and active plan', async ({
  guide,
  companion,
}) => {
  await guide.gotoChapter('en', 'public/apr-14')
  await companion.open('plan')
  await companion.openCatalog()
  const panel = companion.panel
  await panel.locator('[data-category=orb]').click()
  await panel.locator('[data-preview-target=after_story_0970]').click()
  const previewInherited = panel.locator('[data-orb-route=after_story_0970] [data-goal-inherited=apr20_0210]')
  await expect(previewInherited).toContainText('→')
  await expect(previewInherited.locator('a')).toHaveCount(2)
  await expect(previewInherited.locator('a').first()).toHaveAttribute('href', /apr-20\?node=apr20_0210$/)
  await expect(previewInherited.locator('a').last()).toHaveAttribute('href', /apr-20\?node=apr20_0220$/)
  await companion.pickTarget('after_story_0970')
  const activeInherited = companion.active.locator('[data-orb-route=after_story_0970] [data-goal-inherited=apr20_0210]')
  await expect(activeInherited).toContainText('→')
  await expect(activeInherited.locator('a')).toHaveCount(2)
  await expect(activeInherited.locator('a').first()).toHaveAttribute('href', /apr-20\?node=apr20_0210$/)
  await expect(activeInherited.locator('a').last()).toHaveAttribute('href', /apr-20\?node=apr20_0220$/)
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
