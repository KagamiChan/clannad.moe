import assert from 'node:assert/strict'
import fs from 'node:fs'
import { onTestFinished, test } from 'vitest'
import { plannerClearKey, setOrbCount } from '@clannad/core/save'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { cardSlots } from '../../packages/web/src/card-slots.ts'
import { measureCardHeight } from '../../packages/web/src/layout.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { buildNodeIndex, readLocale } from './guide-fixture.ts'
import { getSharedPresentationFixture } from './presentation-fixture.ts'

test('the favicon and brand mark share flat Dango shapes and fills', async () => {
  const { mods } = await getSharedPresentationFixture()
  const favicon = fs.readFileSync('packages/web/public/favicon.svg', 'utf8')
  const mark = renderSurface(mods.DangoSvg, { id: 'test', size: 32 })
  function shapes(svg: string) {
    assert.doesNotMatch(svg, /<\w*gradient|<clipPath|\sstroke[-=]/i)
    return [...svg.matchAll(/<(path|ellipse)\b([^>]*)>/g)].map(([, tag, attrs]) => [
      tag,
      Object.fromEntries([...attrs.matchAll(/(\w+)="([^"]*)"/g)].map(([, name, value]) => [name, value])),
    ])
  }
  const expected = shapes(favicon)
  assert.ok(expected.length > 0)
  assert.deepEqual(shapes(mark), expected)
})

test('English counts select singular and plural forms', async () => {
  const fixture = await getSharedPresentationFixture()
  await fixture.getUi('en')
  const { m } = fixture.mods
  for (const [key, noun] of [
    ['ui_plan_need_orbs_max', 'Light Orb'],
    ['ui_save_scanned', '.sav file'],
    ['ui_save_targets', 'ending and event record'],
    ['ui_event_count', 'event'],
  ]) {
    const format = (count: number) => m[key]({ count, held: 2 }, { locale: 'en' })
    assert.ok(format(1).includes('1 ' + noun) && !format(1).includes(noun + 's'), key)
    assert.ok(format(2).includes('2 ' + noun + 's'), key)
  }
})

test('compact event badges retain the full accessible name', async () => {
  const fixture = await getSharedPresentationFixture()
  for (const key of searchLocales) {
    const { lang } = await fixture.getUi(key)
    await fixture.mods.loadCore(lang)
    const { values } = readLocale(key, 'core.json')
    const event = (mark: string) => values['event.' + mark + '.label']
    for (const mark of ['Spell', 'Baseball'] as const) {
      const fullLabel = event(mark)
      const defaultHtml = renderSurface(fixture.mods.EventBadge, { lang, mark })
      assert.ok(defaultHtml.includes(`title="${fullLabel}"`), `${key} ${mark} default title`)
      assert.ok(defaultHtml.includes(`aria-label="${fullLabel}"`), `${key} ${mark} default aria-label`)
      const shortLabel = defaultHtml.match(/<span>(.*?)<\/span>/)![1]
      assert.ok(shortLabel.length > 0 && shortLabel !== fullLabel && fullLabel.startsWith(shortLabel))

      const fullHtml = renderSurface(fixture.mods.EventBadge, { lang, mark, full: true })
      assert.ok(fullHtml.includes(`<span>${fullLabel}</span>`), `${key} ${mark} full span`)
    }
  }
})

test('savePointsForGuide localizes event requirement keys and falls back when absent', async () => {
  const fixture = await getSharedPresentationFixture()
  const { loadCore, resetCoreForTest } = fixture.mods
  const { pathPlanner, plannerData, savePointsForGuide } = await fixture.mods.loadPlannerDomain()

  const saveMenu = plannerData.savePoints[0].menu
  const origRequirements = pathPlanner.requirements
  onTestFinished(() => {
    pathPlanner.requirements = origRequirements
  })
  pathPlanner.requirements = (progress: string[], school?: unknown) => {
    const base = origRequirements(progress, school)
    const missing = new Map(base.missing)
    const existing = missing.get(saveMenu) ?? []
    missing.set(saveMenu, [
      ...existing,
      ...(['Master', '64HIT', 'UnknownEvent'] as const).map((key) => ({
        kind: 'progress' as const,
        matches: true,
        requirement: { kind: 'event' as const, key },
      })),
    ])
    return { ...base, missing }
  }

  for (const key of searchLocales) {
    const { lang, ui } = await fixture.getUi(key)
    const core = readLocale(key, 'core.json').values
    const index = new Map(Object.entries(buildNodeIndex(key)))

    resetCoreForTest(lang)
    // Before core.json is loaded, event keys fall back safely to their raw key.
    const beforeMissing = savePointsForGuide(new Set(), index, lang).get(saveMenu)!.missing
    for (const eventKey of ['Master', '64HIT', 'UnknownEvent']) {
      const raw = ui.ui_plan_event_need.replace('{event}', eventKey)
      assert.ok(beforeMissing.includes(raw), `${lang} fallback before loadCore should include ${raw}`)
    }

    await loadCore(lang)
    const afterMissing = savePointsForGuide(new Set(), index, lang).get(saveMenu)!.missing
    for (const eventKey of ['Master', '64HIT']) {
      const label = core['event.' + eventKey + '.label']
      assert.ok(label, `missing core label for ${lang} ${eventKey}`)
      const expected = ui.ui_plan_event_need.replace('{event}', label)
      const raw = ui.ui_plan_event_need.replace('{event}', eventKey)
      assert.ok(afterMissing.includes(expected), `${lang} should include localized ${expected}`)
      assert.ok(!afterMissing.includes(raw), `${lang} should not leak raw ${raw}`)
    }
    const unknownFallback = ui.ui_plan_event_need.replace('{event}', 'UnknownEvent')
    assert.ok(afterMissing.includes(unknownFallback), `${lang} should fall back for absent key`)
  }
})

test('clearRequirementLabel and savePointsForGuide format multi-ending clears across locales', async () => {
  const fixture = await getSharedPresentationFixture()
  const { clearRequirementLabel, pathPlanner, plannerData, plannerTargets, savePointsForGuide } =
    await fixture.mods.loadPlannerDomain()

  const saveMenu = plannerData.savePoints[0].menu
  const origRequirements = pathPlanner.requirements
  onTestFinished(() => {
    pathPlanner.requirements = origRequirements
  })
  pathPlanner.requirements = (progress: string[], school?: unknown) => {
    const base = origRequirements(progress, school)
    const missing = new Map(base.missing)
    const existing = missing.get(saveMenu) ?? []
    missing.set(saveMenu, [
      ...existing,
      { kind: 'clear' as const, flag: 2, matches: true },
      { kind: 'clear' as const, flag: 2, matches: false },
    ])
    return { ...base, missing }
  }

  for (const key of searchLocales) {
    const { lang, ui } = await fixture.getUi(key)
    const index = new Map(Object.entries(buildNodeIndex(key)))
    const title = (id: string) => index.get(id)!.text
    const [first, second, third] = ['fuuko_1700', 'fuuko_1860', 'fuuko_1870'].map(title)
    const expected = {
      en: `${first}, ${second}, or ${third}`,
      zh: `${first}、${second}或${third}`,
      ja: `${first}、${second}、または${third}`,
    }[key]
    assert.equal(clearRequirementLabel(2, lang, title), expected)

    const composite = plannerTargets.find((target) => target.id === 'tomoyo_0520')
    assert.ok(composite)
    assert.equal(clearRequirementLabel(15, lang, title, composite), title('tomoyo_0800'))

    for (const wishId of ['nagisa_1330', 'nagisa_1360']) {
      const wishTarget = plannerTargets.find((target) => target.id === wishId)
      assert.ok(wishTarget)
      assert.equal(clearRequirementLabel(2, lang, title, wishTarget), expected)
    }

    assert.equal(clearRequirementLabel(1, lang, title), title('nagisa_2010'))

    const missing = savePointsForGuide(new Set(), index, lang).get(saveMenu)!.missing
    assert.ok(missing.includes(expected), `${lang} save-point missing should include ${expected}`)
    const absent = ui.ui_plan_clear_absent.replace('{target}', expected)
    assert.ok(missing.includes(absent), `${lang} save-point missing should include ${absent}`)
  }
})

test('NodeDetailHeader planner badges and ending safeTag card slots', async () => {
  const fixture = await getSharedPresentationFixture()
  const { ui } = await fixture.getUi('en')
  const apr16 = await fixture.getChapter('en', 'public/apr-16')
  const baseDrawerProps = {
    data: apr16.section,
    node: apr16.cards.get('apr16_0430')!,
    attribution: apr16.attribution,
    lang: 'en' as const,
    chapterHeading: apr16.section.title,
    jumpToNode: () => {},
    navigateNode: () => {},
  }
  const noneHeader = renderSurface(fixture.mods.NodeDetailPanel, baseDrawerProps).split('</header>')[0]
  for (const label of [ui.ui_plan_key_choice, ui.ui_plan_free_choice, ui.ui_plan_path, ui.ui_plan_trap]) {
    assert.ok(!noneHeader.includes(label), `drawer without planner should omit ${label}`)
  }
  for (const [planner, label] of [
    ['critical', ui.ui_plan_key_choice],
    ['free', ui.ui_plan_free_choice],
    ['path', ui.ui_plan_path],
    ['trap', ui.ui_plan_trap],
  ] as const) {
    const header = renderSurface(fixture.mods.NodeDetailPanel, { ...baseDrawerProps, planner }).split('</header>')[0]
    assert.ok(header.includes(label), `drawer with planner=${planner} should include ${label}`)
    assert.ok(
      !header.includes('data-placement="corner"'),
      `drawer planner=${planner} badge must be inline, not corner-placed`,
    )
    if (planner !== 'trap') {
      assert.ok(header.includes('data-placement="inline"'), `drawer planner=${planner} badge should be inline`)
    }
  }

  const afterStory = await fixture.getChapter('en', 'after-story')
  const endingNode = afterStory.cards.get('after_story_1860')!
  const safeTag = endingNode.endingMeta!.safeTag
  const slots = cardSlots(afterStory.section, endingNode, afterStory.attribution)
  assert.ok(slots.badges.some((badge) => badge.kind === 'safeTag' && badge.label === safeTag))
  const withoutSafeTag = { ...slots, badges: slots.badges.filter((badge) => badge.kind !== 'safeTag') }
  assert.ok(measureCardHeight(slots) > measureCardHeight(withoutSafeTag))

  const endingCardHtml = renderSurface(fixture.mods.FlowchartNodeCard, {
    slots,
    kind: 'quit',
    lang: 'en',
    positiveEnding: true,
    planner: 'path',
    onPrimary: () => {},
  })
  assert.ok(endingCardHtml.includes(safeTag), 'FlowchartNodeCard should render ending safeTag')
  assert.ok(endingCardHtml.includes('data-surface="dark"'), 'ending card safeTag should use dark-surface badge styling')
  assert.ok(
    endingCardHtml.includes('data-placement="corner"'),
    'FlowchartNodeCard PathBadge should preserve corner placement',
  )
})

test('buildActivePlan recovery().nextOrb omits blocked and self-referential Fuko wish pivots', async () => {
  const fixture = await getSharedPresentationFixture()
  const { buildActivePlan, schoolOrder } = await fixture.mods.loadPlannerDomain()
  const schoolClears = schoolOrder.map(plannerClearKey)
  const afterWithoutWish = [7, 8, 11, 14].map(plannerClearKey)

  const zeroOrbAfter = setOrbCount([...schoolClears, ...afterWithoutWish], 0)
  assert.equal(buildActivePlan('after_story_1740', zeroOrbAfter, { school: {} }, false)?.recovery().nextOrb, undefined)
  assert.equal(buildActivePlan('nagisa_1330', zeroOrbAfter, { school: {} }, false)?.recovery().nextOrb, undefined)

  const missingFuko = setOrbCount([...schoolClears.filter((key) => key !== 'clear:2'), ...afterWithoutWish], 7)
  assert.equal(buildActivePlan('after_story_1740', missingFuko, { school: {} }, false)?.recovery().nextOrb, undefined)

  const feasibleWish = setOrbCount([...schoolClears, ...afterWithoutWish], 12)
  assert.equal(
    buildActivePlan('after_story_1740', feasibleWish, { school: {} }, false)?.recovery().nextOrb?.id,
    'nagisa_1330',
  )
  assert.equal(buildActivePlan('nagisa_1330', feasibleWish, { school: {} }, false)?.recovery().nextOrb, undefined)
})
