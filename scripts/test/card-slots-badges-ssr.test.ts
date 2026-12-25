import type { Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import { onTestFinished, test } from 'vitest'
import { renderSurface } from '../../packages/web/presentation-test.ts'
import { cardSlots, shortEventLabel } from '../../packages/web/src/card-slots.ts'
import { measureCardHeight } from '../../packages/web/src/layout.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { buildNodeIndex, readLocale } from './guide-fixture.ts'
import { getSharedPresentationFixture } from './presentation-fixture.ts'

test('save import note labels match locale rules', async () => {
  const fixture = await getSharedPresentationFixture()
  for (const key of searchLocales) {
    const { lang, ui } = await fixture.getUi(key)
    const saveNote = fixture.mods.saveImportNote({ lang })
    assert.equal(saveNote, ui.ui_save_import_merge_note)
    assert.doesNotMatch(saveNote, /global\.sav|save999\.sav/)
    assert.doesNotMatch(ui.ui_save_en, /Japanese|日本語|日文/u)
    assert.match(ui.ui_save_japanese_pc, /PC/u)
  }
})

test('shortEventLabel, cardSlots, and EventBadge shorten compound event labels across locales', async () => {
  const fixture = await getSharedPresentationFixture()
  const expectedShort = {
    zh: { Spell: '有纪宁的咒语', Baseball: '枪战游戏' },
    en: { Spell: 'Yukine’s spells', Baseball: 'Gunfight' },
    ja: { Spell: '有紀寧のおまじない', Baseball: '銃撃戦ゲーム' },
  } as const
  const singleMarks = ['64HIT', 'Basketball', 'FakeGF', 'Master', 'Impression', 'Graduation'] as const
  const node: Section['nodes'][number] = { id: 'test_0010', kind: 'option', text: 'Choice', jumps: [], routeBadges: [] }
  const section: Section = {
    sectionId: 'test',
    route: 'test',
    title: '',
    subtitle: '',
    subgraphs: [],
    nodes: [node],
    edges: [],
  }
  const attribution = (marks: string[]) => ({
    eventMarksByNode: new Map([[node.id, marks]]),
    attributedGroupsByNode: new Map(),
    pathGroupsByParent: new Map(),
  })

  for (const key of searchLocales) {
    const { lang } = await fixture.getUi(key)
    await fixture.mods.loadCore(lang)
    const { values } = readLocale(key, 'core.json')
    const event = (mark: string) => values['event.' + mark + '.label']
    const compoundSlots = cardSlots(section, node, attribution(['Spell', 'Baseball']), {
      save: false,
      ui: () => '',
      event,
      count: String,
      sectionTitle: (id) => id,
    })
    assert.deepEqual(
      compoundSlots.badges,
      (['Spell', 'Baseball'] as const).map((mark) => ({
        kind: 'event',
        mark,
        fullLabel: event(mark),
        label: expectedShort[key][mark],
      })),
      key,
    )
    for (const mark of ['Spell', 'Baseball'] as const) {
      const fullLabel = event(mark)
      const shortLabel = expectedShort[key][mark]
      assert.equal(shortEventLabel(fullLabel), shortLabel, `${key} ${mark}`)
      const defaultHtml = renderSurface(fixture.mods.EventBadge, { lang, mark })
      assert.ok(defaultHtml.includes(`title="${fullLabel}"`), `${key} ${mark} default title`)
      assert.ok(defaultHtml.includes(`aria-label="${fullLabel}"`), `${key} ${mark} default aria-label`)
      assert.ok(defaultHtml.includes(`<span>${shortLabel}</span>`), `${key} ${mark} default span`)

      const fullHtml = renderSurface(fixture.mods.EventBadge, { lang, mark, full: true })
      assert.ok(fullHtml.includes(`title="${fullLabel}"`), `${key} ${mark} full title`)
      assert.ok(fullHtml.includes(`aria-label="${fullLabel}"`), `${key} ${mark} full aria-label`)
      assert.ok(fullHtml.includes(`<span>${fullLabel}</span>`), `${key} ${mark} full span`)
    }
    for (const mark of singleMarks) {
      const fullLabel = event(mark)
      assert.equal(shortEventLabel(fullLabel), fullLabel, `${key} ${mark}`)
      const singleSlots = cardSlots(section, node, attribution([mark]), {
        save: false,
        ui: () => '',
        event,
        count: String,
        sectionTitle: (id) => id,
      })
      assert.deepEqual(singleSlots.badges, [{ kind: 'event', mark, fullLabel, label: fullLabel }], `${key} ${mark}`)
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
  const { clearLabelTarget, clearRequirementLabel, pathPlanner, plannerData, plannerTargets, savePointsForGuide } =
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

  const compositeTarget = plannerTargets.find((target) => Boolean(target.routes))
  assert.ok(compositeTarget)
  const compositeFlag = compositeTarget.routes![0].find((gate) => gate.kind === 'clear' && gate.matches)?.flag
  assert.equal(typeof compositeFlag, 'number')
  const compositeOverride = clearLabelTarget(compositeFlag!, compositeTarget)

  const expectedByLocale: Record<string, string> = {
    en: 'Fuko’s True Ending, Fuko’s Good Ending 1, or Fuko’s Good Ending 2',
    zh: '风子 True Ending、风子 Good Ending 1或风子 Good Ending 2',
    ja: '風子トゥルーエンド、風子グッドエンド 1、または風子グッドエンド 2',
  }

  for (const key of searchLocales) {
    const { lang, ui } = await fixture.getUi(key)
    const index = new Map(Object.entries(buildNodeIndex(key)))
    const title = (id: string) => index.get(id)!.text
    const expected = expectedByLocale[key]

    for (const wishId of ['nagisa_1330', 'nagisa_1360']) {
      const wishTarget = plannerTargets.find((target) => target.id === wishId)
      assert.ok(wishTarget)
      assert.equal(clearRequirementLabel(2, lang, title, wishTarget), expected)
    }

    assert.equal(clearRequirementLabel(1, lang, title), title('nagisa_2010'))
    assert.equal(clearRequirementLabel(compositeFlag!, lang, title, compositeTarget), title(compositeOverride))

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
