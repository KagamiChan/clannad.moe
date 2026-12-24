import { languageFromPrefix } from '@clannad/core/language'
import { boundMenus, uncardedExit } from '@clannad/core/menu-table'
import { buildOptionAttribution } from '@clannad/core/option-events'
import type { Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { afterAll, beforeAll, onTestFinished, test } from 'vitest'
import { presentationServer, renderSurface } from '../../packages/web/presentation-test.ts'
import { cardSlots, shortEventLabel } from '../../packages/web/src/card-slots.ts'
import { parseSelectTemplate, qualifyCommentLinks, selectSegmentText } from '../../packages/web/src/comment-template.ts'
import { measureCardHeight } from '../../packages/web/src/layout.ts'
import { liveChoiceNodes, localizeSection, type SteamMenu } from '../../packages/web/src/localize-guide.ts'
import { attachRetryOutcomes, chapterTitles, nodeFacts, retryRuleFor } from '../../packages/web/src/presentation.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { buildNodeIndex, eventMarks, guide, liveChoices, menuTable, readLocale, sections } from './guide-fixture.ts'

let server: Awaited<ReturnType<typeof presentationServer>>

beforeAll(async () => {
  server = await presentationServer()
})

afterAll(async () => {
  await server.close()
})

test('route entries qualify dates and chapter transitions distinguish destinations', () => {
  const bareDate = /^(?:\d{1,2}月\d{1,2}日|[A-Za-z]+ \d{1,2})$/
  for (const lang of searchLocales) {
    const index = buildNodeIndex(lang)
    for (const { sectionId, nodes } of sections) {
      const destinations = new Map<string, string>()
      for (const node of nodes) {
        if (node.dateRole !== 'entry') continue
        const title = index[node.id].text
        if (!sectionId.startsWith('public/')) assert.doesNotMatch(title, bareDate, lang + ' ' + node.id)
        destinations.set(title, sectionId)
      }
      for (const { kind, target } of nodes.flatMap((node) => node.jumps)) {
        if (kind !== 'transition') continue
        const label = index[target.nodeId].text
        const previous = destinations.get(label)
        if (previous) assert.equal(previous, target.sectionId, lang + ' ' + sectionId + ' · ' + label)
        destinations.set(label, target.sectionId)
      }
    }
  }
})

test('reading links qualify ambiguous labels unless adjacent text names the section', () => {
  const refs = ['a', 'b', 'c'].map((sectionId) => ({
    kind: 'node' as const,
    sectionId,
    nodeId: sectionId + '_0010',
  }))
  const segments = parseSelectTemplate('April 20: {0}, {1}, {2} on April 22.', refs, () => 'Stay')
  const titles = new Map([
    ['a', 'April 20'],
    ['b', 'April 21'],
    ['c', 'April 22'],
  ])
  const reading = qualifyCommentLinks(segments, (id) => titles.get(id)!)
  assert.equal(selectSegmentText(reading), 'April 20: Stay, April 21 · Stay, Stay on April 22.')
  assert.equal(selectSegmentText(segments), 'April 20: Stay, Stay, Stay on April 22.')
  const sameSection = parseSelectTemplate('{0} or {0}', refs, () => 'Stay')
  assert.deepEqual(
    qualifyCommentLinks(sameSection, (id) => titles.get(id)!),
    sameSection,
  )
})

test('short dates qualify only the matching day of an ambiguous pair', () => {
  const refs = [23, 24].map((day) => ({
    kind: 'node' as const,
    sectionId: 'public/apr-' + day,
    nodeId: 'day' + day,
  }))
  for (const date of ['24日', '24日の', '4/24', 'Apr 24', 'April 24', '24th']) {
    const segments = parseSelectTemplate('{0} or ' + date + ' {1}', refs, () => 'X')
    const parts = qualifyCommentLinks(segments, (id) => '4月' + id.slice(-2) + '日')
    assert.deepEqual(
      parts.filter((p) => p.kind === 'ref').map((p) => p.text),
      ['4月23日 · X', 'X'],
    )
  }
})

test('planner exit labels match every uncarded live menu exit in each locale', () => {
  const exits = boundMenus(menuTable)
    .filter((menu) => menu.role === 'live-choice')
    .flatMap((menu) => menu.choices.filter((choice) => !choice.nodeId && choice.outcome?.kind === 'exit'))
  assert.ok(exits.length)
  for (const key of searchLocales) {
    const lang = languageFromPrefix(key)!
    const ui = JSON.parse(fs.readFileSync('packages/web/messages/' + lang + '.json', 'utf8'))
    const { values } = readLocale(key, 'menus.json')
    for (const exit of exits) {
      assert.ok(exit.textId && values[exit.textId])
      assert.equal(ui.ui_plan_menu_exit, values[exit.textId], lang)
    }
  }
})

test('hidden physical menus cannot contribute live choices', () => {
  const binding = menuTable.bindings.find((menu) => menu.role === 'live-choice')!
  const { scriptMenuId } = binding
  const table = {
    ...menuTable,
    bindings: [binding],
    menus: {
      [scriptMenuId]: { ...menuTable.menus[scriptMenuId] },
    },
  }
  assert.ok(liveChoiceNodes(table).size > 0)
  table.menus[scriptMenuId].visibility = 'hidden'
  assert.equal(liveChoiceNodes(table).size, 0)
})

test('uncarded exits use the unique unbound successor and reject ambiguity', () => {
  const menu = boundMenus(menuTable).find((item) => item.parentId === 'fuuko_0190')!
  const edges = guide.sections.get('fuuko')!.edges
  assert.equal(guide.exits[menu.parentId], 'fuuko_0220')
  assert.throws(() => uncardedExit(menu, [...edges, { ...edges[0], from: menu.parentId, to: 'other' }]), /unbound exit/)
  const renamed = { ...menu, parentId: 'different' }
  assert.equal(uncardedExit(renamed, [{ ...edges[0], from: renamed.parentId, to: 'next' }]), 'next')
})

test('shortEventLabel, cardSlots, and EventBadge shorten compound event labels across locales', async () => {
  const expectedShort = {
    zh: { Spell: '有纪宁的咒语', Baseball: '枪战游戏' },
    en: { Spell: 'Yukine’s spells', Baseball: 'Gunfight' },
    ja: { Spell: '有紀寧のおまじない', Baseball: '銃撃戦ゲーム' },
  } as const
  const singleMarks = ['64HIT', 'Basketball', 'FakeGF', 'Master', 'Impression', 'Graduation'] as const
  const node: Section['nodes'][number] = {
    id: 'test_0010',
    kind: 'option',
    text: 'Choice',
    jumps: [],
    routeBadges: [],
  }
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
      assert.equal(shortEventLabel(event(mark)), expectedShort[key][mark], `${key} ${mark}`)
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

  const { loadCore, loadUi } = await server.ssrLoadModule('/src/i18n.ts')
  const { EventBadge } = await server.ssrLoadModule('/src/flowchart-node-card.tsx')
  for (const key of searchLocales) {
    const lang = languageFromPrefix(key)!
    await Promise.all([loadUi(lang), loadCore(lang)])
    const { values } = readLocale(key, 'core.json')
    for (const mark of ['Spell', 'Baseball'] as const) {
      const fullLabel = values['event.' + mark + '.label']
      const shortLabel = expectedShort[key][mark]
      const defaultHtml = renderSurface(EventBadge, { lang, mark })
      assert.ok(defaultHtml.includes(`title="${fullLabel}"`), `${key} ${mark} default title`)
      assert.ok(defaultHtml.includes(`aria-label="${fullLabel}"`), `${key} ${mark} default aria-label`)
      assert.ok(defaultHtml.includes(`<span>${shortLabel}</span>`), `${key} ${mark} default span`)

      const fullHtml = renderSurface(EventBadge, { lang, mark, full: true })
      assert.ok(fullHtml.includes(`title="${fullLabel}"`), `${key} ${mark} full title`)
      assert.ok(fullHtml.includes(`aria-label="${fullLabel}"`), `${key} ${mark} full aria-label`)
      assert.ok(fullHtml.includes(`<span>${fullLabel}</span>`), `${key} ${mark} full span`)
    }
  }
})

test('chapterTitles skips condition branches, falls back on duplicate safeTag, and propagates parent qualifiers', () => {
  const baseNode = (id: string, kind: Section['nodes'][number]['kind'], text: string) => ({
    id,
    kind,
    text,
    routeBadges: [],
    jumps: [],
  })
  const section: Section = {
    sectionId: 'test',
    title: 'Test',
    subtitle: '',
    route: 'Test',
    subgraphs: [],
    liveMenuIds: ['m1', 'm2'],
    nodes: [
      baseNode('cond1', 'condition', 'Check A'),
      baseNode('cond2', 'condition', 'Check B'),
      baseNode('yes1', 'selection', 'Yes'),
      baseNode('yes2', 'selection', 'Yes'),
      baseNode('m1', 'selection', 'Botan menu'),
      baseNode('m2', 'selection', 'Botan menu'),
      baseNode('c1', 'option', 'Throw Botan'),
      baseNode('c2', 'option', 'Throw Botan'),
      baseNode('after1', 'condition', 'Tomoyo branch'),
      baseNode('after2', 'condition', 'Fuko branch'),
      baseNode('d1', 'date', 'April 28'),
      baseNode('d2', 'date', 'April 29'),
      { ...baseNode('e1', 'quit', 'Bad Ending'), endingMeta: { safeTag: 'Shared tag', guideNote: 'Note 1' } },
      { ...baseNode('e2', 'quit', 'Bad Ending'), endingMeta: { safeTag: 'Shared tag', guideNote: 'Note 2' } },
    ],
    edges: [
      ['1', 'cond1', 'yes1'],
      ['2', 'cond2', 'yes2'],
      ['3', 'm1', 'c1'],
      ['4', 'm2', 'c2'],
      ['5', 'c1', 'after1'],
      ['6', 'c2', 'after2'],
      ['7', 'd1', 'e1'],
      ['8', 'd2', 'e2'],
    ].map(([id, from, to]) => ({ id, from, to, source: 'guidebook' })),
  }
  const table = {
    nodes: {},
    menus: [
      {
        scriptMenuId: 's1',
        parentId: 'm1',
        role: 'live-choice' as const,
        choices: [{ index: 0, text: 'Throw Botan', nodeId: 'c1' }],
      },
      {
        scriptMenuId: 's2',
        parentId: 'm2',
        role: 'live-choice' as const,
        choices: [{ index: 0, text: 'Throw Botan', nodeId: 'c2' }],
      },
    ],
  }
  const { qualify } = chapterTitles(section, table, (date) => `Next branch on ${date}`)
  assert.equal(qualify('yes1', 'Yes'), 'Yes')
  assert.equal(qualify('yes2', 'Yes'), 'Yes')
  assert.equal(qualify('m1', 'Botan menu'), 'Botan menu · Tomoyo branch')
  assert.equal(qualify('m2', 'Botan menu'), 'Botan menu · Fuko branch')
  assert.equal(qualify('c1', 'Throw Botan'), 'Throw Botan · Botan menu · Tomoyo branch')
  assert.equal(qualify('c2', 'Throw Botan'), 'Throw Botan · Botan menu · Fuko branch')
  assert.equal(qualify('e1', 'Bad Ending'), 'Bad Ending · Next branch on April 28')
  assert.equal(qualify('e2', 'Bad Ending'), 'Bad Ending · Next branch on April 29')
})

test('savePointsForGuide localizes event requirement keys and falls back when absent', async () => {
  const fresh = await presentationServer()
  onTestFinished(() => fresh.close())
  const { loadUi, loadCore } = await fresh.ssrLoadModule('/src/i18n.ts')
  const { loadPlannerDomain } = await fresh.ssrLoadModule('/src/planner-domain.ts')
  const { pathPlanner, plannerData, savePointsForGuide } = await loadPlannerDomain()

  const saveMenu = plannerData.savePoints[0].menu
  const origRequirements = pathPlanner.requirements
  pathPlanner.requirements = (progress: string[], school?: unknown) => {
    const base = origRequirements(progress, school)
    const missing = new Map(base.missing)
    const existing = (missing.get(saveMenu) ?? []) as unknown[]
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
    const lang = languageFromPrefix(key)!
    const ui = JSON.parse(fs.readFileSync('packages/web/messages/' + lang + '.json', 'utf8'))
    const core = readLocale(key, 'core.json').values
    const index = new Map(Object.entries(buildNodeIndex(key)))

    await loadUi(lang)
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
  const { loadUi } = await server.ssrLoadModule('/src/i18n.ts')
  const { loadPlannerDomain } = await server.ssrLoadModule('/src/planner-domain.ts')
  const { clearLabelTarget, clearRequirementLabel, pathPlanner, plannerData, plannerTargets, savePointsForGuide } =
    await loadPlannerDomain()

  const saveMenu = plannerData.savePoints[0].menu
  const origRequirements = pathPlanner.requirements
  onTestFinished(() => {
    pathPlanner.requirements = origRequirements
  })
  pathPlanner.requirements = (progress: string[], school?: unknown) => {
    const base = origRequirements(progress, school)
    const missing = new Map(base.missing)
    const existing = (missing.get(saveMenu) ?? []) as unknown[]
    missing.set(saveMenu, [
      ...existing,
      { kind: 'clear' as const, flag: 2, matches: true },
      { kind: 'clear' as const, flag: 2, matches: false },
    ])
    return { ...base, missing }
  }

  const compositeTarget = plannerTargets.find((target: { routes?: unknown }) => Boolean(target.routes))
  assert.ok(compositeTarget)
  const compositeFlag = compositeTarget.routes[0].find(
    (gate: { kind: string; matches?: boolean }) => gate.kind === 'clear' && gate.matches,
  )?.flag
  assert.equal(typeof compositeFlag, 'number')
  const compositeOverride = clearLabelTarget(compositeFlag, compositeTarget)

  const expectedByLocale: Record<string, string> = {
    en: 'Fuko’s True Ending, Fuko’s Good Ending 1, or Fuko’s Good Ending 2',
    zh: '风子 True Ending、风子 Good Ending 1或风子 Good Ending 2',
    ja: '風子トゥルーエンド、風子グッドエンド 1、または風子グッドエンド 2',
  }

  for (const key of searchLocales) {
    const lang = languageFromPrefix(key)!
    const ui = JSON.parse(fs.readFileSync('packages/web/messages/' + lang + '.json', 'utf8'))
    const index = new Map(Object.entries(buildNodeIndex(key)))
    const title = (id: string) => index.get(id)!.text

    await loadUi(lang)
    const expected = expectedByLocale[key]
    for (const wishId of ['nagisa_1330', 'nagisa_1360']) {
      const wishTarget = plannerTargets.find((target: { id: string }) => target.id === wishId)
      assert.ok(wishTarget)
      assert.equal(clearRequirementLabel(2, lang, title, wishTarget), expected)
    }

    assert.equal(clearRequirementLabel(1, lang, title), title('nagisa_2010'))
    assert.equal(clearRequirementLabel(compositeFlag, lang, title, compositeTarget), title(compositeOverride))

    const missing = savePointsForGuide(new Set(), index, lang).get(saveMenu)!.missing
    assert.ok(missing.includes(expected), `${lang} save-point missing should include ${expected}`)
    const absent = ui.ui_plan_clear_absent.replace('{target}', expected)
    assert.ok(missing.includes(absent), `${lang} save-point missing should include ${absent}`)
  }
})

test('canonical retry rules project from jumps onto parentRetry and menus without aside duplication', () => {
  const retryNode: Parameters<typeof retryRuleFor>[0] = {
    id: 'opt_1',
    kind: 'option',
    text: 'Option 1',
    routeBadges: [],
    jumps: [
      {
        kind: 'retry',
        target: { sectionId: 'test', nodeId: 'menu_1' },
        internal: true,
        retry: { kind: 'conditional-retry', text: 'Rule A' },
      },
    ],
  }
  const plainRetryNode: Parameters<typeof retryRuleFor>[0] = {
    id: 'opt_2',
    kind: 'option',
    text: 'Option 2',
    asideNotes: ['Level note'],
    routeBadges: [],
    jumps: [{ kind: 'retry', target: { sectionId: 'test', nodeId: 'menu_1' }, internal: true }],
  }
  assert.deepEqual(retryRuleFor(retryNode), {
    parentId: 'menu_1',
    kind: 'conditional-retry',
    trigger: 'Rule A',
  })
  assert.equal(retryRuleFor(plainRetryNode), undefined)

  const menu: SteamMenu = {
    scriptMenuId: 'm1',
    parentId: 'menu_1',
    role: 'live-choice',
    choices: [
      { index: 0, text: 'Option 1', nodeId: 'opt_1' },
      { index: 1, text: 'Option 2', nodeId: 'opt_2' },
      { index: 2, text: 'Exit', nodeId: null, outcome: { kind: 'exit', text: 'Leave' } },
    ],
  }
  const [projected] = attachRetryOutcomes([menu], [retryNode, plainRetryNode])
  assert.deepEqual(projected.choices[0].outcome, { kind: 'conditional-retry', text: 'Rule A' })
  assert.equal(projected.choices[1].outcome, undefined)
  assert.deepEqual(projected.choices[2].outcome, { kind: 'exit', text: 'Leave' })
})

test('NodeDetailHeader planner badges, ending safeTag card slots, and path-scoped optionGroups guardrail', async () => {
  const ui = JSON.parse(fs.readFileSync('packages/web/messages/en.json', 'utf8')) as Record<string, string>
  const [{ NodeDetailPanel }, { FlowchartNodeCard }, { loadUi }] = await Promise.all([
    server.ssrLoadModule('/src/node-detail-panel.tsx'),
    server.ssrLoadModule('/src/flowchart-node-card.tsx'),
    server.ssrLoadModule('/src/i18n.ts'),
  ])
  await loadUi('en')

  // 1. NodeDetailHeader renders inline planner status badges matching FlowchartNodeCard
  const apr16 = guide.sections.get('public/apr-16')!
  const apr16Localized = localizeSection(apr16, readLocale('en', 'sections/public/apr-16.json').values, {
    choices: liveChoiceNodes(menuTable),
    liveMenuIds: [...liveChoices],
  })
  const sampleNode = apr16Localized.nodes.find((node) => node.id === 'apr16_0430')!
  const apr16Attribution = buildOptionAttribution(apr16Localized, eventMarks)
  const baseDrawerProps = {
    data: apr16Localized,
    node: sampleNode,
    attribution: apr16Attribution,
    lang: 'en' as const,
    chapterHeading: apr16Localized.title,
    jumpToNode: () => {},
    navigateNode: () => {},
  }
  const noneHeader = renderSurface(NodeDetailPanel, baseDrawerProps).split('</header>')[0]
  for (const label of [ui.ui_plan_key_choice, ui.ui_plan_path, ui.ui_plan_trap]) {
    assert.ok(!noneHeader.includes(label), `drawer without planner should omit ${label}`)
  }
  for (const [planner, label] of [
    ['critical', ui.ui_plan_key_choice],
    ['path', ui.ui_plan_path],
    ['trap', ui.ui_plan_trap],
  ] as const) {
    const header = renderSurface(NodeDetailPanel, { ...baseDrawerProps, planner }).split('</header>')[0]
    assert.ok(header.includes(label), `drawer with planner=${planner} should include ${label}`)
    assert.ok(
      !header.includes('data-placement="corner"') && !header.includes('-top-2.5'),
      `drawer planner=${planner} badge must be inline, not corner-placed`,
    )
    if (planner !== 'trap') {
      assert.ok(header.includes('data-placement="inline"'), `drawer planner=${planner} badge should be inline`)
    }
  }

  // 2. Ending cardSlots include safeTag, measureCardHeight accounts for it, and FlowchartNodeCard renders it on dark surface
  const afterStory = guide.sections.get('after-story')!
  const afterLocalized = localizeSection(afterStory, readLocale('en', 'sections/after-story.json').values, {
    choices: liveChoiceNodes(menuTable),
    liveMenuIds: [...liveChoices],
  })
  const afterAttribution = buildOptionAttribution(afterLocalized, eventMarks)
  const endingNode = afterLocalized.nodes.find((node) => node.id === 'after_story_1860')!
  const safeTag = endingNode.endingMeta!.safeTag
  const slots = cardSlots(afterLocalized, endingNode, afterAttribution)
  assert.ok(slots.badges.some((badge) => badge.kind === 'safeTag' && badge.label === safeTag))
  const withoutSafeTag = { ...slots, badges: slots.badges.filter((badge) => badge.kind !== 'safeTag') }
  assert.ok(measureCardHeight(slots) > measureCardHeight(withoutSafeTag))

  const endingCardHtml = renderSurface(FlowchartNodeCard, {
    slots,
    kind: 'quit',
    lang: 'en',
    positiveEnding: true,
    planner: 'path',
    onPrimary: () => {},
  })
  assert.ok(endingCardHtml.includes(safeTag), 'FlowchartNodeCard should render ending safeTag')
  assert.ok(
    endingCardHtml.includes('data-surface="dark"') && endingCardHtml.includes('text-[#fff8e8]'),
    'ending card safeTag should use dark-surface badge styling',
  )
  assert.ok(
    endingCardHtml.includes('data-placement="corner"') && endingCardHtml.includes('absolute -top-2.5 right-2'),
    'FlowchartNodeCard PathBadge should preserve corner placement',
  )

  // 3. Guardrail: path-scoped optionGroups menus keep empty header eventMarks
  const pathScopedMenus = [
    ['after-story', 'after_story_0670'],
    ['nagisa', 'nagisa_0300'],
    ['nagisa', 'nagisa_0450'],
    ['nagisa', 'nagisa_0830'],
    ['public/apr-15', 'apr15_0110'],
    ['public/apr-15', 'apr15_0170'],
    ['public/apr-17', 'apr17_0360'],
    ['public/apr-17', 'apr17_0450'],
    ['public/apr-20', 'apr20_0120'],
  ] as const
  for (const [sectionId, nodeId] of pathScopedMenus) {
    const neutral = guide.sections.get(sectionId)!
    const localized = localizeSection(neutral, readLocale('en', `sections/${sectionId}.json`).values, {
      choices: liveChoiceNodes(menuTable),
      liveMenuIds: [...liveChoices],
    })
    const node = localized.nodes.find((item) => item.id === nodeId)!
    const attribution = buildOptionAttribution(localized, eventMarks)
    const facts = nodeFacts(localized, node, 'en', { attribution, skipExplanation: () => undefined })
    assert.ok(facts.paths.length > 0, `${nodeId} should have path-scoped optionGroups`)
    assert.deepEqual(facts.eventMarks, [], `${nodeId} must omit menu-header eventMarks`)
  }
})

test('nagisa_1630 and apr20 Kappei option asides preserve linked ending mappings across all locales', () => {
  const nagisaNeutral = guide.sections.get('nagisa')!
  const apr20Neutral = guide.sections.get('public/apr-20')!
  const kappeiNeutral = guide.sections.get('kappei')!
  for (const lang of ['en', 'zh', 'ja'] as const) {
    const core = readLocale(lang, 'core.json').values
    const nagisaValues = readLocale(lang, 'sections/nagisa.json').values
    const apr20Values = readLocale(lang, 'sections/public/apr-20.json').values
    const kappeiValues = readLocale(lang, 'sections/kappei.json').values
    const nodeIndex = new Map<string, { sectionId: string; text: string }>([
      ...nagisaNeutral.nodes.map((n) => [n.id, { sectionId: 'nagisa', text: nagisaValues[n.textId] ?? n.id }] as const),
      ...apr20Neutral.nodes.map(
        (n) => [n.id, { sectionId: 'public/apr-20', text: apr20Values[n.textId] ?? n.id }] as const,
      ),
      ...kappeiNeutral.nodes.map((n) => [n.id, { sectionId: 'kappei', text: kappeiValues[n.textId] ?? n.id }] as const),
    ])

    const localizedNagisa = localizeSection(nagisaNeutral, nagisaValues, {
      core,
      nodeIndex,
      choices: liveChoiceNodes(menuTable),
      liveMenuIds: [...liveChoices],
    })
    const nagisa1630 = localizedNagisa.nodes.find((item) => item.id === 'nagisa_1630')!
    assert.equal(nagisa1630.asideNotes?.length, 1, `${lang} nagisa_1630 should have its linked manual aside`)
    const nagisaLinkedIds = (nagisa1630.asideNoteSegments?.[0] ?? []).flatMap((seg) =>
      seg.kind === 'ref' && seg.ref.kind === 'node' ? [seg.ref.nodeId] : [],
    )
    for (const id of ['nagisa_1660', 'nagisa_1700', 'nagisa_1710']) {
      assert.ok(nagisaLinkedIds.includes(id), `${lang} nagisa_1630 aside should link ${id}`)
    }

    const localizedApr20 = localizeSection(apr20Neutral, apr20Values, {
      core,
      nodeIndex,
      choices: liveChoiceNodes(menuTable),
      liveMenuIds: [...liveChoices],
    })
    for (const nodeId of ['apr20_0170', 'apr20_0190', 'apr20_0230']) {
      const node = localizedApr20.nodes.find((item) => item.id === nodeId)!
      assert.equal(node.asideNotes?.length, 1, `${lang} ${nodeId} should have its linked manual aside`)
      const linkedIds = (node.asideNoteSegments?.[0] ?? []).flatMap((seg) =>
        seg.kind === 'ref' && seg.ref.kind === 'node' ? [seg.ref.nodeId] : [],
      )
      for (const id of ['kappei_0270', 'kappei_0250', 'kappei_0260', 'kappei_0180', 'kappei_0200', 'kappei_0190']) {
        assert.ok(linkedIds.includes(id), `${lang} ${nodeId} aside should link ${id}`)
      }
    }
  }
})

test('apr15_0050 derived deadline hint qualifies Kotomi route loss on April 17 after apr15_0030 across all locales', () => {
  const apr15Neutral = guide.sections.get('public/apr-15')!
  const apr16Neutral = guide.sections.get('public/apr-16')!
  const apr17Neutral = guide.sections.get('public/apr-17')!
  for (const lang of ['en', 'zh', 'ja'] as const) {
    const core = readLocale(lang, 'core.json').values
    const apr15Values = readLocale(lang, 'sections/public/apr-15.json').values
    const apr16Values = readLocale(lang, 'sections/public/apr-16.json').values
    const apr17Values = readLocale(lang, 'sections/public/apr-17.json').values
    const nodeIndex = new Map<string, { sectionId: string; text: string }>([
      ...apr15Neutral.nodes.map(
        (n) => [n.id, { sectionId: 'public/apr-15', text: apr15Values[n.textId] ?? n.id }] as const,
      ),
      ...apr16Neutral.nodes.map(
        (n) => [n.id, { sectionId: 'public/apr-16', text: apr16Values[n.textId] ?? n.id }] as const,
      ),
      ...apr17Neutral.nodes.map(
        (n) => [n.id, { sectionId: 'public/apr-17', text: apr17Values[n.textId] ?? n.id }] as const,
      ),
    ])

    const localizedApr15 = localizeSection(apr15Neutral, apr15Values, {
      core,
      nodeIndex,
      choices: liveChoiceNodes(menuTable),
      liveMenuIds: [...liveChoices],
    })
    const apr150050 = localizedApr15.nodes.find((item) => item.id === 'apr15_0050')!
    const segs = apr150050.comment?.selectSegments ?? []
    const linkedIds = segs.flatMap((seg) => (seg.kind === 'ref' && seg.ref.kind === 'node' ? [seg.ref.nodeId] : []))
    for (const id of ['apr15_0060', 'apr16_0260', 'apr15_0030', 'apr17_0010']) {
      assert.ok(linkedIds.includes(id), `${lang} apr15_0050 deadline hint should link ${id}`)
    }
    const routeRefs = segs.flatMap((seg) => (seg.kind === 'ref' && seg.ref.kind === 'route' ? [seg.ref.routeId] : []))
    assert.ok(routeRefs.includes('kotomi'), `${lang} apr15_0050 deadline hint should link kotomi route`)
  }
})
