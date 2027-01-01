import { formatConditionFormula, formulaOutcomes } from '@clannad/core/condition-formula'
import { languageFromPrefix } from '@clannad/core/language'
import { buildOptionAttribution } from '@clannad/core/option-events'
import { loadGuide, readGuideJson } from '../planner/guide-loader.ts'
import type { NeutralSection, Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { checkEndingCautions } from '../web/validate-guide.ts'
import { selectSegmentText } from '../../packages/web/src/comment-template.ts'
import { liveChoiceNodes, localizeMenus, localizeSection } from '../../packages/web/src/localize-guide.ts'
import { nodeFacts } from '../../packages/web/src/presentation.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { commentContext, eventMarks, guide, liveChoices, menuTable, readLocale } from './guide-fixture.ts'

const choices = liveChoiceNodes(menuTable)
const liveMenuIds = [...liveChoices]

function localize(sectionId: string, lang: (typeof searchLocales)[number]) {
  return localizeSection(guide.sections.get(sectionId)!, readLocale(lang, `sections/${sectionId}.json`).values, {
    ...commentContext(lang),
    choices,
    liveMenuIds,
  })
}

test('April 28 menus own their skip cautions and baseball bad endings keep only their own guidance', () => {
  for (const lang of searchLocales) {
    const cards = new Map(localize('gunfight', lang).nodes.map((node) => [node.id, node]))
    for (const [id, expected] of [
      ['gunfight_0570', ['apr18_0330', 'apr18_0340', 'gunfight_0540', 'gunfight_0560', 'gunfight_0570']],
      ['gunfight_0630', ['apr20_0210', 'apr20_0230', 'gunfight_0630']],
    ] as const) {
      const comment = cards.get(id)!.comment!
      assert.ok(comment.caution.trim())
      const links = comment.cautionSegments!.flatMap((s) =>
        s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [],
      )
      assert.deepEqual(links.sort(), expected)
    }
    for (const id of ['gunfight_0770', 'gunfight_0780', 'gunfight_0830', 'gunfight_0810']) {
      const ending = cards.get(id)!
      assert.ok(ending.endingMeta?.safeTag)
      assert.equal(ending.comment!.caution, '')
      assert.equal(ending.comment!.cautionSegments, undefined)
    }
  }
})

test('ending cautions must be distinct within a section', () => {
  const section = guide.sections.get('gunfight')!
  const rules = guide.routeRules.get('en')!
  const first = rules.gunfight_0570
  const check = (ok: unknown, message: string) => assert.ok(ok, message)
  checkEndingCautions(section, { gunfight_0770: first, gunfight_0780: rules.gunfight_0630 }, check)
  assert.throws(
    () => checkEndingCautions(section, { gunfight_0770: first, gunfight_0780: structuredClone(first) }, check),
    /duplicate ending caution.*gunfight_0770.*gunfight_0780/,
  )
})

test('event summaries follow the graduation bypass and shared date and icon labels', () => {
  const story = readGuideJson('sections/after-story.json') as NeutralSection
  const role = story.nodes.find((n) => n.id === 'after_story_0670')!.comment!.optionGroups[0].eventRoles![0]
  assert.ok(role.role === 'alternative')
  role.bypass.nodeId = 'nagisa_1600'
  const changed = loadGuide((file) => {
    if (file === 'sections/after-story.json') return story
    const raw = readGuideJson(file)
    if (file.endsWith('/core.json')) {
      const { values } = raw as { values: Record<string, string> }
      values['event.Spell.label'] = '◆'
      values['section.public/apr-24.title'] = '◇'
    }
    return raw
  })
  for (const lang of searchLocales) {
    const rules = changed.routeRules.get(lang)!
    const summary = rules.after_story_1540.summary!
    assert.ok(
      summary.some(
        (s) =>
          s.kind === 'ref' &&
          s.ref.kind === 'node' &&
          s.ref.nodeId === role.bypass.nodeId &&
          s.text === changed.buildNodeIndex(lang)[role.bypass.nodeId].text,
      ),
    )
    for (const id of ['apr23_0660', 'sunohara_0020', 'yukine_0050']) {
      const text = selectSegmentText(rules[id].summary!)
      assert.equal(text.includes('◆'), id !== 'sunohara_0020')
      assert.equal(text.includes('◇'), id !== 'apr23_0660')
    }
  }
})

test('lunch and invitation summaries follow changes to the formula and skip entrance', () => {
  const day = readGuideJson('sections/public/apr-18.json') as NeutralSection
  const rule = day.nodes.find((n) => n.id === 'apr18_0770')!.conditionFormula
  assert.ok(rule?.kind === 'any')
  const excluded = rule.items.find((i) => i.kind === 'all')?.items.find((i) => i.kind === 'not')?.expr
  assert.ok(excluded?.kind === 'picked')
  excluded.ref.nodeId = 'apr16_0430'
  const skips = structuredClone(guide.skipCauses)
  skips.causes.nagisa_0110.expr.items[0].ref.nodeId = 'nagisa_0100'
  const changed = loadGuide((file) => {
    if (file === 'sections/public/apr-18.json') return day
    if (file === 'skip-causes.json') return skips
    return readGuideJson(file)
  })
  for (const [id, before, after] of [
    ['apr18_0770', 'apr16_0420', 'apr16_0430'],
    ['nagisa_0950', 'apr23_1120', 'apr23_1110'],
  ]) {
    const summary = changed.routeRules.get('en')![id].summary!
    const refs = summary.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : []))
    assert.ok(refs.includes(after) && !refs.includes(before))
    assert.ok(selectSegmentText(summary).includes(changed.buildNodeIndex('en')[after].text))
  }
})

test('route hints only bind the committing answer when a sibling can enter another route automatically', () => {
  const apr24 = localize('public/apr-24', 'en')
  const cards = new Map(apr24.nodes.map((node) => [node.id, node]))
  for (const [menu, option] of [
    ['apr24_0380', 'apr24_0390'],
    ['apr24_0450', 'apr24_0470'],
    ['apr24_0820', 'apr24_0830'],
  ]) {
    const refs = cards
      .get(menu)!
      .comment!.selectSegments!.flatMap((segment) =>
        segment.kind === 'ref' && segment.ref.kind === 'node' ? [segment.ref.nodeId] : [],
      )
    assert.deepEqual(refs, [option])
  }
})

test('a selection hint leaves both reachable ending links intact even when their labels collide', () => {
  const context = commentContext('en')
  const endings = ['kappei_0250', 'kappei_0260']
  for (const id of endings) context.nodeIndex.get(id)!.text = '≡'
  const id = 'public/apr-20'
  const section = localizeSection(guide.sections.get(id)!, readLocale('en', `sections/${id}.json`).values, context)
  const choice = section.nodes.find((n) => n.id === 'apr20_0120')!
  assert.ok(choice.comment?.selectSegments.length)
  const links = choice.asideNoteSegments?.flatMap(
    (line) =>
      line?.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' && s.text === '≡' ? [s.ref.nodeId] : [])) ?? [],
  )
  assert.deepEqual(links, endings)
})

test('School Life guidance keeps Yukine event outcomes separate from dated paths', () => {
  for (const key of searchLocales) {
    for (const [id, dates, targets] of [
      [
        'apr15_0110',
        ['4/15', undefined, undefined, undefined],
        ['yukine_0050', 'yukine_0140', 'yukine_0160', 'yukine_0190', 'yukine_0200'],
      ],
      ['apr17_0450', ['4/16', '4/17', '4/18', undefined], ['yukine_0050', 'yukine_0250', 'yukine_0440']],
    ] as const) {
      const section = localize(guide.owners.get(id)!, key)
      const rows = section.nodes.find((n) => n.id === id)!.derivedRules!
      assert.deepEqual(
        rows.map((row) => row.date),
        dates,
        id,
      )
      const outcome = rows.at(-1)!
      assert.equal(outcome.kind, 'outcome')
      const links = outcome.segments.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : []))
      assert.deepEqual(new Set(links), new Set(targets), id)
    }
  }
})

test('loop hints distinguish skill retries and link the correct continuations across locales', () => {
  for (const key of searchLocales) {
    const lang = languageFromPrefix(key)!
    const context = commentContext(key)
    const steamMenus = localizeMenus(
      menuTable,
      readLocale(key, 'menus.json').values,
      context.nodeIndex,
      guide.exits,
      context.core,
      key,
    )
    const fuuko = localize('fuuko', key)
    const fuukoAttribution = buildOptionAttribution(fuuko, eventMarks)
    const factsFor = (section: Section, attribution: ReturnType<typeof buildOptionAttribution>, id: string) =>
      nodeFacts(
        section,
        section.nodes.find((item) => item.id === id)!,
        lang,
        { attribution, steamMenus, skipExplanation: () => undefined },
      )

    for (const [menuId, unconditionalIds, conditionalIds] of [
      ['fuuko_0190', ['fuuko_0410', 'fuuko_0420'], ['fuuko_0200', 'fuuko_0210']],
      ['fuuko_0490', ['fuuko_0510', 'fuuko_0520'], ['fuuko_0500', 'fuuko_0530']],
    ] as const) {
      const facts = factsFor(fuuko, fuukoAttribution, menuId)
      assert.equal(facts.hint, undefined, `${key} ${menuId} should omit redundant choice hint`)
      const byOption = new Map(facts.menus.flatMap((menu) => menu.choices.map((c) => [c.nodeId, c])))
      for (const optionId of unconditionalIds) {
        const outcome = byOption.get(optionId)?.outcome
        assert.equal(outcome?.kind, 'retry', `${key} ${menuId} -> ${optionId} should derive unconditional retry`)
      }
      for (const optionId of conditionalIds) {
        assert.equal(
          byOption.get(optionId)?.outcome?.kind,
          'conditional-retry',
          `${key} ${menuId} -> ${optionId} should derive conditional retry`,
        )
      }
    }

    const facts0660 = factsFor(fuuko, fuukoAttribution, 'fuuko_0660')
    const choices0660 = new Map(facts0660.menus.flatMap((menu) => menu.choices.map((c) => [c.nodeId, c])))
    assert.equal(choices0660.get('fuuko_0700')?.outcome?.kind, 'retry', `${key} fuuko_0700 should derive retry`)
    assert.equal(choices0660.get('fuuko_0680')?.outcome?.kind, 'conditional-retry')
    assert.equal(choices0660.get('fuuko_0710')?.outcome?.kind, 'conditional-retry')
    assert.ok(facts0660.hint, `${key} fuuko_0660 should retain non-derivable April 29 rules`)
    const refNodeIds = facts0660.hint.segments.flatMap((s) =>
      s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [],
    )

    assert.ok(!refNodeIds.includes('fuuko_0700'))
    assert.ok(refNodeIds.includes('fuuko_0720'))

    for (const [sectionId, nodeId, links] of [
      ['public/apr-18', 'apr18_0420', ['apr18_0440', 'apr18_0430', 'apr18_0450', 'apr18_0440']],
      ['gunfight', 'gunfight_0180', ['gunfight_0190', 'gunfight_0200', 'gunfight_0210', 'gunfight_0190']],
      ['nagisa', 'nagisa_0530', ['nagisa_0300', 'nagisa_0950', 'nagisa_0120', 'nagisa_0980', 'nagisa_1100']],
      ['sunohara', 'sunohara_0160', ['sunohara_0010', 'sunohara_0020', 'sunohara_0030']],
      ['public/apr-23', 'apr23_1030', []],
      ['kappei', 'kappei_0120', []],
    ] as const) {
      const neutral = guide.sections.get(sectionId)!
      const values = { ...readLocale(key, `sections/${sectionId}.json`).values }
      for (const id of links) values[`node.${id}.text`] = '≡'
      const localized = localizeSection(neutral, values, { ...context, choices, liveMenuIds })
      const facts = factsFor(localized, buildOptionAttribution(localized, eventMarks), nodeId)
      assert.ok(facts.hint && selectSegmentText(facts.hint.segments).trim(), `${key} ${nodeId} must retain hint`)
      assert.deepEqual(
        facts.hint.segments.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [])),
        links,
      )
    }
  }
})

test('cascaded condition formulaRef derives shared downstream outcomes instead of target local branches', () => {
  const { yes, no } = formulaOutcomes(guide.sections.get('fuuko')!, 'fuuko_1600', 'fuuko_1660')
  assert.equal(yes.id, 'fuuko_1700')
  assert.equal(no.id, 'fuuko_1850')
})

test('non-condition formulaRef omits condition branch outcome while condition nodes keep their branch outcomes', () => {
  const nagisaNeutral = guide.sections.get('nagisa')!
  const nagisa1600Branches = formulaOutcomes(nagisaNeutral, 'nagisa_1600')
  const fuukoNeutral = guide.sections.get('fuuko')!
  const fuuko1600Branches = formulaOutcomes(fuukoNeutral, 'fuuko_1600', 'fuuko_1660')

  for (const lang of searchLocales) {
    const nagisa = localize('nagisa', lang)
    const nagisaCards = new Map(nagisa.nodes.map((node) => [node.id, node]))
    const nagisa0290 = nagisaCards.get('nagisa_0290')!
    const nagisa1600 = nagisaCards.get('nagisa_1600')!
    const nagisa1600Rules = nagisa1600.derivedRules!
    const nagisa0290Rules = nagisa0290.derivedRules!

    assert.deepEqual(
      nagisa1600Rules.map((rule) => rule.kind),
      ['case', 'case', 'case', 'case', 'case', 'outcome'],
      `${lang} nagisa_1600 rule kinds`,
    )
    const nagisa1600Outcome = selectSegmentText(nagisa1600Rules.at(-1)!.segments)
    assert.ok(
      nagisa1600Outcome.includes(nagisaCards.get(nagisa1600Branches.yes.id)!.text) &&
        nagisa1600Outcome.includes(nagisaCards.get(nagisa1600Branches.no.id)!.text),
      `${lang} nagisa_1600 outcome should name both localized branches`,
    )

    assert.deepEqual(
      nagisa0290Rules.map((rule) => rule.kind),
      ['case', 'case', 'case', 'case', 'case', 'outcome'],
      `${lang} nagisa_0290 should keep 5 case rules and only its teamOverview outcome`,
    )
    assert.deepEqual(
      nagisa0290Rules.slice(0, 5),
      nagisa1600Rules.slice(0, 5),
      `${lang} nagisa_0290 should keep the 5 borrowed teammate case rules`,
    )
    assert.deepEqual(
      nagisa0290Rules.at(-1),
      guide.routeRules.get(lang)!.nagisa_0290.rules![0],
      `${lang} nagisa_0290 should keep its routeRules teamOverview outcome`,
    )
    assert.notEqual(
      selectSegmentText(nagisa0290Rules.at(-1)!.segments),
      nagisa1600Outcome,
      `${lang} nagisa_0290 must not emit nagisa_1600 condition branch outcome`,
    )

    const fuuko = localize('fuuko', lang)
    const fuukoCards = new Map(fuuko.nodes.map((node) => [node.id, node]))
    const fuuko1600Rules = fuukoCards.get('fuuko_1600')!.derivedRules!
    assert.deepEqual(
      fuuko1600Rules.map((rule) => rule.kind),
      ['case', 'case', 'case', 'outcome'],
      `${lang} fuuko_1600 rule kinds`,
    )
    const fuuko1600Outcome = selectSegmentText(fuuko1600Rules.at(-1)!.segments)
    assert.ok(
      fuuko1600Outcome.includes(fuukoCards.get(fuuko1600Branches.yes.id)!.text) &&
        fuuko1600Outcome.includes(fuukoCards.get(fuuko1600Branches.no.id)!.text),
      `${lang} fuuko_1600 outcome should name both cascaded localized branches`,
    )
  }

  // Direct formatConditionFormula coverage when branch labels are omitted vs provided (both any and atLeast).
  const context = commentContext('en')
  const anyFormula = nagisaNeutral.nodes.find((n) => n.id === 'nagisa_1600')!.conditionFormula!
  const anyWithoutOutcome = formatConditionFormula(anyFormula, 'en', context.nodeIndex, context.core, {})
  assert.deepEqual(
    anyWithoutOutcome.map((rule) => rule.kind),
    ['case', 'case', 'case', 'case', 'case'],
  )

  const atLeastNode = [...guide.sections.values()]
    .flatMap((section) => section.nodes)
    .find((node) => node.conditionFormula?.kind === 'atLeast')!
  assert.ok(atLeastNode?.conditionFormula?.kind === 'atLeast')
  const atLeastWithoutOutcome = formatConditionFormula(
    atLeastNode.conditionFormula,
    'en',
    context.nodeIndex,
    context.core,
    {},
  )
  assert.ok(atLeastWithoutOutcome.length > 0 && atLeastWithoutOutcome.every((rule) => rule.kind === 'checklist'))
  const atLeastWithOutcome = formatConditionFormula(
    atLeastNode.conditionFormula,
    'en',
    context.nodeIndex,
    context.core,
    { trueBranch: 'Yes', falseBranch: 'No' },
  )
  assert.equal(atLeastWithOutcome.at(-1)?.kind, 'outcome')
})

test('path-scoped optionGroups menus keep empty header eventMarks', () => {
  let checked = 0
  for (const sectionId of guide.sections.keys()) {
    const localized = localize(sectionId, 'en')
    const attribution = buildOptionAttribution(localized, eventMarks)
    for (const node of localized.nodes) {
      if (!attribution.pathGroupsByParent.has(node.id)) continue
      const nodeId = node.id
      const facts = nodeFacts(localized, node, 'en', { attribution, skipExplanation: () => undefined })
      assert.ok(facts.paths.length > 0, `${nodeId} should have path-scoped optionGroups`)
      assert.deepEqual(facts.eventMarks, [], `${nodeId} must omit menu-header eventMarks`)
      checked++
    }
  }
  assert.ok(checked > 0, 'Expected at least one path-scoped menu')
})

test('optional episodes bind live questions and bind each hallway to its own endings', () => {
  const rules = guide.routeRules.get('en')!
  for (const id of ['fuuko_0940', 'apr22_0090', 'apr18_0550', 'gunfight_0300']) {
    assert.ok(rules[id].aside?.length, id)
  }
  assert.equal(rules.tomoyo_0650?.aside, undefined)
  const destinations = (id: string) =>
    rules[id].aside!.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : []))
  assert.deepEqual(destinations('apr26_0230'), ['apr26_0260'])
  assert.deepEqual(destinations('gunfight_0300'), ['gunfight_0400', 'gunfight_0470', 'gunfight_0450'])
})

test('School Life guidance links the re-entry and deferred meeting choices in each locale', () => {
  for (const lang of searchLocales) {
    const rules = guide.routeRules.get(lang)!
    const choices = (id: string) =>
      rules[id].select!.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : []))
    assert.ok(choices('apr16_0410').includes('apr18_0530'))
    assert.ok(!choices('apr16_0410').includes('apr18_0540'))
    assert.deepEqual(choices('apr22_0500').slice(-2), ['apr20_0220', 'apr22_0140'])
    assert.ok(
      rules.apr24_0490.summary?.some((s) => s.kind === 'ref' && s.ref.kind === 'node' && s.ref.nodeId === 'apr22_0510'),
    )
  }
})
