import { languageFromPrefix } from '@clannad/core/language'
import { buildOptionAttribution } from '@clannad/core/option-events'
import type { Section } from '@clannad/core/types'
import assert from 'node:assert/strict'
import { test } from 'vitest'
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

test('School Life guidance keeps the dated paths, scoped visits and route alternatives in all locales', () => {
  const expected = [
    [
      'apr15_0110',
      ['4/15', undefined, undefined, undefined],
      [
        'apr15_0120',
        'apr15_0160',
        'apr15_0270',
        'kotomi',
        'tomoyo_0950',
        'nagisa',
        'fuuko',
        'tomoyo_0520',
        'yukine_0050',
        'yukine_0140',
        'yukine_0160',
        'yukine_0190',
        'yukine_0200',
      ],
    ],
    [
      'apr17_0450',
      ['4/16', '4/17', '4/18', undefined],
      [
        'apr16_0410',
        'apr16_0420',
        'apr16_0430',
        'apr17_0460',
        'apr17_0490',
        'apr17_0530',
        'apr18_0310',
        'apr18_0350',
        'fuuko',
        'yukine_0050',
        'yukine_0250',
        'yukine_0440',
      ],
    ],
    [
      'apr18_0290',
      [undefined, undefined],
      ['apr18_0300', 'kotomi', 'fuuko', 'apr18_0310', 'apr18_0350', 'apr18_0320', 'apr16_0420', 'apr17_0440'],
    ],
    [
      'apr20_0270',
      ['4/20', '4/21', undefined],
      ['apr20_0290', 'tomoyo', 'yukine', 'public', 'misae', 'apr21_0590', 'apr21_0640'],
    ],
  ] as const
  for (const key of searchLocales) {
    const context = commentContext(key)
    for (const [id, dates, refs] of expected) {
      const section = localize(guide.owners.get(id)!, key)
      const rows = section.nodes.find((n) => n.id === id)!.derivedRules!
      assert.deepEqual(
        rows.map((row) => row.date),
        dates,
        id,
      )
      const links = rows.flatMap((row) => row.segments.filter((s) => s.kind === 'ref'))
      assert.deepEqual(
        new Set(links.map(({ ref }) => (ref.kind === 'node' ? ref.nodeId : ref.routeId))),
        new Set(refs),
        id,
      )
      for (const { ref, text } of links)
        assert.equal(
          text,
          ref.kind === 'node' ? context.nodeIndex.get(ref.nodeId)!.text : context.routeText(ref.routeId),
          id,
        )
      if (id === 'apr18_0290') {
        const text = selectSegmentText(rows[1].segments)
        for (const d of [16, 17]) assert.ok(text.includes(context.core['section.public/apr-' + d + '.title']), id)
      }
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
        assert.ok(outcome?.text.trim(), `${key} ${menuId} -> ${optionId} should carry retry outcome text`)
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
    assert.ok(choices0660.get('fuuko_0700')?.outcome?.text.trim(), `${key} fuuko_0700 should carry retry text`)
    assert.equal(choices0660.get('fuuko_0680')?.outcome?.kind, 'conditional-retry')
    assert.equal(choices0660.get('fuuko_0710')?.outcome?.kind, 'conditional-retry')
    assert.ok(facts0660.hint, `${key} fuuko_0660 should retain non-derivable April 29 rules`)
    const hintText = selectSegmentText(facts0660.hint.segments)
    assert.doesNotMatch(hintText, /\{\d+\}/, `${key} fuuko_0660 hint must resolve all placeholders`)
    assert.equal(hintText.split('\n').length, 3, `${key} fuuko_0660 hint should keep heading and bullets 2 and 3`)
    const refNodeIds = facts0660.hint.segments.flatMap((s) =>
      s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : [],
    )
    assert.deepEqual(
      refNodeIds,
      ['fuuko_0720', 'fuuko_0630', 'fuuko_0650', 'fuuko_0670', 'fuuko_0690'],
      `${key} fuuko_0660 hint should link bullets 2 and 3 without referencing fuuko_0700`,
    )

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
      if (!links.length) assert.equal(selectSegmentText(facts.hint.segments), context.core['loop.master'])
    }
  }
})

test('cascaded condition formulaRef derives shared downstream outcomes instead of target local branches', () => {
  const fuuko = localize('fuuko', 'en')
  const fuuko1600 = fuuko.nodes.find((n) => n.id === 'fuuko_1600')!
  const outcomeRule = fuuko1600.derivedRules?.find((r) => r.kind === 'outcome')
  assert.ok(outcomeRule, 'fuuko_1600 should derive an outcome rule from fuuko_1660')
  const outcomeText = outcomeRule.segments.map((s) => s.text).join('')
  assert.ok(outcomeText.includes('Fuko’s True Ending'), outcomeText)
  assert.ok(outcomeText.includes('Fuko’s Bad Ending'), outcomeText)
  assert.ok(!outcomeText.includes('Call out to it'), outcomeText)
  assert.ok(!outcomeText.includes('Keep watching'), outcomeText)
})

test('exclusion asides keep each answer linked to its own ending and explain the deciding condition', () => {
  for (const lang of searchLocales) {
    function links(section: Section, id: string) {
      return section.nodes
        .find((n) => n.id === id)!
        .asideNoteSegments?.map(
          (line) => new Set(line?.flatMap((s) => (s.kind === 'ref' && s.ref.kind === 'node' ? [s.ref.nodeId] : []))),
        )
    }
    assert.deepEqual(links(localize('nagisa', lang), 'nagisa_1630'), [
      new Set(['nagisa_1640', 'nagisa_2010', 'nagisa_1700', 'nagisa_1710']),
      new Set(['nagisa_1650', 'nagisa_1710', 'nagisa_2010']),
      new Set(['nagisa_1640', 'nagisa_1660', 'nagisa_1710', 'nagisa_1700']),
    ])
    const april = localize('public/apr-20', lang)
    for (const id of ['apr20_0170', 'apr20_0190', 'apr20_0230']) {
      assert.deepEqual(links(april, id), [
        new Set(['kappei_0270', 'kappei_0250', 'kappei_0260']),
        new Set(['kappei_0180', 'kappei_0200', 'kappei_0250', 'kappei_0190', 'kappei_0260']),
      ])
    }
  }
})

test('path-scoped optionGroups menus keep empty header eventMarks', () => {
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
    const localized = localize(sectionId, 'en')
    const node = localized.nodes.find((item) => item.id === nodeId)!
    const attribution = buildOptionAttribution(localized, eventMarks)
    const facts = nodeFacts(localized, node, 'en', { attribution, skipExplanation: () => undefined })
    assert.ok(facts.paths.length > 0, `${nodeId} should have path-scoped optionGroups`)
    assert.deepEqual(facts.eventMarks, [], `${nodeId} must omit menu-header eventMarks`)
  }
})
