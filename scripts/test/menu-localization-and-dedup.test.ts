import { languageFromPrefix } from '@clannad/core/language'
import { boundMenus, uncardedExit } from '@clannad/core/menu-table'
import type { GraphNode } from '@clannad/core/types'
import assert from 'node:assert/strict'
import fs from 'node:fs'
import { test } from 'vitest'
import {
  deduplicateVisibleMenus,
  liveChoiceNodes,
  localizeMenus,
  localizeSection,
  menusForNode,
  type SteamMenu,
} from '../../packages/web/src/localize-guide.ts'
import { attachRetryOutcomes, retryRuleFor } from '../../packages/web/src/presentation.ts'
import { searchLocales } from '../../packages/web/src/search-types.ts'
import { commentContext, guide, menuTable, readLocale, sections } from './guide-fixture.ts'

test('localized exits fall back only for missing destinations and variants follow choice indices', () => {
  const choices = [0, 1].map((index) => ({
    index,
    serial: String(index),
    textId: 'option',
    outcome: { kind: 'exit' as const, textId: 'exit' },
  }))
  const {
    menus: [menu],
  } = localizeMenus(
    {
      alternatePrompts: {},
      menus: {
        m: {
          scene: 'scene',
          menuLine: 1,
          choices,
          variants: [
            { id: 'v', partnerId: 'partner', partnerNodeId: 'player', active: true, choices: [...choices].reverse() },
          ],
        },
      },
      bindings: [{ scriptMenuId: 'm', parentId: 'menu', role: 'live-choice', choiceNodes: [null, 'bound'] }],
      nodes: {},
    },
    { option: 'Leave', exit: 'Next day', partner: 'Partner' },
    undefined,
    { menu: 'next' },
    {},
    'en',
  )
  assert.deepEqual(
    menu.choices.map((c) => c.nodeId),
    ['next', 'bound'],
  )
  assert.deepEqual(
    menu.variants![0].choices.map((c) => c.nodeId),
    ['bound', undefined],
  )
})

test('bound menus preserve localized prompts and conditions show the matching choice history', () => {
  const bindings = boundMenus(menuTable)
  for (const lang of searchLocales) {
    const context = commentContext(lang)
    const { values } = readLocale(lang, 'menus.json')
    const { menus } = localizeMenus(menuTable, values, context.nodeIndex, guide.exits, context.core, lang)
    function checkPrompt(prompt: string | undefined, promptId: string | undefined, source: string) {
      assert.equal(prompt, promptId ? values[promptId] : undefined, source)
      if (promptId) {
        assert.ok(prompt && prompt.trim(), source)
        assert.doesNotMatch(prompt, /[\r\n]/, source)
      }
    }
    assert.equal(menus.length, bindings.length, lang)
    for (const menu of menus) {
      const source = lang + '/' + menu.parentId + ' ' + menu.scriptMenuId
      const script = menuTable.menus[menu.scriptMenuId]
      checkPrompt(menu.prompt, bindings[menus.indexOf(menu)].promptId, source)
      for (const variant of script.variants ?? []) {
        const localized = menu.variants?.find((item) => item.id === variant.id)
        assert.ok(localized, source + ' ' + variant.id)
        checkPrompt(localized.prompt, variant.promptId, source + ' ' + variant.id)
      }
      assert.ok(menu.choices.length, source)
      for (const choice of menu.choices) assert.ok(choice.text.trim(), source + ' choice ' + choice.index)
    }
    for (const section of sections) {
      const copy = readLocale(lang, 'sections/' + section.sectionId + '.json')
      for (const node of localizeSection(section, copy.values, context).nodes) {
        if (node.kind !== 'condition') continue
        for (const menu of menusForNode(node, menus)) assert.notEqual(menu.role, 'live-choice', lang + '/' + node.id)
      }
    }
  }
})

test('menusForNode handles own visible menus, condition fallback, empty filtering, and deduplication', () => {
  const makeNode = (id: string, kind: GraphNode['kind'], conditionRef?: GraphNode['conditionRef']): GraphNode => ({
    id,
    kind,
    text: id,
    routeBadges: [],
    jumps: [],
    ...(conditionRef && { conditionRef }),
  })
  const choiceA = { index: 0, text: 'Go', nodeId: 'a' }
  const choiceB = { index: 1, text: 'Stay', nodeId: 'b' }
  const mk = (
    scriptMenuId: string,
    parentId: string,
    role: string,
    choices: SteamMenu['choices'],
    extra: Partial<SteamMenu> = {},
  ): SteamMenu => ({ scriptMenuId, parentId, role, choices, ...extra })

  const ownHistorical = mk('own-1', 'cond_own', 'historical-choice', [choiceA, choiceB])
  const ownDuplicate = mk('own-2', 'cond_own', 'historical-choice', [choiceB, choiceA])
  const emptyOwn = mk('empty-1', 'cond_fallback', 'historical-choice', [])
  const sourceLive = mk('src-live-1', 'source_menu', 'live-choice', [choiceA, choiceB], { prompt: 'Which way?' })
  const sourceLiveDup = mk('src-live-2', 'source_menu', 'live-choice', [choiceB, choiceA], { prompt: 'Ignored' })
  const sourceEmptyLive = mk('src-live-empty', 'source_menu', 'live-choice', [])
  const sourceHistorical = mk(
    'src-hist',
    'source_menu',
    'historical-choice',
    [{ index: 0, text: 'Other', nodeId: 'c' }],
    {
      note: 'Should not be copied',
    },
  )
  const noteOnly = mk('note-only', 'event_note', 'historical-choice', [], { note: 'Visible via note' })
  const menus = [
    ownHistorical,
    ownDuplicate,
    emptyOwn,
    sourceLive,
    sourceLiveDup,
    sourceEmptyLive,
    sourceHistorical,
    noteOnly,
  ]
  const ref = { sectionId: 's', nodeId: 'source_menu' }

  assert.deepEqual(menusForNode(makeNode('cond_own', 'condition', ref), menus), [ownHistorical])
  assert.deepEqual(menusForNode(makeNode('cond_fallback', 'condition', ref), menus), [
    { ...sourceLive, role: 'historical-choice' },
  ])
  assert.equal(sourceLive.role, 'live-choice')
  assert.deepEqual(menusForNode(makeNode('cond_fallback', 'condition'), menus), [])
  assert.deepEqual(menusForNode(makeNode('event_empty', 'event', ref), menus), [])
  assert.deepEqual(menusForNode(makeNode('event_note', 'event'), menus), [noteOnly])
})

test('menu deduplication ignores source metadata and preserves every visible difference', () => {
  const choice = { index: 0, text: 'Go', nodeId: 'a' }
  const other = { index: 1, text: 'Stay', nodeId: 'b' }
  const variant = { id: 'v', partnerNodeId: 'player', active: false, partner: 'A', choices: [choice, other] }
  const menu: SteamMenu = {
    scriptMenuId: 'first',
    parentId: 'parent',
    role: 'live-choice',
    choices: [choice, other],
    variants: [variant],
  }
  const duplicate = {
    ...menu,
    scriptMenuId: 'second',
    note: '',
    choices: [other, choice],
    variants: [{ ...variant, id: 'other', choices: [other, choice] }],
  }
  const kept = deduplicateVisibleMenus([menu, duplicate])
  assert.equal(kept.length, 1)
  assert.equal(kept[0], menu)
  const distinct: SteamMenu[] = [
    menu,
    { ...menu, role: 'historical' },
    { ...menu, prompt: 'Where?' },
    { ...menu, note: 'Note' },
    { ...menu, variantNote: 'Variant' },
    { ...menu, choices: [{ ...choice, index: 2 }, other] },
    { ...menu, choices: [{ ...choice, text: 'Leave' }, other] },
    { ...menu, choices: [{ ...choice, nodeId: 'c' }, other] },
    { ...menu, choices: [{ ...choice, extra: true }, other] },
    { ...menu, choices: [{ ...choice, outcome: { kind: 'retry', text: 'Again' } }, other] },
    { ...menu, choices: [{ ...choice, outcome: { kind: 'conditional-retry', text: 'Again' } }, other] },
    { ...menu, choices: [{ ...choice, outcome: { kind: 'retry', text: 'Repeat' } }, other] },
    { ...menu, variants: [{ ...variant, active: true }] },
    { ...menu, variants: [{ ...variant, prompt: 'Why?' }] },
    { ...menu, variants: [{ ...variant, partner: 'B' }] },
    { ...menu, variants: [{ ...variant, choices: [{ ...choice, nodeId: 'c' }, other] }] },
  ]
  assert.deepEqual(deduplicateVisibleMenus(distinct), distinct)
})

test('localizeMenus renders alternate-prompt outcomes and node availability outcomes and targets', () => {
  for (const lang of searchLocales) {
    const period = lang === 'en' ? '.' : '。'
    const context = commentContext(lang)
    const { values: menuValues } = readLocale(lang, 'menus.json')
    const localized = localizeMenus(menuTable, menuValues, context.nodeIndex, guide.exits, context.core, lang)

    const altSingle = localized.menus.find((m) => m.scriptMenuId === '1427:365')!
    assert.ok(altSingle.note?.includes(' → ' + menuValues['menu.1427:365.alt.outcome']), lang)

    const altPair = localized.menus.find((m) => m.scriptMenuId === '6428:769')!
    assert.ok(altPair.note?.includes(' → ' + menuValues['menu.6428:769.alt.misae.outcome']), lang)
    assert.ok(altPair.note?.includes(' → ' + menuValues['menu.6428:769.alt.skipMisae.outcome']), lang)

    const apr23_0500 = localized.nodes['apr23_0500']
    assert.ok(apr23_0500.scriptNote?.endsWith(' → ' + menuValues['node.apr23_0500.availabilityOutcome'] + period), lang)
    assert.ok(!apr23_0500.scriptNote?.endsWith(' → ' + context.nodeIndex.get('apr23_0510')!.text + period), lang)

    const apr23_0570 = localized.nodes['apr23_0570']
    assert.ok(apr23_0570.scriptNote?.endsWith(' → ' + menuValues['node.apr23_0570.availabilityOutcome'] + period), lang)

    const apr20_0120 = localized.nodes['apr20_0120']
    assert.ok(apr20_0120.scriptNote?.endsWith(' → ' + context.nodeIndex.get('apr20_0210')!.text + period), lang)
    assert.ok(
      apr20_0120.scriptNoteSegments?.some(
        (seg) => seg.kind === 'ref' && seg.ref.kind === 'node' && seg.ref.nodeId === 'apr20_0210',
      ),
      lang,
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
  const table = {
    ...menuTable,
    bindings: [binding],
    menus: { [binding.scriptMenuId]: { ...menuTable.menus[binding.scriptMenuId] } },
  }
  assert.ok(liveChoiceNodes(table).size > 0)
  table.menus[binding.scriptMenuId].visibility = 'hidden'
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

test('canonical retry rules project from jumps onto parentRetry and menus without aside duplication', () => {
  const target = { sectionId: 'test', nodeId: 'menu_1' }
  const retryNode: Parameters<typeof retryRuleFor>[0] = {
    id: 'opt_1',
    kind: 'option',
    text: 'Option 1',
    routeBadges: [],
    jumps: [{ kind: 'retry', target, internal: true, retry: { kind: 'conditional-retry', text: 'Rule A' } }],
  }
  const plainRetryNode: Parameters<typeof retryRuleFor>[0] = {
    id: 'opt_2',
    kind: 'option',
    text: 'Option 2',
    asideNotes: ['Level note'],
    routeBadges: [],
    jumps: [{ kind: 'retry', target, internal: true }],
  }
  assert.deepEqual(retryRuleFor(retryNode), { parentId: 'menu_1', kind: 'conditional-retry', trigger: 'Rule A' })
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
