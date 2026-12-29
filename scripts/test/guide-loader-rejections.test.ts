import assert from 'node:assert/strict'
import { test } from 'vitest'
import { aliasSchema, manualSchema, readGuideJson } from '../planner/guide-loader.ts'
import { schemas } from '../planner/validate-fields.ts'
import { guide, menuTable, rejectGuide, sections } from './guide-fixture.ts'

test('manual, skip causes, and search aliases schemas reject missing or extra fields', () => {
  for (const [field, key] of [
    ['contents', 'labelId'],
    ['contents', 'jumps'],
    ['legendText', 'textId'],
    ['legendComments', 'comment'],
    ['legendComments', 'textId'],
  ] as const) {
    const manual = structuredClone(guide.manual)
    Reflect.deleteProperty(manual[field][0], key)
    const parsed = manualSchema.safeParse(manual)
    assert.equal(parsed.success, false, `expected manualSchema to reject missing ${field}.${key}`)
    assert.match(parsed.error.message, new RegExp(key))
  }
  for (const [schema, value, pattern] of [
    [manualSchema, { ...guide.manual, contents: undefined }, /contents/],
    [manualSchema, { ...guide.manual, credits: {} }, /textId/],
    [schemas.skipCauses, { ...guide.skipCauses, causes: [] }, /causes/],
    [aliasSchema, { routes: {}, cards: [], extra: true }, /extra/],
  ] as const) {
    const parsed = schema.safeParse(value)
    assert.equal(parsed.success, false)
    assert.match(parsed.error.message, pattern)
  }
})

test('inline hints reject conditions that would render as an empty qualifier', () => {
  const section = structuredClone(guide.sections.get('public/apr-18')!)
  const deadline = section.nodes.find((node) => node.routeDeadlines?.length)!.routeDeadlines![0]
  Object.assign(deadline, { when: { kind: 'flag', flag: 1 } })
  rejectGuide('sections/public/apr-18.json', section, /routeDeadlines/)
})

test('planner preferences require distinct live choices, targets and all School Life clears', () => {
  const { preferred, explore, schoolOrder, afterOrbOrder } = guide.preferences
  const reject = (change: Partial<typeof guide.preferences>, reason: RegExp) =>
    rejectGuide('planner-preferences.json', { ...guide.preferences, ...change }, reason)
  rejectGuide('planner-preferences.json', { ...guide.preferences, extra: true }, /extra/)
  for (const id of ['missing', 'apr14_0020', 'after_story_1860'])
    reject({ preferred: [id] }, /Invalid preferred choice/)
  reject({ preferred: [...preferred, preferred[0]] }, /Duplicate preferred/)
  for (const pair of [
    ['apr14_0030', 'apr14_0040'],
    ['apr26_0240', 'gunfight_0320'],
    ['apr25_0220', 'kappei_0130'],
    ['apr26_0240', 'gunfight_0310'],
  ])
    reject({ preferred: pair }, /Conflicting preferences/)
  for (const id of ['missing', 'apr14_0040', 'apr20_0780']) reject({ explore: [id] }, /Invalid explore target/)
  reject({ explore: [...explore, explore[0]] }, /Duplicate explore/)
  for (const flag of [999, 7, 20, 32, 43]) reject({ schoolOrder: [...schoolOrder, flag] }, /Invalid school flag/)
  reject({ schoolOrder: [...schoolOrder, schoolOrder[0]] }, /Duplicate schoolOrder/)
  reject({ schoolOrder: schoolOrder.slice(1) }, /Missing school flags/)
  reject({ afterOrbOrder: [...afterOrbOrder, schoolOrder[0]] }, /Invalid After Story orb/)
  reject({ afterOrbOrder: afterOrbOrder.slice(1) }, /Missing After Story orbs/)
})

test('Steam targets cannot override derived achievement ownership', () => {
  const items = structuredClone(guide.achievements)
  Object.assign(
    items.find((a) => a.kind === 'target')!,
    { independent: true },
  )
  rejectGuide('steam-achievements.json', items, /independent/)
})

test('save bindings reject invalid spend prerequisites, unbound events, and missing RealLive ending', () => {
  const saves = structuredClone(guide.saves)
  const orb = saves.clears.find((c) => c.kind === 'orb')!
  rejectGuide(
    'save-bindings.json',
    { ...saves, clears: saves.clears.map((c) => (c === orb ? { ...c, endings: ['tomoyo_0950'] } : c)) },
    /endings/,
  )
  const spend = saves.clears.find((c) => c.kind === 'spend')!
  spend.requires = spend.flag
  rejectGuide('save-bindings.json', saves, /Invalid spend prerequisite/)

  const section = structuredClone(guide.sections.get('fuuko')!)
  Object.assign(section.edges[0], { progressRequirement: { kind: 'event', key: 'unbound' } })
  rejectGuide('sections/fuuko.json', section, /progressRequirement/)
  rejectGuide(
    'save-bindings.json',
    { ...guide.saves, events: guide.saves.events.slice(1) },
    /Unbound event requirement/,
  )
  rejectGuide(
    'save-bindings.json',
    { ...guide.saves, targets: guide.saves.targets.filter((t) => t.id !== guide.saveEnding) },
    /Expected one writable RealLive ending with metadata/,
  )
})

test('save events require nonempty flag lists disjoint from Steam achievements', () => {
  const saves = structuredClone(guide.saves)
  const event = saves.events[0]!
  delete event.both
  delete event.realLive
  rejectGuide('save-bindings.json', saves, /Missing save event flags/)
  event.both = []
  rejectGuide('save-bindings.json', saves, /both/)
  event.both = [guide.achievements[0]!.flag]
  rejectGuide('save-bindings.json', saves, /Steam achievement used/)
})

test('conditional menu bindings require paired availability and nonempty guards', () => {
  for (const key of ['availability', 'availabilityGuards'] as const) {
    const table = structuredClone(menuTable)
    delete table.bindings.find((b) => b.availability)![key]
    rejectGuide('menus.json', table, /missing availability or guards/)
  }
  const table = structuredClone(menuTable)
  table.bindings.find((b) => b.availability)!.availabilityGuards = []
  rejectGuide('menus.json', table, /availabilityGuards/)
})

test('menu table rejects missing prompts, unpaired promptSource, invalid roles, variant borrowing, and arity bugs', () => {
  const missingPrompt = structuredClone(menuTable)
  delete missingPrompt.menus[missingPrompt.bindings.find((b) => b.promptId)!.scriptMenuId].promptId
  rejectGuide('menus.json', missingPrompt, /missing promptId on visible menu/)

  for (const override of [false, true]) {
    const table = structuredClone(menuTable)
    const scoped = table.bindings.find((b) => b.promptId)!
    delete (override ? scoped : table.menus[scoped.scriptMenuId]).promptSource
    rejectGuide('menus.json', table, /expected paired promptId and promptSource/)
  }

  const badRole = structuredClone(menuTable)
  Object.assign(badRole.bindings[0], { role: 'unknown' })
  rejectGuide('menus.json', badRole, /"role"/)

  const borrowed = structuredClone(menuTable)
  const owner = borrowed.bindings.find((b) => b.variantNoteId)!
  const cb = borrowed.bindings.find((b) =>
    borrowed.menus[b.scriptMenuId].choices.some((c) => c.textId && b.choiceNodes[c.index]),
  )!
  const choice = borrowed.menus[cb.scriptMenuId].choices.find((c) => c.textId && cb.choiceNodes[c.index])!
  const boundNodeId = cb.choiceNodes[choice.index]!
  const section = [...guide.sections.values()].find((s) => s.nodes.some((n) => n.id === boundNodeId))!
  const otherOption = section.nodes.find((node) => node.kind === 'option' && node.id !== boundNodeId)!
  owner.variantNoteRefs = [
    { kind: 'node', sectionId: section.sectionId, nodeId: otherOption.id, textId: choice.textId },
  ]
  rejectGuide('menus.json', borrowed, /unbound variant wording/)

  const gapped = structuredClone(menuTable)
  Object.values(gapped.menus)[0].choices[1].index++
  rejectGuide('menus.json', gapped, /non-contiguous choice.index/)

  const arity = structuredClone(menuTable)
  arity.bindings[0].choiceNodes.pop()
  rejectGuide('menus.json', arity, /choice binding arity mismatch/)
})

test('checked loader rejects dangling choiceRef, missing/blank textId, locale mismatch, and duplicate node ID', () => {
  const withRef = structuredClone(sections.find((s) => s.nodes.some((n) => n.choiceRef))!)
  withRef.nodes.find((n) => n.choiceRef)!.choiceRef!.nodeId = 'missing'
  rejectGuide('sections/' + withRef.sectionId + '.json', withRef, /dangling choiceRef/)

  const enFile = 'locales/en/sections/' + sections[0].sectionId + '.json'
  const enChunk = readGuideJson(enFile) as { values: Record<string, string> }
  const key = sections[0].nodes[0].textId
  delete enChunk.values[key]
  rejectGuide(enFile, enChunk, /missing or blank en textId/)
  enChunk.values[key] = '   '
  rejectGuide(enFile, enChunk, /missing or blank en textId/)

  const jaFile = 'locales/ja/sections/' + sections[0].sectionId + '.json'
  const jaChunk = readGuideJson(jaFile) as { values: Record<string, string> }
  jaChunk.values['node.unknown.text'] = 'extra'
  rejectGuide(jaFile, jaChunk, /locale key mismatch/)

  const dup = structuredClone(sections[1])
  dup.nodes[0].id = sections[0].nodes[0].id
  rejectGuide('sections/' + dup.sectionId + '.json', dup, /duplicate node ID/)
})

test('catalog owners and translations must match the checked guide', () => {
  const catalog = structuredClone(guide.catalogs.en)
  delete catalog.achievements.ACH_PROLOGUE
  rejectGuide('locales/en/catalog.json', catalog, /catalog owners for achievements/)
  rejectGuide('locales/en/catalog.json', { ...guide.catalogs.en, endings: {} }, /Unrecognized key/)
  rejectGuide('locales/en/catalog.json', { ...guide.catalogs.en, masks: {} }, /Unrecognized key/)
})

test('event requirements and optionGroups reject invalid, duplicate, or redundant event metadata', () => {
  for (const event of ['Baseball', '64HIT'] as const) {
    const section = structuredClone(guide.sections.get('public/apr-15')!)
    const node = section.nodes.find((n) => n.id === 'apr15_0170')!
    node.comment!.optionGroups[0].eventRoles!.push({ event, role: 'required' })
    rejectGuide('sections/public/apr-15.json', section, /invalid or duplicate event role/)
  }
  for (const field of ['eventNoteId', 'events'] as const) {
    const section = structuredClone(guide.sections.get('public/apr-23')!)
    const comment = section.nodes.find((n) => n.id === 'apr23_1100')!.comment!
    if (field === 'eventNoteId') comment.eventNoteId = 'node.apr23_1100.comment.eventNote'
    else comment.events = [false, false, false, false, false, false, true, false]
    rejectGuide('sections/public/apr-23.json', section, /redundant comment event metadata/)
  }
})
