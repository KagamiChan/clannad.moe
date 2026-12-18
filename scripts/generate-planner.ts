import { replayProgress } from '../web/src/save-points.ts'
import { createPathPlanner } from '../web/src/path-planner.ts'
import { readFileSync } from 'node:fs'
import { AFTER_STORY_CLEAR_FLAGS, FUKO_ENDINGS, MAX_ORBS, plannerClearKey, setOrbCount } from '../web/src/save.ts'
import { boundMenus, type MenuTable } from '../web/src/menu-table.ts'
import type { ChoiceRef, ConditionFormula, NeutralNode, NeutralSection } from '../web/src/types.ts'
import type { Gate, HistoryGate, PersistentGate, SavePath, PlannerData, PlannerGraph, SavePoint, PlannerEdge, PlannerNode, TargetKind } from '../web/src/planner-types.ts'

type Award = { cardId: string; flag: number; scene: string; line: number }
type SourceNode = NeutralNode & { unlessChoice?: ChoiceRef | ChoiceRef[]; excludedChoices?: ChoiceRef[]; presentation?: string }
type SourceSection = Omit<NeutralSection, 'nodes' | 'edges'> & {
  nodes: SourceNode[]
  edges: (NeutralSection['edges'][number] & { kind?: string })[]
  clearAwards?: Award[]
  lightOutcomes?: { cardId: string }[]
}

// Player-selectable scenes without a persistent achievement or light cost.
const specialScenes = new Set([
  'apr20_0360', 'apr23_0660', 'yukine_0050',
  'sunohara_0130', 'sunohara_0170', 'sunohara_0270', 'sunohara_0370', 'sunohara_0470',
  'nagisa_1630', 'after_story_1250',
])

const dataRoot = new URL('../data/', import.meta.url)
function read<T>(path: string, root: URL): T {
  return JSON.parse(readFileSync(new URL(path, root), 'utf8'))
}

// These guards have no persistent binding on their branch cards. The
// source coordinates tie the bindings to the same-build script checks.
const clearTests: Record<string, [flag: number, scene: string, line: number, uncollected?: boolean]> = {
  apr14_0050: [20, 'seen0414.ss', 720],
  tomoyo_0931: [3, 'seen2514.ss', 2666, true],
  fujibayashi_0641: [4, 'seen3514.ss', 4252, true],
  sunohara_0541: [9, 'seen7400.ss', 15128, true],
  yukine_0581: [30, 'seen5430.ss', 6230, true],
  nagisa_1671: [15, 'seen7300.ss', 648, true],
  after_story_0541: [7, 'seen7200.ss', 2369, true],
  after_story_0621: [8, 'seen7000.ss', 2088, true],
  after_story_0961: [11, 'seen7100.ss', 4932, true],
  after_story_1751: [14, 'seen6802.ss', 4028, true],
  after_story_1811: [33, 'seen6802.ss', 5622, true],
  after_story_1831: [10, 'seen6802.ss', 5755, true],
  tomoyo_0900: [13, 'seen2511.ss', 1647],
  tomoyo_0800: [15, 'seen2511.ss', 1026],
  after_story_1650: [43, 'seen6803.ss', 46],
  after_story_1770: [32, 'seen6802.ss', 4372],
}

// The same Nagisa flag selects the route after both shared Fuko scenes
// and at the start of April 25. A skipped lunch menu leaves it unset.
const nagisaBranch = new Set(['apr23_1061', 'apr24_0731', 'apr25_0011'])

function endingKind(node: SourceNode, title: string): TargetKind | undefined {
  if (node.kind !== 'quit') return
  if (node.presentation || /bad end|game over/i.test(title)) return 'bad'
  if (/true end/i.test(title)) return 'true'
  if (/good end/i.test(title)) return 'good'
  return 'ending'
}

function clear(flag: number, matches = true): PersistentGate {
  return { kind: 'clear', flag, matches }
}

export function generatePlanner(root = dataRoot): PlannerData {
  const manifest = read<{ routes: { sections: { sectionId: string }[] }[] }>('manifest.json', root)
  const sections = manifest.routes.flatMap(route => route.sections.map(section => section.sectionId))
  const source = sections.map(id => read<SourceSection>('sections/' + id + '.json', root))
  const labels = read<Record<string, { text: string }>>('locales/en/node-index.json', root)
  const label = (id: string) => labels[id]?.text.trim() ?? ''
  const sourceNodes = new Map(source.flatMap(section => section.nodes.map(node => [node.id, node])))
  const sectionOf = new Map(source.flatMap((section, index) => section.nodes.map(node => [node.id, index])))
  const menus = boundMenus(read<MenuTable>('menus.json', root))
  const live = menus.filter(menu => menu.role === 'live-choice')
  const choices = new Map<string, [string, string]>()
  const questions: PlannerData['questions'] = {}
  const exits = new Map<string, string | null>()
  const firstBySite = new Map<string, (typeof live)[number]>()
  const menuByParent = new Map<string, string>()
  for (const menu of live) {
    // The same instruction can host different days, conditional scenes, or
    // game rounds. Only bindings with the same occurrence scope share history.
    const site = JSON.stringify([menu.scriptMenuId, menu.scope, menu.dateWrites, menu.round])
    const first = firstBySite.get(site) ?? menu
    firstBySite.set(site, first)
    menuByParent.set(menu.parentId, first.parentId)
    const options = questions[first.parentId] ??= []
    for (const choice of menu.choices) {
      if (choice.outcome?.kind === 'exit') exits.set(menu.parentId, choice.nodeId)
      if (!choice.nodeId || choice.extra) continue
      const option = first.choiceNodes[choice.index] ?? choice.nodeId
      if (!options.includes(option)) options.push(option)
      choices.set(choice.nodeId, [first.parentId, option])
    }
  }
  const lightCosts = new Set(source.flatMap(section => (section.lightOutcomes ?? []).map(outcome => outcome.cardId)))
  const awards = new Map(source.flatMap(section => (section.clearAwards ?? []).map(award => [award.cardId, award])))
  const clears = Object.fromEntries([...awards].map(([id, award]) => [award.flag, id]))
  clears[1] = 'nagisa_2010' // seen6514.ss:713, the After Story title unlock.
  clears[2] = 'fuuko_1700' // seen1518.ss:1081.
  clears[6] = 'yukine_0620' // seen5430.ss:6686, separate from Yukine's light.
  clears[13] = 'misae_0140' // seen7500.ss:7985, separate from Misae's light.
  clears[43] = 'after_story_1740' // seen6803.ss:433, read at the choice on the hill.
  clears[32] = 'nagisa_1330'

  const roots = {
    school: source[0].nodes.find(node => node.dateRole === 'entry')!.id,
    after: source.find(section => section.sectionId === 'after-story')!.nodes.find(node => node.dateRole === 'entry')!.id,
  }
  const targets: PlannerData['targets'] = []
  const nodes: PlannerNode[] = []
  const seenKeys = new Set<string>()
  const links = new Map<string, string[]>()
  const retries = new Map<string, string>()
  const dayReturns = new Set<string>()
  const endings = new Set<string>()
  for (const section of source) {
    for (const node of section.nodes) {
      const kind = endingKind(node, label(node.id))
      if (kind) {
        targets.push({ id: node.id, kind })
        endings.add(node.id)
      }
      const award = awards.get(node.id)
      if (award && !lightCosts.has(node.id)) targets.push({ id: node.id, kind: 'orb', flag: award.flag })
      const event = node.progressRequirement
      // On an outcome card the event mark confirms completion. A condition
      // card instead uses the requirement to select its branch.
      if (node.kind !== 'condition' && event?.kind === 'event') {
        targets.push({ id: node.id, kind: 'event', eventKey: event.key })
      } else if (lightCosts.has(node.id) || specialScenes.has(node.id)) {
        targets.push({ id: node.id, kind: 'event' })
      }
    }
    for (const edge of section.edges) {
      // Variant wires describe the same menu outcomes, not automatic exits.
      if (edge.source === 'variant' && menuByParent.has(edge.from)) continue
      if (edge.source === 'retry' || edge.kind === 'retry') {
        retries.set(edge.from, edge.to)
        continue
      }
      // A menu return's wire to the day exit only reconnects the chart.
      // Keep ordinary continuations when a menu return is optional.
      if (sourceNodes.get(edge.to)?.dateRole === 'exit' &&
          sourceNodes.get(edge.from)?.jumps.some(jump => jump.kind === 'menuReturn')) {
        dayReturns.add(edge.from)
        continue
      }
      const list = links.get(edge.from) ?? []
      if (!list.includes(edge.to)) list.push(edge.to)
      links.set(edge.from, list)
    }
  }
  function school(test: SourceNode, ref: string): boolean {
    return sections[sectionOf.get(test.id)!] === 'after-story' && sections[sectionOf.get(ref)!] !== 'after-story'
  }
  function refId(ref: ChoiceRef): string {
    const index = sectionOf.get(ref.nodeId)
    if (index === undefined || sections[index] !== ref.sectionId) throw Error('Invalid planner reference ' + ref.nodeId)
    return ref.nodeId
  }
  function history(test: SourceNode, ref: string, skip: boolean): HistoryGate {
    const choice = choices.get(ref)
    if (!choice) throw Error('Planner cannot resolve choice ' + ref + ' at ' + test.id)
    return { kind: 'history', key: choice[0], accepts: skip ? [choice[1], null] : [choice[1]], school: school(test, ref) || undefined }
  }
  function observation(test: SourceNode, ref: string, matches: boolean): HistoryGate {
    seenKeys.add(ref)
    return { kind: 'history', key: ref, accepts: [matches ? ref : null], school: school(test, ref) || undefined }
  }
  // Compile script predicates to parallel edges (OR) of history gates (AND).
  // A flag written by one option stays clear if its menu was skipped.
  type Predicate = (matches: boolean) => HistoryGate[][]
  function picked(id: string): Predicate {
    const gate = history(sourceNodes.get(id)!, id, false)
    return matches => [[matches ? gate : {
      ...gate, accepts: [...questions[gate.key].filter(option => !gate.accepts.includes(option)), null],
    }]]
  }
  const not = (test: Predicate): Predicate => matches => test(!matches)
  const all = (...tests: Predicate[]): Predicate => matches => matches
    ? tests.reduce<HistoryGate[][]>((paths, test) =>
        paths.flatMap(path => test(true).map(gates => [...path, ...gates])), [[]])
    : tests.flatMap(test => test(false))
  const any = (...tests: Predicate[]) => not(all(...tests.map(not)))

  function compileFormula(node: SourceNode, formula: ConditionFormula): Predicate {
    switch (formula.kind) {
      case 'picked': return picked(refId(formula.ref))
      case 'observed': return matches => [[observation(node, refId(formula.ref), matches)]]
      case 'not': return not(compileFormula(node, formula.expr))
      case 'all': return all(...formula.items.map(item => compileFormula(node, item)))
      case 'any': return any(...formula.items.map(item => compileFormula(node, item)))
    }
  }

  const observed = (id: string): Predicate => matches => [[observation(sourceNodes.get(id)!, id, matches)]]
  // seen6428.ss writes F829 only when the search ends without a recruit.
  // The two April 28 branches and April 30 read the same outcome.
  const morning = any(...[
    'nagisa_0520', 'nagisa_0600', 'nagisa_0670', 'nagisa_0780', 'nagisa_0860', 'nagisa_0930',
  ].map(observed))
  // F416 increases at 4415:298 (either school day), 4419:537/803,
  // 4420:749, 4421:1442, 4429:298 and 4505:300, before the test at 753.
  const points = [
    any(picked('apr15_0090'), picked('apr16_0300')), picked('apr19_0430'), picked('apr19_0470'),
    picked('kotomi_0030'), picked('kotomi_0270'), picked('kotomi_0390'), picked('kotomi_0630'),
  ]
  // More than five of seven means at most one missed point. Compile
  // success as six hits and failure as two misses, without expanding a truth table.
  const affection: Predicate = matches => matches
    ? points.flatMap((_, i) => all(...points.filter((_, j) => j !== i))(true))
    : points.flatMap((a, i) => points.slice(i + 1).flatMap(b => all(not(a), not(b))(true)))
  const checks: Partial<Record<string, Predicate>> = {
    kotomi_0650: affection,
    // The first visit to each search location sets F822 through F825.
    nagisa_0390: observed('nagisa_0400'),
    nagisa_0540: observed('nagisa_0550'),
    nagisa_0690: observed('nagisa_0700'),
    nagisa_0800: observed('nagisa_0810'),
    nagisa_0980: not(morning),
    nagisa_1100: not(morning),
    nagisa_1420: not(morning),
    // seen6430.ss tests F826, F831, F833, F828 and F834 respectively.
    nagisa_1600: any(...[
      'nagisa_0520', 'nagisa_1510', 'nagisa_0930', 'nagisa_1580', 'nagisa_0600',
    ].map(observed)),
    // Both bakery visits set F29 (6429:543 and 6729:463), even without a wish.
    nagisa_1660: any(
      all(picked('apr23_1110'), picked('nagisa_0120'), picked('nagisa_0200'), not(picked('nagisa_1020'))),
      all(not(picked('nagisa_0120')), morning, picked('nagisa_1150')),
    ),
  }

  // seen0555:258 requests the achievement only on forced Escape.
  targets.push({ id: 'apr20_0780', kind: 'achievement' })

  // seen0417:256/1085 requires exactly two increments of F805 before
  // seen5422:114 adds the third. Keep F320 at 1 and avoid the F814 TV
  // shortcut at seen0422:416 to reach the achievement check at 905.
  const first = picked('apr17_0070')
  const second = picked('apr17_0100')
  const jet = all(
    picked('apr16_0210'), any(all(first, not(second)), all(not(first), second)), picked('apr17_0130'),
    picked('apr22_0520'), picked('apr21_0200'), not(picked('apr22_0620')), not(picked('apr21_0070')),
  )
  targets.push({ id: 'apr22_0870', kind: 'achievement', routes: jet(true) })

  // seen2511.ss:782/833/890/936/983/1026. The kick brings F1123 to 16.
  // Each of the six bonuses adds eight before the test at 1080. Either
  // visit sets F500 at 5418:318, before the conversation menu at 320.
  const combo = all(
    picked('tomoyo_0400'), picked('apr18_0350'), picked('apr17_0550'),
    any(picked('apr18_0560'), picked('apr19_0260')), picked('apr15_0270'), picked('tomoyo_0080'),
  )
  targets.find(target => target.id === 'tomoyo_0520')!.routes = combo(true).map(route => [clear(15), ...route])

  // seen1001..1006, 1008 and 1009. Columns are F100, F101, F103 and F104.
  // All eight slots must advance a counter. Omit options that only retry or exit.
  const pranks = [
    ['apr21_0320'],
    ['apr22_0770', 'apr22_0780'],
    ['apr23_1040', 'apr23_1050', 'apr23_1060'],
    ['apr24_0700', 'apr24_0710', 'apr24_0720', 'apr24_0730'],
    ['apr25_0220', 'apr25_0230', 'apr25_0240', 'apr25_0250'],
    ['fuuko_0200', 'fuuko_0210'],
    ['fuuko_0500', null, null, 'fuuko_0530'],
    ['fuuko_0680', 'fuuko_0690', null, 'fuuko_0710'],
  ]
  // Earlier panels record the option that advanced the day. A third
  // attempt at the same skill returns to the panel without raising it.
  const maxed = new Map<string, Predicate>()
  for (const [day, row] of pranks.entries()) {
    for (const [column, choice] of row.entries()) {
      if (!choice) continue
      const earlier = pranks.slice(0, day).flatMap(row => row[column] ? [picked(row[column])] : [])
      if (earlier.length < 2) continue
      // At most one hit means every other day must have missed.
      maxed.set(choice, matches => matches
        ? earlier.flatMap((a, i) => earlier.slice(i + 1).flatMap(b => all(a, b)(true)))
        : earlier.flatMap((_, i) => all(...earlier.filter((_, j) => i !== j).map(not))(true)))
    }
  }
  // seen6428:493–497 checks all four rooms before showing the menu again.
  const oldBuilding = all(observed('nagisa_0700'), observed('nagisa_0810'))
  const searchedAll = all(observed('nagisa_0400'), observed('nagisa_0550'), oldBuilding)
  const searchReturns = new Set([...sourceNodes.values()].filter(node =>
    node.jumps.some(j => j.kind === 'menuReturn' && j.target.nodeId === 'nagisa_0300')).map(node => node.id))

  function schedules(levels: number[], day = 0): HistoryGate[][] {
    if (day === pranks.length) return [[]]
    return pranks[day].flatMap((choice, index) => {
      if (!choice || levels[index] === 2) return []
      const next = [...levels]
      next[index]++
      const gate = history(sourceNodes.get(choice)!, choice, false)
      return schedules(next, day + 1).map(rest => [gate, ...rest])
    })
  }
  // F136 skips April 25 (6425:668). Teasing on April 29 checks F124 = 4
  // and sets F125 (1009:571–579). Both pinches set F105 to 2 (1430:1804).
  const master = ['apr24_0790', 'fuuko_0270', 'fuuko_0610', 'fuuko_0800']
    .map(id => history(sourceNodes.get(id)!, id, false))
  targets.find(target => target.id === 'fuuko_0850')!.routes =
    schedules([0, 0, 0, 0]).map(schedule => [...master, ...schedule])

  // seen6429.ss:335/400 and seen6729.ss:243/308.
  const wish: PersistentGate[] = [
    clear(2), clear(32, false), { kind: 'progress', requirement: { kind: 'orbs', minimum: 1 }, matches: true },
  ]

  const followedKotomi = all(picked('apr15_0160'), picked('apr17_0240'))
  const spokeToFuko = any(picked('apr17_0440'), picked('apr17_0530'))
  const destinations: Partial<Record<string, Predicate>> = {
    // 0418:369/387/404 offers only the destinations whose flags are set.
    apr18_0300: followedKotomi,
    apr18_0310: spokeToFuko,
    // Only the F11 branch at seen0424.ss:32 reaches seen6426.ss:31.
    apr26_0020: picked('apr21_0070'),
  }

  function yesBranch(id: string) {
    const answer = label(id)
    if (answer !== 'Yes' && answer !== 'No') throw Error('Expected a yes/no branch at ' + id)
    return answer === 'Yes'
  }

  function applyCondition(parent: SourceNode, child: SourceNode, edge: PlannerEdge) {
    const add = (gate: Gate) => (edge.gates ??= []).push(gate)
    const requirement = parent.progressRequirement
    const priorClear = clearTests[parent.id]
    if (requirement || priorClear) {
      edge.basis = parent.conditionBasis ?? 'sourceGuard'
      edge.modeled = true
      const yes = yesBranch(child.id)
      if (priorClear && !parent.scriptPoints?.some(p => {
        const guard = p.predicate ?? p
        return guard.scene === priorClear[1] && guard.line === priorClear[2]
      })) {
        throw Error('Persistent guard moved at ' + parent.id)
      }
      add(requirement ? { kind: 'progress', requirement, matches: yes } : clear(priorClear[0], priorClear[3] ? !yes : yes))
      return
    }
    if (nagisaBranch.has(parent.id) || parent.id === 'apr21_0371' || parent.id === 'apr21_0521') {
      const taken = child.scriptPoints![0].branch
      if (nagisaBranch.has(parent.id)) {
        add(history(child, taken ? 'apr21_0070' : 'apr21_0060', !taken))
      } else if (parent.id === 'apr21_0371') {
        add(observation(child, 'apr21_0030', !!taken))
      } else {
        add(history(child, taken ? 'apr20_0230' : 'apr20_0220', !!taken))
      }
      return
    }
    if (!parent.conditionRef) {
      if (parent.conditionBasis) edge.basis = parent.conditionBasis
      return
    }
    // Visiting the father gates the follow-up menu. Its own answer is
    // checked separately by the child's choiceRef.
    if (parent.id === 'after_story_1140') {
      add(history(child, child.skippedOnly ? 'after_story_0800' : 'after_story_0810', !!child.skippedOnly))
      return
    }
    if (child.choiceRef) return
    const ref = refId(parent.conditionRef)
    const question = menuByParent.get(ref)
    if (child.skippedOnly && question) {
      add({ kind: 'history', key: question, accepts: [null], school: school(child, ref) || undefined })
    } else if (label(child.id) === 'Yes' || label(child.id) === 'No') {
      add(observation(child, ref, label(child.id) === 'Yes'))
    } else edge.unresolved = true
  }

  for (const section of source) {
    for (const node of section.nodes) {
      const endsRun = endings.has(node.id) || node.terminal
      const successors = endsRun ? [] : [...(links.get(node.id) ?? []),
        ...node.jumps.filter(jump => jump.kind === 'transition' ||
          (jump.kind === 'menuReturn' && !links.has(node.id) && !dayReturns.has(node.id))).map(jump => jump.target.nodeId)]
      const retry = retries.get(node.id)
      const search = searchReturns.has(node.id)
      const back = search ? 'nagisa_0300' : retry
      if (back) successors.push(back)
      const check = node.conditionFormula && compileFormula(node, node.conditionFormula)
      const yesNo = checks[node.id]
      const edges = [...new Set(successors)].flatMap((to): PlannerEdge[] => {
        const child = sourceNodes.get(to)
        if (!child) throw Error('Unknown planner successor ' + to)
        if (back) {
          // seen6428:2882 bypasses the old building submenu only after both rooms.
          const test = search ? not(searchedAll) : node.id === 'nagisa_0320' ? oldBuilding
            : maxed.get(choices.get(node.id)![1])
          if (!test) {
            if (links.has(node.id)) throw Error('Missing retry predicate at ' + node.id)
            return [{ to }]
          }
          return test(to === back).map(gates => ({ to, gates }))
        }
        if (node.id === 'nagisa_1270' || node.id === 'nagisa_1320') {
          const paths = yesBranch(to) ? [wish] : wish.map(gate => [{ ...gate, matches: !gate.matches }])
          return paths.map(gates => ({ to, gates, basis: node.conditionBasis, modeled: true }))
        }
        const predicate = check ?? yesNo ?? destinations[to]
        if (predicate) {
          const branch = check ? child.scriptPoints?.[0].branch
            : yesNo ? yesBranch(to) : true
          if (branch === undefined) throw Error('Missing script branch at ' + to)
          return predicate(branch).map(gates => ({ to, gates, basis: node.conditionBasis, modeled: true }))
        }
        const edge: PlannerEdge = { to }
        if (node.kind === 'condition') applyCondition(node, child, edge)
        return [edge]
      })
      // The first prank menu has an uncarded exit wired directly to the next day.
      if (exits.has(node.id)) {
        const exit = exits.get(node.id)
        const edge = edges.find(e => exit ? e.to === exit : !choices.has(e.to))
        if (!edge) throw Error('Missing menu exit at ' + node.id)
        edges.splice(edges.indexOf(edge), 1)
        edges.unshift(edge)
      }
      const out: PlannerNode = { id: node.id, section: sectionOf.get(node.id)!, edges }
      // Direct scene requests do not add endings to the public catalog.
      if (dayReturns.has(node.id) || node.id === 'apr14_0080') out.sideTarget = true
      // Heartbeat's retries and forced escape have no outside effects.
      if (node.id === 'apr20_0350') out.sideExit = 'apr20_0800'
      if (node.dateRole && node.dateRole !== 'exit') out.date = true
      if (node.visibility === 'hidden') out.hidden = true
      if (retry || (choices.has(node.id) && successors.some(to => searchReturns.has(to)))) out.seen = true
      if (choices.has(node.id)) out.pick = choices.get(node.id)
      if (menuByParent.has(node.id)) out.menu = true
      const effects = node.routeBadges.filter(badge => badge.effect === 'enter' || badge.effect === 'exit')
        .map(badge => badge.effect + ':' + badge.key).sort()
      if (effects.length) out.routeEffects = effects.join(',')
      const gates: Gate[] = []
      if (node.id === roots.after) gates.push(...AFTER_STORY_CLEAR_FLAGS.map(flag => clear(flag)))
      if (node.progressRequirement?.kind === 'orbs' && node.kind !== 'condition') {
        gates.push({ kind: 'progress', requirement: node.progressRequirement, matches: true })
      }
      if (node.choiceRef) gates.push(history(node, refId(node.choiceRef), !!node.includesSkipped))
      const exclusions = [...(Array.isArray(node.unlessChoice) ? node.unlessChoice : node.unlessChoice ? [node.unlessChoice] : []), ...(node.excludedChoices ?? [])]
      for (const ref of exclusions) {
        const gate = history(node, refId(ref), false)
        gate.accepts = [...questions[gate.key].filter(option => !gate.accepts.includes(option)), null]
        // These exclusions are in the current run even on a loaded branch.
        delete gate.school
        gates.push(gate)
      }
      const award = awards.get(node.id)
      if (award) {
        const cost = lightCosts.has(node.id)
        if (cost) gates.push(...wish)
        else gates.push(clear(award.flag, false))
        out.award = { flag: award.flag, orbs: cost ? -1 : 1 }
      }
      const earned = Object.entries(clears).find(([, id]) => id === node.id)
      if (!award && earned) out.award = { flag: Number(earned[0]), orbs: 0 }
      // All three endings converge on the same G2 write at 1518:1081.
      if (FUKO_ENDINGS.has(node.id)) out.award = { flag: 2, orbs: 0 }
      if (gates.length) out.gates = gates
      nodes.push(out)
    }
  }
  for (const node of nodes) if (seenKeys.has(node.id)) node.seen = true
  // This is a prior-run counter, never an award for entering its guard.
  clears[20] = 'apr14_0050'
  const graph = { sections, roots, nodes, targets, questions, clears }
  return { ...graph, ...deriveSavePoints(graph) }
}

function deriveSavePoints(graph: PlannerGraph) {
  const saveRequirements: PlannerData['saveRequirements'] = {}
  const planner = createPathPlanner(graph)
  const unlocked = AFTER_STORY_CLEAR_FLAGS.map(plannerClearKey)
  const nodes = new Map(graph.nodes.map(n => [n.id, n]))
  const saveDates: Record<string, string> = {}
  let date: string | undefined
  for (const node of graph.nodes) {
    if (node.date) date = node.id
    if ((node.pick || node.menu || node.seen) && date) saveDates[node.id] = date
  }
  const runs = new Map<string, { progress: string[]; plan: ReturnType<typeof planner.plan> }>()
  const splits = new Map<string, Map<string, Record<string, SavePath>>>()
  for (const target of graph.targets) {
    const section = planner.sectionOf(target.id)
    // Untracked scene variants do not justify a separate route replay.
    if (target.kind === 'bad' || target.kind === 'achievement' || section.startsWith('public/') ||
        (target.kind === 'event' && !target.eventKey && section !== 'after-story')) continue
    const starts = section === 'after-story'
      ? [unlocked, setOrbCount([...unlocked, plannerClearKey(43)], MAX_ORBS)]
      : [[]]
    for (let progress of starts) {
      let plan = planner.plan(target.id, progress)
      if (plan.status === 'blocked') {
        // School goals have fixed prior clears. AFTER STORY depends on
        // the current orb count and is evaluated from each option at runtime.
        if (section !== 'after-story') saveRequirements[target.id] = plan.missing.filter(g => g.kind !== 'history')
        // Supply the planner's own prior-run prerequisites for gated awards.
        const school: Record<string, string | null> = {}
        for (const gate of plan.missing) {
          if (gate.kind === 'history' && gate.school) school[gate.key] = gate.accepts[0]
          if (gate.kind === 'clear' && gate.matches) progress = [...progress, plannerClearKey(gate.flag)]
          if (gate.kind === 'progress' && 'minimum' in gate.requirement) {
            progress = setOrbCount(progress, gate.requirement.minimum)
          }
        }
        plan = planner.plan(target.id, progress, { school })
      }
      if (!plan.path.length) throw Error('Missing save-point path for ' + target.id)
      runs.set(target.id, { progress, plan })
      const steps = plan.choices.filter(step => step.kind === 'critical')
      for (const [index, step] of steps.entries()) {
        const choices = splits.get(step.menu) ?? new Map<string, Record<string, SavePath>>()
        const paths = choices.get(step.choice) ?? {}
        const at = plan.path.indexOf(step.menu)
        const prefix = plan.path.slice(0, at)
        const common = planner.sectionOf(step.menu).startsWith('public/')
        const earlier = steps.slice(0, index).filter(s => !s.conditional)
        const prior = new Set(earlier.filter(s => common ||
          (planner.sectionOf(s.menu) === section && section !== 'after-story')).map(s => s.choice))

        // A fallback accepting null is not evidence that its menu occurred.
        // Keep the actual witness for parallel guards, in play order.
        for (const { at: checkAt, gate } of plan.checks ?? []) {
          if (checkAt < at || gate.school || gate.accepts.includes(null)) continue
          const option = gate.accepts.find(id => id && nodes.get(id)?.pick && prefix.includes(id))
          if (!option) continue
          const inRoute = common && planner.sectionOf(plan.path[checkAt]) === section
          if (!common || checkAt === at || inRoute) prior.add(option)
        }
        paths[target.id] = {
          prior: prefix.filter(id => prior.has(id)),
          alternatives: [],
          outcome: [],
          critical: earlier.map(s => s.choice),
          followUp: index < steps.length - 1,
        }
        choices.set(step.choice, paths)
        splits.set(step.menu, choices)
      }
    }
  }

  const points = new Map<string, SavePoint>()
  for (const [menu, choices] of splits) {
    if (choices.size < 2) continue
    const section = planner.sectionOf(menu)
    const arms = graph.questions[menu].filter(choice => choices.has(choice))
      .map(choice => ({ choice, targets: Object.keys(choices.get(choice)!).sort(), paths: choices.get(choice)! }))
    const routes = new Set(arms.flatMap(arm => arm.targets.map(planner.sectionOf)))
    const scope = routes.size > 1 ? 'cross-route' : 'in-route'
    // Identical partitions share a target path, so retaining the first
    // critical menu in traversal order preserves the earliest mandatory split.
    const key = JSON.stringify([section, arms.map(arm => arm.targets).sort()])
    if (!points.has(key)) points.set(key, { menu, section, scope, arms })
  }
  const savePoints = [...points.values()]
  for (const point of savePoints) {
    if (point.section === 'after-story') continue
    for (const arm of point.arms) for (const [id, path] of Object.entries(arm.paths)) {
      const { progress, plan } = runs.get(id)!
      const target = graph.targets.find(t => t.id === id)!
      const section = planner.sectionOf(id)
      const variants = new Map<string, Set<string>>()
      for (const route of target.routes ?? []) for (const gate of route) {
        if (gate.kind !== 'history' || gate.accepts.includes(null)) continue
        for (const c of gate.accepts) if (c) {
          if (!variants.has(gate.key)) variants.set(gate.key, new Set())
          variants.get(gate.key)!.add(c)
        }
      }
      // Checks feeding the same continuation can be alternatives. Keep
      // independent detours (e.g. optional scenes) out of the same clause.
      function checked(run: typeof plan) {
        const at = run.path.indexOf(point.menu)
        const prefix = new Set(run.path.slice(0, at))
        const result = new Map<string, string>()
        function add(gate: Gate, continuation: string) {
          if (gate.kind !== 'history' || gate.school || gate.accepts.includes(null)) return
          for (const c of gate.accepts) if (c && nodes.get(c)?.pick && prefix.has(c)) result.set(c, continuation)
        }
        for (const check of run.checks ?? []) {
          if (check.at < at || planner.sectionOf(run.path[check.at]) !== section) continue
          const branch = nodes.get(run.path[check.at + 1])!
          add(check.gate, branch.edges.length === 1 ? branch.edges[0].to : branch.id)
        }
        // Composite targets have their own parallel predicates, independent
        // of which chart edges happened to lead to the card.
        for (const options of variants.values()) {
          if (options.size !== 1) continue
          for (const c of options) if (prefix.has(c) && nodes.get(c)?.pick) result.set(c, id)
        }
        return result
      }
      const original = checked(plan)
      const mandatory = new Set<string>()
      for (const option of new Set([...path.critical, ...original.keys()])) {
        const excluded = new Set([option])
        let witness = planner.avoiding(id, progress, arm.choice, excluded)
        if (!witness.path.length) {
          mandatory.add(option)
          continue
        }
        if (!original.has(option)) continue
        // Another run may skip the menu altogether or defer this decision
        // until after the save. Only report a group if avoiding all fails.
        while (witness.path.length) {
          const replacement = [...checked(witness)].find(([c, join]) =>
            join === original.get(option) && !original.has(c) &&
            nodes.get(c)!.pick![0] !== nodes.get(option)!.pick![0])
          if (!replacement) break
          excluded.add(replacement[0])
          witness = planner.avoiding(id, progress, arm.choice, excluded)
        }
        if (!witness.path.length) path.alternatives.push([...excluded].sort())
      }
      path.critical = [...mandatory]
      if (point.section.startsWith('public/')) {
        path.prior = plan.path.slice(0, plan.path.indexOf(point.menu)).filter(c =>
          original.has(c) ? mandatory.has(c) : path.prior.includes(c))
        path.outcome = path.prior.filter(c => original.has(c))
      }
    }
  }
  // A repeat-only menu can require a prior clear even when its endings
  // are reachable by other paths. Probe the menu separately from its arms.
  const menus = savePoints.filter(point => point.section === 'after-story')
  const menuPlanner = createPathPlanner({
    ...graph, targets: menus.map(({ menu }) => ({ id: menu, kind: 'event' })),
  })
  for (const point of menus) {
    const { menu } = point
    const gates = menuPlanner.plan(menu, unlocked).missing.filter(g => g.kind !== 'history')
    if (!gates.length) continue
    saveRequirements[menu] = gates
    point.replay = gates.some(g => g.kind === 'clear' && g.matches) &&
      gates.some(g => g.kind === 'progress' && 'minimum' in g.requirement && g.requirement.minimum === MAX_ORBS)
    if (!point.replay) continue
    // At the full-orb replay fork only ending variants remain to replay.
    const repeat = replayProgress(graph, gates, unlocked)
    for (const arm of point.arms) {
      arm.targets = arm.targets.filter(id => planner.plan(id, repeat, { start: arm.choice }).path.length > 0)
      arm.paths = Object.fromEntries(arm.targets.map(id => [id, arm.paths[id]]))
    }
  }
  return { savePoints, saveRequirements, saveDates }
}
