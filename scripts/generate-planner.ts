import { flagBit, forward, guard, initialState, updates, type State, type Value } from '../web/src/planner-transition.ts'
import { replayProgress } from '../web/src/save-points.ts'
import { createPathPlanner } from '../web/src/path-planner.ts'
import { readFileSync } from 'node:fs'
import { countOrbs, AFTER_STORY_CLEAR_FLAGS, FUKO_ENDINGS, MAX_ORBS, plannerClearKey, setOrbCount } from '../web/src/save.ts'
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
  const { graph } = generateGraph(root)
  return { ...graph, ...deriveSavePoints(graph) }
}

export function generateGraph(root = dataRoot) {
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
    if (parent.id === 'apr23_1061' || parent.id === 'apr21_0521') {
      const taken = child.scriptPoints![0].branch
      if (parent.id === 'apr23_1061') {
        add(history(child, taken ? 'apr21_0070' : 'apr21_0060', !taken))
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
      // The same guard ran this morning (seen0421:22,196). A resumed run
      // can supply that single result instead of reconstructing both days.
      const check = node.id === 'apr21_0371' ? observed('apr21_0030')
        : node.conditionFormula && compileFormula(node, node.conditionFormula)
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
      if (node.id === 'after_story_1540') for (const edge of edges) edge.prior = true
      // Direct scene requests do not add endings to the public catalog.
      if (dayReturns.has(node.id) || node.id === 'apr14_0080') out.sideTarget = true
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
  return { graph, source }
}

function deriveSavePoints(graph: PlannerGraph) {
  const saveRequirements: PlannerData['saveRequirements'] = {}
  const planner = createPathPlanner(graph)
  const unlocked = AFTER_STORY_CLEAR_FLAGS.map(plannerClearKey)
  const nodes = new Map(graph.nodes.map(n => [n.id, n]))
  const saveDates: Record<string, string> = {}
  // Branch subgraphs can be stored after later dates in the source array.
  for (const date of graph.nodes.filter(n => n.date)) {
    const pending = new Set([date.id])
    for (const id of pending) {
      const node = nodes.get(id)!
      if (node.pick || node.menu || node.seen) saveDates[id] = date.id
      for (const edge of node.edges) {
        const next = nodes.get(edge.to)!
        if (!next.date && next.section === date.section) pending.add(next.id)
      }
    }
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
        paths[target.id] = {
          prior: [], alternatives: [], outcome: [], implied: [],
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
  const sets = historySets(graph)
  for (const point of savePoints) {
    if (point.section === 'after-story') continue
    for (const arm of point.arms) for (const [id, path] of Object.entries(arm.paths)) {
      const { progress, plan } = runs.get(id)!
      const at = plan.path.indexOf(point.menu)
      const prefix = plan.path.slice(0, at).filter(c => nodes.get(c)!.pick)
      const checked = new Set(plan.checks?.filter(check => check.at >= at &&
        planner.sectionOf(plan.path[check.at]) === planner.sectionOf(id)).map(check => check.gate.key))
      for (const route of graph.targets.find(t => t.id === id)?.routes ?? []) {
        for (const gate of route) if (gate.kind === 'history') checked.add(gate.key)
      }
      const { success, possible, witness } = sets.analyze(point.menu, arm.choice, id, progress)
      const { picked, invert, and } = sets
      // A choice common to every successful run matters only if some run
      // can reach this very menu without it. Keep implied answers solely
      // to reject contradictory recorded histories.
      const missing = (c: string) => invert(picked(c))
      for (const c of prefix) {
        if (possible(and(success, missing(c)))) continue
        if (possible(missing(c))) path.prior.push(c)
        else path.implied.push(c)
      }
      if (point.section.startsWith('public/')) path.outcome = path.prior.filter(c => checked.has(nodes.get(c)!.pick![0]))
      const clause = (choices: string[]) => choices.map(picked).reduce(and, 1)
      const required = clause(path.prior)
      const failure = and(required, invert(success))
      if (!possible(failure)) continue
      // Cover the remaining successful histories one witness at a time.
      // A conjunction is safe only when no failing prefix satisfies it.
      let remaining = success
      let run = prefix
      while (run.length) {
        let example = run.filter(c => !path.prior.includes(c) && !path.implied.includes(c))
        const priority = (c: string) => {
          const key = nodes.get(c)!.pick![0]
          if (checked.has(key)) return 2
          return sets.depends(success, key) || nodes.get(c)!.edges.some(e => sets.depends(success, e.to)) ? 1 : 0
        }
        const direct = example.filter(priority)
        if (!possible(and(failure, clause(direct)))) example = direct
        else if (possible(and(failure, clause(example)))) throw Error('Insufficient prefix for ' + id + ' at ' + point.menu)
        // Drop unrelated blocks first, preserving direct guard inputs over
        // incidental choices that happen to imply the same history.
        function minimize(block: string[]) {
          const trial = example.filter(x => !block.includes(x))
          if (!possible(and(failure, clause(trial)))) example = trial
          else if (block.length > 1) {
            const mid = block.length >> 1
            minimize(block.slice(0, mid))
            minimize(block.slice(mid))
          }
        }
        minimize([...example].sort((a, b) => priority(a) - priority(b)))
        path.alternatives.push(example)
        remaining = and(remaining, invert(clause(example)))
        run = witness(remaining)
      }
      if (path.alternatives.every(group => group.length === 1)) path.alternatives.sort()
      if (point.section.startsWith('public/') && path.alternatives.every(group =>
        group.every(c => checked.has(nodes.get(c)!.pick![0]) || sets.depends(success, nodes.get(c)!.pick![0])))) {
        path.outcome.push(...path.alternatives.flat())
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

// A reduced decision diagram represents sets of run histories. Each question
// has one branch per answer plus the unset branch. Sharing equal suffixes
// keeps independent menus from multiplying the number of runs.
export function historySets(graph: PlannerGraph) {
  const domains = new Map<string, Value[]>()
  for (const node of graph.nodes) {
    if (node.menu && graph.questions[node.id]) domains.set(node.id, [null, ...graph.questions[node.id]])
    if (node.seen) domains.set(node.id, [null, node.id])
  }
  for (const flag of Object.keys(graph.clears)) domains.set(plannerClearKey(Number(flag)), [null, 'yes'])
  domains.set('orbs', Array.from({ length: MAX_ORBS + 1 }, (_, n) => String(n)))
  function register(g: Gate) {
    if (g.kind === 'progress' && g.requirement.kind === 'event') domains.set(g.requirement.key, [null, 'yes'])
  }
  for (const node of graph.nodes) {
    node.gates?.forEach(register)
    for (const edge of node.edges) edge.gates?.forEach(register)
  }
  for (const target of graph.targets) target.routes?.flat().forEach(register)
  const rank = new Map([...domains.keys()].reverse().map((key, i) => [key, i]))
  const table: { key: string; children: number[] }[] = []
  const ids = new Map<string, number>()
  const memo = new Map<string, number>()
  // Terminals 0 and 1 mean no histories and all histories respectively.
  function branch(key: string, children: number[]) {
    if (children.every(c => c === children[0])) return children[0]
    const signature = key + ':' + children.join(',')
    let id = ids.get(signature)
    if (id === undefined) {
      id = table.push({ key, children }) + 1
      ids.set(signature, id)
    }
    return id
  }
  function combine(a: number, b: number, union: boolean): number {
    if (a === b) return a
    if (a > b) return combine(b, a, union)
    if (a === 0) return union ? b : 0
    if (a === 1) return union ? 1 : b
    const signature = a + (union ? '+' : '*') + b
    const cached = memo.get(signature)
    if (cached !== undefined) return cached
    const x = table[a - 2], y = table[b - 2]
    const key = rank.get(x.key)! < rank.get(y.key)! ? x.key : y.key
    const result = branch(key, domains.get(key)!.map((_, i) =>
      combine(x.key === key ? x.children[i] : a, y.key === key ? y.children[i] : b, union)))
    memo.set(signature, result)
    return result
  }
  const and = (a: number, b: number) => combine(a, b, false)
  const or = (a: number, b: number) => combine(a, b, true)
  function invert(id: number): number {
    if (id < 2) return 1 - id
    const cached = memo.get('!' + id)
    if (cached !== undefined) return cached
    const { key, children } = table[id - 2]
    const result = branch(key, children.map(invert))
    memo.set('!' + id, result)
    return result
  }
  const equals = (key: string, value: Value) => branch(key, domains.get(key)!.map(v => Number(v === value)))
  const nodes = new Map(graph.nodes.map(n => [n.id, n]))
  const picked = (id: string) => equals(...nodes.get(id)!.pick!)
  function gate(g: Gate) {
    const { key, accepts } = guard(g)
    return branch(key, domains.get(key)!.map(v => Number(accepts.includes(v))))
  }
  const compiled = new Map<Gate[], number>()
  function guards(gates?: Gate[]) {
    if (!gates) return 1
    if (!compiled.has(gates)) compiled.set(gates, gates.map(gate).reduce(and, 1))
    return compiled.get(gates)!
  }
  // Substitute the value written by a node into its continuation.
  function before(id: number, key: string, value: Value, counts?: number[]): number {
    if (id < 2) return id
    const node = table[id - 2]
    if (rank.get(node.key)! > rank.get(key)!) return id
    if (node.key === key) return counts
      ? branch(key, node.children.map((_, i) => node.children[counts[i]]))
      : node.children[domains.get(key)!.indexOf(value)]
    const signature = id + ':' + key + ':' + value + ':' + counts
    const cached = memo.get(signature)
    if (cached !== undefined) return cached
    const result = branch(node.key, node.children.map(c => before(c, key, value, counts)))
    memo.set(signature, result)
    return result
  }
  const planner = createPathPlanner(graph)
  // A bypass can only supply the unset value at a join if its predecessor
  // cannot have written that key. Eliminate those variables at the join.
  const keys = [...domains.keys()]
  const parents = new Map<string, { from: string; edge: PlannerEdge; unset: string[] }[]>()
  for (const n of graph.nodes) for (const edge of n.edges) {
    if (edge.unresolved) continue
    if (!parents.has(edge.to)) parents.set(edge.to, [])
    const unset = keys.filter(key => planner.canHaveHistory(key, edge.to) && !planner.canHaveHistory(key, n.id))
    parents.get(edge.to)!.push({ from: n.id, edge, unset })
  }
  // Least fixed point: a retry succeeds only if some finite continuation wins.
  function backward(end: string, condition: number, stop?: string, fromRoot = false) {
    const wins = new Map<string, number>()
    const visited = new Set<string>()
    const order: string[] = []
    function visit(id: string) {
      if (id === stop || visited.has(id)) return
      visited.add(id)
      for (const { from } of parents.get(id) ?? []) visit(from)
      order.push(id)
    }
    visit(end)
    const queue = new Set(order.reverse())
    function add(id: string, value: number) {
      const node = nodes.get(id)!
      for (const op of [...updates(node)].reverse()) {
        value = before(value, op.key, op.value)
        if (op.kind === 'award') {
          const fresh = before(value, 'orbs', null, op.counts)
          if (fresh !== value) value = or(and(equals(op.key, null), fresh), and(equals(op.key, 'yes'), value))
        }
      }
      const old = wins.get(id) ?? 0
      const next = or(old, and(guards(node.gates), value))
      if (next === old) return
      wins.set(id, next)
      if (id !== stop) queue.add(id)
    }
    add(end, condition)
    for (const id of queue) {
      queue.delete(id)
      if (!wins.has(id)) continue
      for (const { from, edge, unset } of parents.get(id) ?? []) {
        if (from === end) continue
        let value = and(guards(edge.gates), wins.get(id)!)
        if (fromRoot) for (const key of unset) value = before(value, key, null)
        add(from, value)
      }
    }
    return wins
  }
  function contains(set: number, read: (key: string) => Value) {
    while (set >= 2) {
      const { key, children } = table[set - 2]
      set = children[domains.get(key)!.indexOf(read(key))]
    }
    return set === 1
  }
  function matches(set: number, progress: string[], current: Record<string, Value> = {}) {
    return contains(set, key => key === 'orbs' ? String(countOrbs(progress)) : progress.includes(key) ? 'yes' : current[key] ?? null)
  }
  const reach = new Map<string, number>()
  function analyze(menu: string, choice: string, target: string, progress: string[], school: Record<string, Value> = {}) {
    const root = planner.sectionOf(menu) === 'after-story' ? graph.roots.after : graph.roots.school
    const routes = graph.targets.find(t => t.id === target)!.routes
    const wins = backward(target, routes?.map(guards).reduce(or, 0) ?? 1, menu, true)
    const visible = nodes.get(menu)!.edges.filter(e => e.to === choice && !e.unresolved)
      .map(e => guards(e.gates)).reduce(or, 0)
    const success = and(wins.get(choice) ?? 0, visible)
    function possible(condition: number) {
      const key = menu + ':' + condition
      if (!reach.has(key)) reach.set(key, backward(menu, condition, undefined, true).get(root) ?? 0)
      return matches(reach.get(key)!, progress, school)
    }
    function witness(condition: number) {
      const prefix = backward(menu, condition, undefined, true)
      if (!matches(prefix.get(root) ?? 0, progress, school)) return []
      const events = new Set(progress)
      const clears = Object.keys(graph.clears).reduce((bits, flag) =>
        events.has(plannerClearKey(+flag)) ? bits | flagBit(+flag) : bits, 0n)
      const { enter, leave } = forward(events, (g, state) => (g.school ? state.school : state.current)[g.key] ?? null)
      const choices: string[] = []
      const visited = new Set<string>()
      function walk(at: string, previous: State): State | undefined {
        const n = nodes.get(at)!
        const state = enter(n, previous, [], 'strict')
        if (!state) return
        if (at === menu) return state
        const key = JSON.stringify([at, state.current, String(state.clears), state.orbs])
        if (visited.has(key)) return
        visited.add(key)
        if (n.pick) choices.push(n.pick[1])
        for (const e of n.edges) {
          if (e.unresolved || !leave(e, state, [], 'strict')) continue
          if (contains(prefix.get(e.to) ?? 0, key => key === 'orbs' ? String(state.orbs) : key.startsWith('clear:')
            ? state.clears & flagBit(Number(key.slice(6))) ? 'yes' : null
            : events.has(key) ? 'yes' : state.current[key] ?? school[key] ?? null)) {
            const result = walk(e.to, state)
            if (result) return result
          }
        }
        if (n.pick) choices.pop()
      }
      const result = walk(root, initialState(countOrbs(progress), clears, {}, school))
      if (!result) throw Error('No witness at ' + menu)
      return choices.filter(c => result.current[nodes.get(c)!.pick![0]] === c)
    }
    return { success, possible, witness }
  }
  function depends(set: number, key: string): boolean {
    const visited = new Set<number>()
    function walk(id: number): boolean {
      if (id < 2 || visited.has(id)) return false
      visited.add(id)
      const n = table[id - 2]
      return n.key === key || n.children.some(walk)
    }
    return walk(set)
  }
  // Start with empty run history, allowing any consistent persistent progress.
  // AFTER STORY inherits school choices from a run that cleared Nagisa.
  function reachable(end: string, condition: number): boolean {
    const after = planner.sectionOf(end) === 'after-story'
    const root = after ? graph.roots.after : graph.roots.school
    let set = backward(end, condition, undefined, true).get(root) ?? 0
    for (const key of keys) {
      if (nodes.has(key) && (planner.sectionOf(key) === 'after-story') === after) set = before(set, key, null)
    }
    if (!after || !set) return set !== 0
    // Persistent state can change between runs. Retain only school history.
    function transfer(id: number): number {
      if (id < 2) return id
      const { key, children } = table[id - 2]
      return nodes.has(key) ? id : children.map(transfer).reduce(or, 0)
    }
    return reachable(graph.clears[1], transfer(set))
  }
  return { reachable, equals, analyze, picked, invert, and, or, backward, matches, guards, depends }
}
