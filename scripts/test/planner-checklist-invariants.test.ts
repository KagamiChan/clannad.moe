import assert from 'node:assert/strict'
import { test } from 'vitest'
import { createPathPlanner, isKeyChoice } from '@clannad/core/path-planner'
import type { Gate } from '@clannad/core/planner-types'
import { MAX_ORBS, plannerClearKey, setOrbCount, countOrbs } from '@clannad/core/save'
import { guide } from './guide-fixture.ts'
import { data } from './planner-snapshot.ts'
import { planner, prerequisites, planWithPrerequisites, withTarget, sharedHistorySets } from './planner-fixture.ts'

test('skipped introductions and unanswered resume gates do not imply losing choices', () => {
  const tomoyo = planner.plan('tomoyo_0950', [])
  const intro = tomoyo.choices.find((step) => step.menu === 'apr15_0260')!
  assert.ok(!isKeyChoice(intro))
  assert.ok(intro.free.includes('apr15_0280'))
  const alternate = createPathPlanner({
    ...data,
    nodes: data.nodes.map((node) =>
      node.id === intro.menu ? { ...node, edges: node.edges.filter((e) => e.to !== intro.choice) } : node,
    ),
  })
  const skipped = alternate.plan('tomoyo_0950', [])
  assert.equal(skipped.path.at(-1), 'tomoyo_0950')
  assert.ok(!skipped.path.includes('apr16_0410'))
  const resumed = planner.plan('yukine_0620', [], { start: 'yukine_0060' })
  assert.ok(resumed.choices[0].unresolvedAlternatives)
  assert.ok(!resumed.overlay!.traps.has('yukine_0070'))
  for (const answer of ['apr15_0270', 'apr15_0280', null]) {
    const plan = planner.plan('yukine_0620', [], { start: 'yukine_0060', current: { apr15_0260: answer } })
    assert.ok(!plan.choices[0].traps.length)
  }
})

test('save prerequisites exclude dominators and exactly cover successful histories for every arm', () => {
  const { analyze, and, or, picked, invert } = sharedHistorySets()
  for (const point of data.savePoints)
    for (const arm of point.arms)
      for (const id of arm.targets) {
        const path = arm.paths[id]
        const context = point.menu + ' → ' + id
        const { progress, school } = prerequisites(id)
        const state = point.replay ? setOrbCount([...progress, plannerClearKey(43)], MAX_ORBS) : progress
        const { success, possible } = analyze(
          point.menu,
          arm.choice,
          id,
          state,
          point.section === 'after-story' ? school : {},
        )
        assert.ok(possible(success), context)
        function check(conditions: string[], examples: string[][]) {
          for (const c of [...conditions, ...examples.flat()]) {
            assert.ok(possible(invert(picked(c))), context + ' dominator ' + c)
          }
          for (const c of conditions) {
            assert.ok(!possible(and(success, invert(picked(c)))), context + ' unnecessary ' + c)
          }
          let cover = 0
          for (const example of examples.length ? examples : [[]]) {
            const fixed = [...conditions, ...example].map(picked).reduce(and, 1)
            assert.ok(possible(fixed), context + ' impossible example ' + example)
            assert.ok(!possible(and(fixed, invert(success))), context + ' insufficient ' + example)
            for (const c of example) {
              const reduced = [...conditions, ...example.filter((x) => x !== c)].map(picked).reduce(and, 1)
              assert.ok(possible(and(reduced, invert(success))), context + ' redundant ' + c)
            }
            cover = or(cover, fixed)
          }
          assert.ok(!possible(and(success, invert(cover))), context + ' missed alternative')
        }
        check(path.prior, path.alternatives)
        if (id === 'tomoyo_0950' && point.menu === 'apr16_0410') {
          assert.throws(() => check([...path.prior, 'apr15_0270'], []), /dominator/)
        }
        if (point.menu === 'fujibayashi_0200') assert.throws(() => check(['fujibayashi_0040'], []), /dominator/)
        if (id === 'nagisa_1690' && point.menu === 'nagisa_1630') {
          assert.throws(() => check([], [['apr23_1110'], ['nagisa_1150']]), /insufficient/)
        }
      }
})

test('every ending, light and special event has a plan with its prerequisites', () => {
  for (const { id } of data.targets) {
    const plan = planWithPrerequisites(id)
    assert.equal(plan.path.at(-1), id, id + ': ' + plan.status)
    if (plan.path.includes('apr18_0200')) {
      const picked = (id: string) => plan.path.includes(id)
      assert.equal(picked('apr18_0160') || picked('apr18_0180'), !picked('apr18_0170') && !picked('apr18_0190'), id)
    }
    assert.equal(new Set(plan.choices.map((step) => step.menu)).size, plan.choices.length, id)
    for (const step of plan.choices) {
      assert.ok(plan.path.includes(step.menu) && plan.path.includes(step.choice), step.menu)
      assert.equal(plan.overlay?.critical.has(step.choice), isKeyChoice(step), step.choice)
    }
  }
})

test('first and repeat clears follow opposite arms at each light gate', () => {
  for (const [gate, award, next] of [
    ['kotomi_0871', 'kotomi_0880', 'kotomi_0950'],
    ['kappei_0231', 'kappei_0240', 'kappei_0270'],
    ['tomoyo_0921', 'tomoyo_0930', 'tomoyo_0931'],
    ['tomoyo_0931', 'tomoyo_0940', 'tomoyo_0950'],
    ['fujibayashi_0641', 'fujibayashi_0660', 'fujibayashi_0680'],
    ['yukine_0581', 'yukine_0590', 'yukine_0620'],
    ['nagisa_1671', 'nagisa_1690', 'nagisa_1710'],
    ['after_story_0541', 'after_story_0560', 'after_story_0590'],
    ['after_story_0621', 'after_story_0630', 'after_story_0640'],
    ['after_story_0961', 'after_story_0970', 'after_story_0980'],
    ['after_story_1751', 'after_story_1760', 'after_story_1770'],
    ['after_story_1811', 'after_story_1830', 'after_story_1831'],
    ['after_story_1831', 'after_story_1840', 'after_story_1850'],
  ]) {
    const flag = data.targets.find((t) => t.id === award)!.flag!
    const base = prerequisites(award).progress
    const run = withTarget(next)
    const first = run.plan(next, base, { start: gate })
    const repeat = run.plan(next, [...base, plannerClearKey(flag)], { start: gate })
    assert.equal(first.path.at(-1), next)
    assert.equal(repeat.path.at(-1), next)
    assert.ok(first.path.includes(award), gate)
    assert.ok(!repeat.path.includes(award), gate)
    assert.notEqual(first.path[1], repeat.path[1], gate)
  }
})

const badgeTargets = {
  misae: ['misae_0140'],
  tomoyo: ['tomoyo_0950'],
  yukine: ['yukine_0620'],
  kyou: ['fujibayashi_0680'],
  ryou: ['fujibayashi_0490'],
  kappei: ['kappei_0270'],
  mei: ['sunohara_0560', 'sunohara_0570'],
  kotomi: ['kotomi_0950'],
  fuko: ['fuuko_1700', 'fuuko_1860', 'fuuko_1870', 'after_story_1830'],
  nagisa: ['nagisa_2010'],
  koumura: ['nagisa_1710'],
  akio: ['after_story_0560', 'after_story_0590'],
  yoshino: ['after_story_0970'],
  naoyuki: ['after_story_1760'],
  ushio: ['after_story_1860'],
  kouko: ['after_story_1840'],
}

function routeBadges() {
  const badges = new Map<string, Map<string, string>>()
  for (const section of guide.sections.values()) {
    for (const node of section.nodes) {
      const effects = node.routeBadges.filter((b) => b.effect === 'enter' || b.effect === 'exit')
      badges.set(node.id, new Map(effects.map((b) => [b.key, b.effect])))
    }
  }
  return badges
}

function assertPlanBadges(key: string, id: string, badges: Map<string, Map<string, string>>) {
  const plan = planWithPrerequisites(id)
  assert.ok(['reachable', 'conditional'].includes(plan.status), id + ': ' + plan.status)
  assert.equal(plan.path.at(-1), id)
  for (const node of plan.path)
    assert.ok(badges.get(node)?.get(key) !== 'exit', `${id} path includes exit:${key} at ${node}`)
  for (const step of plan.choices)
    for (const trap of step.traps)
      assert.ok(badges.get(trap)?.get(key) !== 'enter', `${id} trap includes enter:${key} at ${trap}`)
}

test('every route badge agrees with planned paths and traps', () => {
  const badges = routeBadges()
  const keys = new Set([...badges.values()].flatMap((effects) => [...effects.keys()]))
  assert.deepEqual(new Set(Object.keys(badgeTargets)), keys)
  for (const [key, ids] of Object.entries(badgeTargets)) for (const id of ids) assertPlanBadges(key, id, badges)
})

test('inverted route badges fail on both the planned option and its trap', () => {
  const badges = routeBadges()
  const check = () => assertPlanBadges('misae', 'misae_0140', badges)
  badges.set('apr20_0220', new Map([['misae', 'enter']]))
  assert.throws(check, /trap includes enter:misae at apr20_0220/)
  badges.set('apr20_0230', new Map([['misae', 'exit']]))
  assert.throws(check, /path includes exit:misae at apr20_0230/)
})

// Replay independently of solver reachability. Only displayed instructions
// constrain menus. At an unmodeled fork use the explicit route assumption.
function replayChecklist(id: string, omit?: string) {
  const { progress, school } = prerequisites(id)
  const plan = planWithPrerequisites(id)
  const nodes = new Map(data.nodes.map((node) => [node.id, node]))
  const instructions = new Map(plan.choices.filter(isKeyChoice).map((step) => [step.menu, step.choice]))
  if (omit) instructions.delete(omit)
  const assumptions = new Map(plan.conditions.map((c) => [c.node, c.branch]))
  assert.equal(assumptions.size, plan.conditions.length, id)
  for (const [node, branch] of assumptions) {
    assert.ok(plan.path.includes(node), node)
    if (node !== branch) assert.equal(plan.path[plan.path.indexOf(node) + 1], branch)
  }
  assert.ok(!assumptions.has('apr14_0050'), id)
  const inBook = id === 'apr20_0360' || id === 'apr20_0780'
  if (!inBook) assert.ok(!plan.path.includes('apr20_0360'), id)
  const start = planner.sectionOf(id) === 'after-story' ? data.roots.after : data.roots.school
  const routes = data.targets.find((target) => target.id === id)?.routes
  const written = new Set(
    [
      ...(routes?.flat() ?? []),
      ...data.nodes.flatMap((node) => [...(node.gates ?? []), ...node.edges.flatMap((edge) => edge.gates ?? [])]),
    ].flatMap((g) => (g.kind === 'history' && !g.school ? [g.key] : [])),
  )
  const visited = new Set<string>()
  const stack = new Set<string>()
  function walk(at: string, current: Record<string, string>, flags: Set<string>, count: number) {
    const node = nodes.get(at)!
    const key = JSON.stringify([at, current, [...flags], count])
    assert.ok(!stack.has(key), id + ' cycles at ' + at)
    if (visited.has(key)) return
    stack.add(key)
    function allows(gate: Gate) {
      if (gate.kind === 'history') {
        const answers: Record<string, string> = gate.school ? school : current
        return gate.accepts.includes(answers[gate.key] ?? null)
      }
      if (gate.kind === 'clear') return flags.has(plannerClearKey(gate.flag)) === gate.matches
      const r = gate.requirement
      const met =
        r.kind === 'event'
          ? flags.has(r.key)
          : 'exact' in r
            ? count === r.exact
            : 'maximum' in r
              ? count <= r.maximum
              : count >= r.minimum
      return met === gate.matches
    }
    assert.ok(node.gates?.every(allows) ?? true, id + ' invalid entry ' + at)
    if (at === id) {
      assert.ok(!routes || routes.some((route) => route.every(allows)), id + ' missing event prerequisites')
      stack.delete(key)
      return
    }
    if (node.seen) current = { ...current, [at]: at }
    if (node.pick && written.has(node.pick[0])) current = { ...current, [node.pick[0]]: node.pick[1] }
    if (node.award) {
      flags = new Set(flags).add(plannerClearKey(node.award.flag))
      count = Math.min(MAX_ORBS, count + node.award.orbs)
    }
    const choice = instructions.get(at)
    const edges = node.edges
    const next = new Set(
      edges
        .filter((edge) => {
          if (choice && edge.to !== choice) return false
          if (edge.basis && !edge.modeled && assumptions.has(at) && edge.to !== assumptions.get(at)) return false
          return (edge.gates?.every(allows) ?? true) && (nodes.get(edge.to)!.gates?.every(allows) ?? true)
        })
        .map((edge) => edge.to),
    )
    assert.ok(next.size, id + ' dead end at ' + at)
    if (assumptions.has(at) && assumptions.get(at) !== at) {
      assert.deepEqual([...next], [assumptions.get(at)], id + ' contradicts ' + at)
    }
    for (const to of next) walk(to, current, flags, count)
    stack.delete(key)
    visited.add(key)
  }
  walk(start, {}, new Set(progress), countOrbs(progress))
}

test('every displayed checklist survives every unlisted choice from its root', () => {
  for (const { id } of data.targets) replayChecklist(id)
  assert.throws(() => replayChecklist('fuuko_0850', 'fuuko_0260'), /fuuko_0850 contradicts fuuko_0820/)
  assert.throws(() => replayChecklist('tomoyo_0520', 'tomoyo_0060'), /missing event prerequisites/)
  assert.throws(() => replayChecklist('misae_0140', 'misae_0020'), /dead end at misae_0150/)
})
