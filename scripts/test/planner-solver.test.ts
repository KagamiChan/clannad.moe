import { variant, withoutPruning } from './planner-variant.ts'
import { historyDiagram } from '../planner/history-diagram.ts'
import type { History } from '@clannad/core/planner-transition'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { createPathPlanner, type Plan, type RunHistory } from '@clannad/core/path-planner'
import type { PlannerNode } from '@clannad/core/planner-types'
import { plannerClearKey, setOrbCount } from '@clannad/core/save'
import { data } from './planner-snapshot.ts'
import { planner, unlocked, fixture } from './planner-fixture.ts'

const uncached = await variant(
  withoutPruning,
  ['if (budget >= 0 && base)', 'if (false)'],
  ['school ? undefined : remember', 'undefined'],
)
const accepts = (key: string, ...values: string[]) => ({ kind: 'history' as const, key, accepts: values })
const decoy: PlannerNode = {
  id: 'locked',
  section: 0,
  gates: [{ kind: 'clear', flag: 1, matches: true }],
  edges: [{ to: 'end' }],
}
const endNode: PlannerNode = { id: 'end', section: 0, edges: [] }

test('a recovery witness reaches the resume node before applying its updates', () => {
  const y = accepts('Y', 'Y')
  const k = { kind: 'history' as const, key: 'K', accepts: [null] }
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'Y' }, { to: 'K' }] },
    { id: 'Y', section: 0, seen: true, edges: [{ to: 'K' }] },
    { id: 'K', section: 0, menu: true, seen: true, gates: [y, k], edges: [{ to: 'end' }] },
    endNode,
  ])
  const game = createPathPlanner(graph)
  const history = { start: 'K' }
  const plan = game.plan('end', [], history)
  assert.equal(plan.status, 'blocked')
  assert.deepEqual(plan.missing, [k])
  assert.equal(game.canRecordHistory(y, 'Y', history.start, [], history), true)
  assert.equal(game.canSkipHistory(y, history.start, [], history), false)
  assert.equal(game.canSkipHistory(k, history.start, [], history), false)

  const [first, resume] = game.recoveryQuestions({ ...plan, missing: [y, k] }, 'end', [], history)
  assert.deepEqual(first.options, ['Y'])
  assert.equal(resume.key, 'K')
  assert.equal(resume.skip, false)
  assert.deepEqual(resume.accepts, [])
  assert.deepEqual(resume.options, [])
  assert.deepEqual(resume, uncached(graph).recoveryQuestions(plan, 'end', [], history)[0])
})

async function counterexample(nodes: PlannerNode[], ...edits: [string, string][]) {
  const graph = fixture([...nodes, decoy, endNode])
  const oracle = uncached(graph).plan('end', [])
  assert.equal(oracle.status, 'reachable')
  assert.deepEqual(createPathPlanner(graph).plan('end', []), oracle)
  const broken = await variant(...edits)
  assert.notEqual(broken(graph).plan('end', []).status, oracle.status)
}

test('fault injection: stack-relative failure cannot close another entry into a cycle', async () => {
  await counterexample(
    [
      { id: 'X', section: 0, edges: [{ to: 'A' }, { to: 'B' }] },
      { id: 'A', section: 0, pick: ['X', 'A'], edges: [{ to: 'H' }] },
      { id: 'B', section: 0, pick: ['X', 'B'], edges: [{ to: 'J' }] },
      { id: 'H', section: 0, edges: [{ to: 'J' }, { to: 'end', gates: [accepts('X', 'B')] }, { to: 'locked' }] },
      { id: 'J', section: 0, edges: [{ to: 'H' }] },
    ],
    ['!result && frame.low >= frame.depth', '!result'],
  )
})

test('fault injection: a fresh option advances a loop that a repeat cannot', async () => {
  // Reproduce the old observation-only stack identity. With full answer
  // tracking, writing Y also advances the first entry through P.
  await counterexample(
    [
      { id: 'X', section: 0, edges: [{ to: 'prior' }, { to: 'H' }] },
      { id: 'prior', section: 0, pick: ['P', 'P'], edges: [{ to: 'H' }] },
      {
        id: 'H',
        section: 0,
        menu: true,
        edges: [
          { to: 'P' },
          { to: 'end', gates: [accepts('Y', 'win')] },
          { to: 'locked' },
          { to: 'dead', gates: [accepts('P', 'P')] },
        ],
      },
      { id: 'dead', section: 0, edges: [] },
      { id: 'P', section: 0, seen: true, pick: ['Y', 'win'], edges: [{ to: 'H' }] },
    ],
    ['if (cycleFacts.has(node.id)) retryMask', 'if (op.key === op.value) retryMask'],
    ['ancestor.reads |= progress', ''],
    ['frame.reads |= progress', ''],
  )
})

test('fault injection: failed sibling guards must contribute their reads', async () => {
  await counterexample(
    [
      { id: 'X', section: 0, edges: [{ to: 'A' }, { to: 'B' }] },
      { id: 'A', section: 0, pick: ['X', 'A'], edges: [{ to: 'H' }] },
      { id: 'B', section: 0, pick: ['X', 'B'], edges: [{ to: 'H' }] },
      { id: 'H', section: 0, edges: [{ to: 'end', gates: [accepts('X', 'B')] }, { to: 'locked' }] },
    ],
    ['if (active && !gate.school)', 'if (false)'],
  )
})

test('fault injection: exhaustion of a bypass probe proves neither outcome', async () => {
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'menu' }, { to: 'end' }] },
    { id: 'menu', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    { id: 'A', section: 0, pick: ['menu', 'A'], edges: [{ to: 'end' }] },
    { id: 'B', section: 0, pick: ['menu', 'B'], edges: [] },
    endNode,
  ])
  const probe = (make: typeof createPathPlanner) => make(graph).plan('end', []).choices[0].conditional
  assert.equal(probe(uncached), true)
  const limit: [string, string] = ['(start, initial, 500)', '(start, initial, 1)']
  const expected = probe(await variant(limit, ['if (budget >= 0 && base)', 'if (false)']))
  assert.equal(expected, 'unknown')
  assert.equal(probe(await variant(limit)), expected)
  for (const value of ['true', 'false']) {
    assert.notEqual(
      probe(await variant(limit, ["attempt.limited ? 'unknown'", 'attempt.limited ? ' + value])),
      expected,
    )
  }
})

test('a retry can establish an observation before its final answer', () => {
  const trace = ['X', 'H', 'P', 'N', 'H', 'Q', 'end']
  for (const visit of [true, false]) {
    const graph = fixture([
      { id: 'X', section: 0, edges: [{ to: 'H' }] },
      { id: 'H', section: 0, menu: true, edges: [{ to: 'P' }, { to: 'Q' }] },
      { id: 'P', section: 0, pick: ['H', 'P'], edges: [{ to: visit ? 'N' : 'H' }] },
      { id: 'N', section: 0, seen: true, edges: [{ to: 'H' }] },
      { id: 'Q', section: 0, pick: ['H', 'Q'], edges: [{ to: 'end', gates: [accepts('N', 'N')] }] },
      endNode,
    ])
    graph.questions = { H: ['P', 'Q'] }
    // Enumerate the finite state space directly, independent of forward() and the solver.
    const pending = [{ path: ['X'], answer: '', observed: false }]
    const seen = new Set<string>()
    let witness
    for (const { path, answer, observed } of pending) {
      const node = graph.nodes.find((n) => n.id === path.at(-1))!
      const state = JSON.stringify([node.id, answer, observed])
      if (seen.has(state)) continue
      seen.add(state)
      if (node === endNode) witness = path
      for (const edge of node.edges) {
        if (edge.to === 'end' && !observed) continue
        pending.push({ path: [...path, edge.to], answer: node.pick?.[1] ?? answer, observed: observed || !!node.seen })
      }
    }
    assert.deepEqual(witness, visit ? trace : undefined)
    const diagram = historyDiagram(graph)
    assert.equal(diagram.matches(diagram.backward('end', 1).get('X') ?? 0, []), visit)
    for (const make of [createPathPlanner, uncached]) {
      const result = make(graph).plan('end', [])
      assert.equal(result.status, visit ? 'reachable' : 'unavailable')
      assert.deepEqual(result.path, witness ?? [])
    }
  }
})

test('a retry can change an ordinary answer without any seen observation', () => {
  const graph = fixture([
    { id: 'X', section: 0, edges: [{ to: 'H' }] },
    { id: 'H', section: 0, menu: true, edges: [{ to: 'P' }, { to: 'Q', gates: [accepts('H', 'P')] }] },
    { id: 'P', section: 0, pick: ['H', 'P'], edges: [{ to: 'H' }] },
    { id: 'Q', section: 0, pick: ['H', 'Q'], edges: [{ to: 'end' }] },
    endNode,
  ])
  graph.questions = { H: ['P', 'Q'] }
  const diagram = historyDiagram(graph)
  assert.ok(diagram.matches(diagram.backward('end', 1).get('X')!, []))
  for (const make of [createPathPlanner, uncached]) {
    assert.deepEqual(make(graph).plan('end', []).path, ['X', 'H', 'P', 'H', 'Q', 'end'])
  }
})

test('shared questions rewind at their route occurrence and preserve earlier choices', () => {
  const start = 'kappei_0180'
  const prefix = { apr24_0660: 'apr24_0670', kappei_0050: 'kappei_0060' }
  const site = planner.activeSite('apr25_0210', start)
  assert.equal(site, 'kappei_0120')
  assert.equal(
    planner.rewind('kappei_0270', [], { start, current: { ...prefix, apr25_0210: null } })?.key,
    'apr25_0210',
  )
  const current = { apr21_0310: 'apr21_0320', apr22_0760: 'apr22_0770', ...prefix, apr25_0210: 'apr25_0220' }
  const gate = planner.rewind('kappei_0270', [], { start, current })
  assert.equal(gate?.key, 'apr25_0210')
  assert.deepEqual(gate.accepts, ['apr25_0230', 'apr25_0240', 'apr25_0250'])
  assert.deepEqual(
    gate.accepts.map((id) => planner.siteChoice(site, id!)),
    ['kappei_0140', 'kappei_0150', 'kappei_0160'],
  )
  const gun = { start: 'gunfight_0660', current: { apr26_0230: null, gunfight_0630: 'gunfight_0650' } }
  const conflict = planner.rewind('gunfight_0760', [], gun)
  assert.equal(conflict?.key, 'apr26_0230')
  const menu = planner.activeSite(conflict.key, gun.start)
  assert.equal(menu, 'gunfight_0300')
  assert.deepEqual(
    conflict.accepts.map((id) => planner.siteChoice(menu, id!)),
    ['gunfight_0310', 'gunfight_0320'],
  )
})

test('rewind preserves strict causal predecessors across all sections', async () => {
  const nodes = new Map(data.nodes.map((n) => [n.id, n]))
  const traced = (
    await variant([
      'if (!accepts.length) return',
      'if (!accepts.length) return; return { key, accepts, retained: trial.current }',
    ])
  )(data)
  const covered = new Set<string>()
  const reach = new Map<string, Set<string>>()
  const descendants = (from: string) => {
    const cached = reach.get(from)
    if (cached) return cached
    const seen = new Set([from])
    for (const id of seen) for (const edge of nodes.get(id)!.edges) seen.add(edge.to)
    reach.set(from, seen)
    return seen
  }
  let trials = 0,
    substitutions = 0
  for (const { id } of data.targets) {
    const progress = planner.sectionOf(id) === 'after-story' ? setOrbCount(unlocked, 8) : [plannerClearKey(20)]
    const sampler = covered.size ? planner : createPathPlanner(data, 'reverse')
    const { path } = sampler.plan(id, progress)
    const recorded = new Map<string, { site: string; answer: string }>()
    for (let i = 1; i < path.length - 1; i++) {
      const pick = nodes.get(path[i])!.pick
      const site = path[i - 1]
      if (!pick || !nodes.get(site)!.menu) continue
      const [last, answer] = pick
      const section = planner.sectionOf(site)
      const start = path[i + 1]
      const prior = [...recorded].filter(([, entry]) => !descendants(site).has(entry.site)).slice(-3)
      recorded.set(last, { site, answer })
      if (covered.has(section) || !prior.length || descendants(start).has(site)) continue
      const prefix = Object.fromEntries(prior.map(([key, entry]) => [key, entry.answer]))
      const check = (current: History) => planner.resume(id, progress, { start, current }).status
      if (check({ ...prefix, [last]: answer }) === 'unavailable') continue
      const single = { ...prefix, [last]: null }
      if (check(single) !== 'unavailable') continue
      const alternative = data.questions[last].find((value) => value !== answer)!
      const multi = { ...prefix, [prior.at(-1)![0]]: null, [last]: alternative }
      if (check(multi) !== 'unavailable') continue
      for (const current of [single, multi]) {
        const gate = traced.rewind(id, progress, { start, current })
        assert.ok(gate?.accepts.length, JSON.stringify({ id, start, current }))
        if (current === single) assert.equal(gate.key, last)
        const blamed = recorded.get(gate.key)!.site
        const upstream = Object.fromEntries(
          Object.entries(current).filter(([key]) => {
            const from = recorded.get(key)!.site
            return descendants(from).has(blamed) && !descendants(blamed).has(from)
          }),
        )
        assert.ok('retained' in gate)
        for (const [key, value] of Object.entries(upstream)) assert.equal((gate.retained as History)[key], value)
        if (current === single) assert.deepEqual(gate.retained, prefix)
        for (const value of gate.accepts) {
          assert.notEqual(
            check({ ...upstream, [gate.key]: value }),
            'unavailable',
            JSON.stringify({ id, start, current, gate, value }),
          )
          substitutions++
        }
        trials++
      }
      covered.add(section)
    }
    if (covered.size === data.sections.length) break
  }
  assert.deepEqual(covered, new Set(data.sections))
  assert.equal(covered.size, 24)
  console.info(JSON.stringify({ sections: covered.size, trials, substitutions }))
})

test('observation parents are branching non-menu cards', () => {
  const nodes = new Map(data.nodes.map((n) => [n.id, n]))
  const keys = new Set([...Object.keys(data.questions), ...data.nodes.filter((n) => n.seen).map((n) => n.id)])
  for (const key of keys) {
    const parent = planner.observationParent(key)
    if (!parent) continue
    const card = nodes.get(parent)!
    assert.ok(!card.menu && !card.pick && card.edges.length > 1 && card.edges.some((e) => e.to === key), key)
  }
})

test('a skipped child rewinds to the decision that exposes it', () => {
  const run = { start: 'apr18_0260', current: { apr15_0140: null } }
  const gate = planner.rewind('tomoyo_0950', [], run)
  assert.deepEqual(gate?.before, ['apr15_0120'])
  assert.deepEqual(gate?.accepts, ['apr15_0160'])
  assert.equal(
    planner.resume('tomoyo_0950', [], { ...run, current: { apr15_0110: 'apr15_0130', apr15_0140: 'apr15_0160' } })
      .status,
    'unavailable',
  )
})

test('the cat changes the offered menu without requiring the combo detour', () => {
  for (const start of ['tomoyo_0010', 'tomoyo_0490']) {
    const target = 'tomoyo_0950'
    const plan = planner.plan(target, [], { start })
    const questions = planner.recoveryQuestions(plan, target, [], { start })
    assert.deepEqual(
      questions.map((q) => [q.key, q.required, q.skip, q.options]),
      [['apr20_0810', false, true, ['apr20_0810']]],
    )
    for (const event of [null, 'apr20_0810'])
      for (const progress of [[], ['clear:13'], ['clear:13', 'clear:31'], ['clear:3']]) {
        const run = { start, current: { apr20_0810: event } }
        const result = planner.plan(target, progress, run)
        assert.equal(result.path.at(-1), target)
        assert.ok(result.path.includes('tomoyo_0510'))
        assert.equal(result.path.includes('tomoyo_0870'), event !== null)
        assert.equal(result.path.includes('tomoyo_0940'), !progress.includes('clear:3'))
      }
  }
})

test('convergent retry menus recommend the direct exit and never mark the loop free', () => {
  for (const target of ['kotomi_0950', 'apr23_0560']) {
    const step = planner.plan(target, []).choices.find((c) => c.menu === 'apr18_0420')
    assert.equal(step?.choice, 'apr18_0440')
    assert.equal(step.kind, 'recommended')
    assert.deepEqual(step.free, [])
  }
})

test('the April 21 orb resume infers the skipped late lunch', () => {
  const history = { start: 'apr21_0590' }
  const target = 'tomoyo_0940'
  const result = planner.resume(target, [], history)
  assert.equal(result.status, 'blocked')
  assert.ok(!result.missing.some((g) => g.kind === 'history' && g.key === 'apr21_0050'))
  assert.deepEqual(result, planner.resume(target, [], { ...history, current: { apr21_0050: null } }))
})

test('a skipped conditional menu rewinds past the merge to the enabling answer', () => {
  const run = { start: 'apr18_0290', current: { apr18_0050: null } }
  const gate = planner.rewind('tomoyo_0950', [], run)
  assert.deepEqual(gate?.before, ['apr17_0120'])
  assert.deepEqual(gate?.accepts, ['apr18_0060'])
})

test('Fuko’s second good ending verifies the hallway call even when the prank proves it', () => {
  const target = 'fuuko_1870'
  const current = { apr24_0780: 'apr24_0800' }
  const plan = planner.plan(target, [], { start: 'fuuko_0190', current })
  assert.ok(plan.inferred?.some(([key, value]) => key === 'apr23_0930' && value === 'apr23_0940'))
  const later = { start: 'fuuko_0220', current: { ...current, apr23_0930: 'apr23_0950' } }
  assert.deepEqual(planner.resume(target, [], later).missing, [accepts('apr24_0200', 'apr24_0210')])
  assert.equal(
    planner.resume(target, [], { ...later, current: { ...later.current, apr24_0200: 'apr24_0220' } }).status,
    'unavailable',
  )
})

test('mid-game resume keeps join caches bounded, canonicalizes join keys, and rejects invalid deferred paths', async () => {
  // Prefix forces (M1=A => M2=C) and (M1=B => M2=D) before resume node R.
  // Suffix branch 1 requires incompatible (M1=A, M2=D) in fewer gates (must be rejected at targetId).
  // Suffix branches 2 & 3 require equivalent (M1=B, M2=D) accumulated in opposite gate orders.
  const graph = fixture([
    { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    { id: 'A', section: 0, pick: ['M1', 'A'], edges: [{ to: 'C' }] },
    { id: 'B', section: 0, pick: ['M1', 'B'], edges: [{ to: 'D' }] },
    { id: 'C', section: 0, pick: ['M2', 'C'], edges: [{ to: 'R' }] },
    { id: 'D', section: 0, pick: ['M2', 'D'], edges: [{ to: 'R' }] },
    {
      id: 'R',
      section: 0,
      menu: true,
      edges: [{ to: 'bad1' }, { to: 'ok1' }, { to: 'ok2' }],
    },
    { id: 'bad1', section: 0, gates: [accepts('M1', 'A')], edges: [{ to: 'bad2', gates: [accepts('M2', 'D')] }] },
    { id: 'bad2', section: 0, edges: [{ to: 'end' }] },
    {
      id: 'ok1',
      section: 0,
      gates: [accepts('M1', 'B')],
      edges: [{ to: 'ok1b', gates: [accepts('M2', 'D')] }],
    },
    { id: 'ok1b', section: 0, edges: [{ to: 'end', gates: [accepts('M1', 'B')] }] },
    {
      id: 'ok2',
      section: 0,
      gates: [accepts('M2', 'D')],
      edges: [{ to: 'ok2b', gates: [accepts('M1', 'B')] }],
    },
    { id: 'ok2b', section: 0, edges: [{ to: 'end' }] },
    endNode,
  ])
  graph.questions = { M1: ['A', 'B'], M2: ['C', 'D'] }

  const actual = createPathPlanner(graph).plan('end', [], { start: 'R' })
  const expected = uncached(graph).plan('end', [], { start: 'R' })
  assert.deepEqual(actual, expected)
  assert.equal(actual.status, 'blocked')
  assert.deepEqual(
    actual.missing.map((g) => (g.kind === 'history' ? [g.key, g.accepts] : g)),
    [
      ['M1', ['B']],
      ['M2', ['D']],
    ],
  )

  // Negative control: when only the incompatible (M1=A, M2=D) suffix branch exists,
  // deferred intermediate checks must still reject the path at targetId.
  const impossible = fixture(
    graph.nodes
      .filter((n) => !n.id.startsWith('ok'))
      .map((n) => ({ ...n, edges: n.edges.filter((e) => !e.to.startsWith('ok')) })),
  )
  impossible.questions = graph.questions
  assert.equal(createPathPlanner(impossible).plan('end', [], { start: 'R' }).status, 'unavailable')
  assert.equal(uncached(impossible).plan('end', [], { start: 'R' }).status, 'unavailable')

  // Verify bounded analysis.caches growth and canonical joins cache reuse.
  const instrumented = await variant(
    [
      'const workspace = new Map<string, ReturnType<typeof prepare>>()',
      'const workspace = new Map<string, ReturnType<typeof prepare>>(); let maxCaches = 0',
    ],
    [
      'const result = search(target, progress, history, replay, { workspace, feasibilityOnly, historyOnly })',
      'const result = search(target, progress, history, replay, { workspace, feasibilityOnly, historyOnly }); for (const a of workspace.values()) maxCaches = Math.max(maxCaches, a.caches.size)',
    ],
    ['if (!changed) return result', 'if (!changed) return { ...result, maxCaches } as Plan'],
  )
  const syntheticChecked = instrumented(graph).plan('end', [], { start: 'R' }) as Plan & { maxCaches?: number }
  assert.ok(
    (syntheticChecked.maxCaches ?? 0) <= 1,
    `expected bounded analysis.caches, got ${syntheticChecked.maxCaches}`,
  )

  // Verify canonical joins key reuse when equivalent evidence is accumulated in different orders.
  const joinsInstrumented = await variant(
    ['const joins = new Map<string, boolean>()', 'const joins = new Map<string, boolean>(); let joinMisses = 0'],
    ['if (!joins.has(key)) {', 'if (!joins.has(key)) { joinMisses++'],
    [
      "return blank('blocked', blockers)",
      "return { ...blank('blocked', blockers), joinMisses, joinsSize: joins.size } as Plan",
    ],
  )
  const reordered = joinsInstrumented(graph).plan('end', [], { start: 'R' }) as Plan & {
    joinMisses?: number
    joinsSize?: number
  }
  assert.equal(reordered.joinMisses, reordered.joinsSize)
  assert.ok((reordered.joinsSize ?? 99) <= 3, `expected canonical joins reuse, got ${reordered.joinsSize}`)

  const corpusChecked = instrumented(data).plan('apr23_0560', [], { start: 'apr19_0010' }) as Plan & {
    maxCaches?: number
  }
  assert.equal(corpusChecked.status, 'blocked')
  assert.ok((corpusChecked.maxCaches ?? 0) <= 1, `expected bounded analysis.caches, got ${corpusChecked.maxCaches}`)

  const midGame = planner.plan('apr26_0260', [], { start: 'apr23_0010' })
  assert.equal(midGame.status, 'blocked')
  assert.ok(midGame.missing.length > 0 && midGame.missing.every((g) => g.kind === 'history'))
  assert.deepEqual(midGame, planner.resume('apr26_0260', [], { start: 'apr23_0010' }))
})

test('recoveryQuestions filters accepts by full-run feasibility and clears required when empty', () => {
  // M=A reaches resume node R (via M2=C), M=B reaches R (via M2=D).
  // Downstream of R, gate1 accepts M in {A, B}, while gate2 requires M2=D,
  // making M=A reachable to R yet infeasible for reaching end.
  const graph = fixture([
    { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
    { id: 'A', section: 0, pick: ['M1', 'A'], edges: [{ to: 'C' }] },
    { id: 'B', section: 0, pick: ['M1', 'B'], edges: [{ to: 'D' }] },
    { id: 'C', section: 0, pick: ['M2', 'C'], edges: [{ to: 'R' }] },
    { id: 'D', section: 0, pick: ['M2', 'D'], edges: [{ to: 'R' }] },
    {
      id: 'R',
      section: 0,
      edges: [{ to: 'gate', gates: [accepts('M1', 'A', 'B')] }],
    },
    {
      id: 'gate',
      section: 0,
      edges: [{ to: 'end', gates: [accepts('M2', 'D')] }],
    },
    endNode,
  ])
  graph.questions = { M1: ['A', 'B'], M2: ['C', 'D'] }

  const game = createPathPlanner(graph)
  const history = { start: 'R' }
  const plan = game.plan('end', [], history)
  assert.equal(plan.status, 'blocked')

  const questions = game.recoveryQuestions(plan, 'end', [], history)
  assert.deepEqual(questions, uncached(graph).recoveryQuestions(plan, 'end', [], history))
  const m1 = questions.find((q) => q.key === 'M1')
  assert.ok(m1)
  assert.deepEqual(m1.options, ['A', 'B'])
  assert.deepEqual(m1.accepts, ['B'])
  assert.equal(m1.required, true)
  assert.equal(game.plan('end', [], { ...history, current: { M1: 'A' } }).status, 'unavailable')
  assert.notEqual(game.plan('end', [], { ...history, current: { M1: 'B' } }).status, 'unavailable')

  // When a synthetic gate has no feasible accepted answers, accepts is empty and required is false.
  const [empty] = game.recoveryQuestions({ ...plan, missing: [accepts('M1', 'A')] }, 'end', [], history)
  assert.deepEqual(empty.accepts, [])
  assert.equal(empty.required, false)
  assert.deepEqual(
    empty,
    uncached(graph).recoveryQuestions({ ...plan, missing: [accepts('M1', 'A')] }, 'end', [], history)[0],
  )

  // Representative mid-run corpus cases: every accepted answer stays feasible for the target run.
  const corpusCases: [string, string][] = [
    ['fuuko_0850', 'apr20_0210'],
    ['fujibayashi_0660', 'apr18_0670'],
    ['yukine_0590', 'apr18_0670'],
  ]
  for (const [target, start] of corpusCases) {
    const run: RunHistory = { start }
    const midPlan = planner.resume(target, [], run)
    assert.equal(midPlan.status, 'blocked', `${target}@${start}`)
    const qs = planner.recoveryQuestions({ ...midPlan, path: [], choices: [], conditions: [] }, target, [], run)
    assert.ok(qs.length > 0, `${target}@${start}`)
    if (target === 'yukine_0590') {
      const apr18 = qs.find((q) => q.key === 'apr18_0520')
      assert.ok(apr18)
      assert.equal(apr18.required, false)
      assert.deepEqual(apr18.accepts, [null])
    }
    for (const q of qs) {
      if (q.required) assert.ok(q.accepts.length > 0, `${target}@${start}:${q.key}`)
      for (const answer of q.accepts) {
        const next = { ...run, [q.scope]: { ...run[q.scope], [q.key]: answer } }
        assert.notEqual(
          planner.resume(target, [], next).status,
          'unavailable',
          `${target}@${start}:${q.key}=${String(answer)}`,
        )
      }
    }
  }
})

function schoolObservationPlan(school: History) {
  const observed = (key: string, value: string | null) => ({
    kind: 'history' as const,
    school: true,
    key,
    accepts: [value],
  })
  const a = 'nagisa_1250'
  const b = 'nagisa_1280'
  const graph = fixture([
    { id: 'X', section: 0, edges: [] },
    {
      id: 'after',
      section: 1,
      edges: [
        { to: 'seen', gates: [observed(a, a)] },
        { to: 'seen', gates: [observed(b, b)] },
        { to: 'skipped', gates: [observed(a, null), observed(b, null)] },
      ],
    },
    { id: 'seen', section: 1, edges: [{ to: 'end' }] },
    { id: 'skipped', section: 1, edges: [{ to: 'end' }] },
    { ...endNode, section: 1 },
  ])
  return createPathPlanner({ ...graph, transfers: data.transfers }).plan('end', [], { school })
}

test('the last School Life gate cannot select an observation incompatible with the transferred run', () => {
  const plan = schoolObservationPlan({ nagisa_0110: 'nagisa_0120', nagisa_1280: null })
  assert.deepEqual(plan.path, ['after', 'skipped', 'end'])
})

test('a recorded absence excludes one arm without blocking equivalent School Life continuations', () => {
  const plan = schoolObservationPlan({ nagisa_1280: null })
  assert.equal(plan.status, 'reachable')
  assert.deepEqual(plan.missing, [])
})
