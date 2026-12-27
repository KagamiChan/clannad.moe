import assert from 'node:assert/strict'
import { test } from 'vitest'
import { createPathPlanner } from '@clannad/core/path-planner'
import { forward, initialState, type History, type Value } from '@clannad/core/planner-transition'
import type { Gate, PlannerNode } from '@clannad/core/planner-types'
import { historyDiagram } from '../planner/history-diagram.ts'
import { fixture } from './planner-fixture.ts'
import { data } from './planner-snapshot.ts'

const step = forward(new Set(), (g, s) => (g.school ? s.school : s.current)[g.key])
const answer = (key: string, ...accepts: Value[]): Gate => ({ kind: 'history', key, accepts })
const clear = (flag: number, matches = true): Gate => ({ kind: 'clear', flag, matches })
const end: PlannerNode = { id: 'end', section: 0, edges: [] }

test('resume assumptions intersect per bank and never turn an explicit skip into an unknown', () => {
  for (const mode of ['strict', 'history', 'all'] as const) {
    for (const current of [{}, { X: null }, { X: 'A' }, { X: 'B' }] as History[]) {
      const s = initialState(0, 0n, current, { X: 'B' })
      const missing: Gate[] = []
      const next = step.permits(
        [answer('X', null, 'A'), { kind: 'history', school: true, key: 'X', accepts: ['B'] }],
        s,
        missing,
        mode,
      )
      assert.equal(!!next, current.X === undefined ? mode !== 'strict' : current.X !== 'B')
      if (!next) continue
      assert.equal(missing.length, Number(current.X === undefined))
      for (const value of [null, 'A', 'B']) {
        assert.equal(
          !!step.permits([answer('X', value)], next, [], mode),
          value !== 'B' && (current.X === undefined || current.X === value),
        )
      }
    }
    const state = step.permits([clear(2)], initialState(1, 0n), [], mode)
    assert.equal(!!state, mode === 'all')
    if (state) assert.equal(step.permits([clear(2, false)], state, [], mode), undefined)
  }
})

test('relaxing immutable event requirements cannot authorize contradictory suffixes', () => {
  const event = (matches: boolean): Gate => ({
    kind: 'progress',
    requirement: { kind: 'event', key: 'Master' },
    matches,
  })
  for (const positive of [true, false]) {
    const missing: Gate[] = []
    const s = step.permits([event(positive)], initialState(0, 0n), missing, 'all')!
    assert.ok(s)
    assert.equal(step.permits([event(!positive)], s, [], 'all'), undefined)
    assert.ok(step.permits([event(positive)], s, missing, 'all'))
    assert.equal(missing.length, Number(positive))
  }
  // The first prefix contradicts the suffix. Caching its failure at
  // the join must not hide the second, consistent prefix.
  for (const detour of [false, true]) {
    const graph = fixture([
      {
        id: 'X',
        section: 0,
        edges: [{ to: 'A', gates: [event(true)] }, ...(detour ? [{ to: 'B', gates: [event(false)] }] : [])],
      },
      { id: 'A', section: 0, edges: [{ to: 'join' }] },
      { id: 'B', section: 0, edges: [{ to: 'join' }] },
      { id: 'join', section: 0, edges: [{ to: 'end', gates: [event(false), clear(1)] }] },
      end,
    ])
    const plan = createPathPlanner(graph).plan('end', [])
    assert.equal(plan.status, detour ? 'blocked' : 'unavailable')
    assert.deepEqual(plan.missing, detour ? [clear(1)] : [])
  }
})

test('reduced replies rejoin with the first choice and wish spends consume exactly once', () => {
  const nodes = new Map(data.nodes.map((n) => [n.id, n]))
  for (const [menu, choice, join] of [
    ['apr18_0420', 'apr18_0430', 'apr18_0460'],
    ['apr18_0420', 'apr18_0450', 'apr18_0460'],
    ['gunfight_0180', 'gunfight_0200', 'gunfight_0220'],
    ['gunfight_0180', 'gunfight_0210', 'gunfight_0220'],
  ]) {
    const n = nodes.get(choice)!
    assert.ok(n.returnsToReducedMenu)
    assert.deepEqual(n.edges, [{ to: join }])
    const first = step.enter(n, initialState(3, 0n), [], 'strict')!
    assert.deepEqual(step.enter(nodes.get(join)!, first, [], 'strict')?.current, { [menu]: choice })
  }
  for (const id of ['nagisa_1330', 'nagisa_1360']) {
    const n = nodes.get(id)!
    for (let orbs = 0; orbs <= 13; orbs++) {
      const after = step.enter(n, initialState(orbs, 4n), [], 'strict')
      if (!orbs) assert.equal(after, undefined)
      else {
        assert.equal(after?.orbs, orbs - 1)
        assert.equal(after.clears, 4n + (1n << 32n))
        assert.equal(step.enter(n, after, [], 'strict'), undefined)
      }
    }
    const relaxed = step.enter(n, initialState(0, 4n), [], 'all')!
    assert.deepEqual(relaxed.orbOptions, [-1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])
  }
})

test('a first award clamps the balance and repeated visits never shift it again', () => {
  for (const orbs of [-1, 1]) {
    const n = { ...end, award: { flag: 1, orbs } }
    const expected =
      orbs === 1 ? [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 13] : [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
    for (const [start, balance] of expected.entries()) {
      const after = step.enter(n, initialState(start, 0n), [], 'all')!
      assert.equal(after.orbs, balance)
      assert.deepEqual(after.orbOptions, expected)
      assert.deepEqual(step.enter(n, after, [], 'all'), after)
    }
  }
})

test('single-bank diagrams separate school and current uses across roots only', () => {
  const d = historyDiagram(data)
  const saved = new Set<string>()
  const current = new Set<string>()
  for (const n of data.nodes) {
    for (const g of [...(n.gates ?? []), ...n.edges.flatMap((e) => e.gates ?? [])]) {
      if (g.kind === 'history') (g.school ? saved : current).add(g.key)
    }
  }
  const dual = [...saved].filter((k) => current.has(k)).sort()
  assert.deepEqual(dual, ['apr20_0210', 'apr23_1100', 'nagisa_0110', 'nagisa_0520', 'nagisa_0930'])
  for (const key of dual) {
    const school: Gate = { kind: 'history', key, school: true, accepts: [d.domains.get(key)![1]] }
    const now = answer(key, null)
    assert.ok(d.guards([school]) && d.guards([now]))
    assert.throws(() => d.guards([school, now]), /Mixed history banks/)
  }
  const savedX: Gate = { kind: 'history', school: true, key: 'X', accepts: ['A'] }
  const root: PlannerNode = { id: 'X', section: 0, menu: true, gates: [savedX], edges: [{ to: 'end' }] }
  for (const exit of [
    { ...end, gates: [answer('X', 'B')] },
    { ...end, pick: ['X', 'B'] as [string, string] },
  ]) {
    assert.throws(() => historyDiagram(fixture([root, exit])), /Mixed history banks for X/)
  }
})

type ExitState = { id: string; key: string; children: string[]; member: boolean }

function certifyWinningSet(states: ExitState[]) {
  const wins = new Set(states.filter((s) => s.member).map((s) => s.key))
  const rank = new Map<string, number>()
  for (const s of states) {
    if (s.id === 'end' || s.children.some((k) => wins.has(k)))
      assert.ok(s.member, `missing predecessor or goal: ${s.key}`)
    if (s.id === 'end') rank.set(s.key, 0)
  }
  // Assign simultaneous layers from actual exits, never from a cycle.
  for (let depth = 1; ; depth++) {
    const layer = states.filter((s) => !rank.has(s.key) && s.children.some((k) => rank.has(k)))
    if (!layer.length) break
    for (const s of layer) rank.set(s.key, depth)
  }
  for (const s of states) {
    if (!s.member || s.id === 'end') continue
    const r = rank.get(s.key)
    assert.ok(
      r !== undefined && s.children.some((k) => wins.has(k) && (rank.get(k) ?? Infinity) < r),
      `no finite exit: ${s.key}`,
    )
  }
}

test('winning certificates reject a missing predecessor and a self-supporting cycle', () => {
  const goal = { id: 'end', key: 'end', children: [], member: true }
  const loop = { id: 'X', key: 'X', children: ['X'], member: true }
  const d = historyDiagram(fixture([{ id: 'X', section: 0, edges: [{ to: 'X' }] }, end]))
  assert.equal(d.backward('end', 1).get('X') ?? 0, 0)
  assert.throws(() => certifyWinningSet([goal, loop]), /no finite exit/)
  assert.throws(() => certifyWinningSet([goal, { ...loop, children: ['end'], member: false }]), /missing predecessor/)
})

test('backward sets equal finite-exit reachability at every node of a retry loop', () => {
  for (const minimum of [0, 1, 4, 13]) {
    const graph = fixture([
      { id: 'X', section: 0, menu: true, edges: [{ to: 'A' }, { to: 'B' }] },
      { id: 'A', section: 0, pick: ['X', 'A'], award: { flag: 1, orbs: 1 }, edges: [{ to: 'join' }] },
      { id: 'B', section: 0, pick: ['X', 'B'], edges: [{ to: 'join' }] },
      {
        id: 'join',
        section: 0,
        edges: [
          { to: 'X' },
          {
            to: 'end',
            gates: [
              answer('X', 'B'),
              clear(1),
              { kind: 'progress', matches: true, requirement: { kind: 'orbs', minimum } },
            ],
          },
        ],
      },
      end,
    ])
    const diagram = historyDiagram(graph)
    const wins = diagram.backward('end', 1)
    // Independent concrete successors. A earns once, B exits only after the clear.
    const key = (id: string, x: Value, owned: boolean, n: number) => JSON.stringify([id, x, owned, n])
    const states = []
    for (const { id } of graph.nodes)
      for (const x of [null, 'A', 'B'])
        for (const owned of [false, true])
          for (let n = 0; n <= 13; n++) {
            const next = (to: string) => key(to, x, owned, n)
            const children =
              id === 'X'
                ? [next('A'), next('B')]
                : id === 'A'
                  ? [key('join', 'A', true, Math.min(13, n + Number(!owned)))]
                  : id === 'B'
                    ? [key('join', 'B', owned, n)]
                    : id === 'join'
                      ? [next('X'), ...(x === 'B' && owned && n >= minimum ? [next('end')] : [])]
                      : []
            const member = diagram.contains(wins.get(id) ?? 0, (k) =>
              k === 'X' ? x : k === 'clear:1' ? (owned ? 'yes' : null) : String(n),
            )
            states.push({ id, key: next(id), children, member })
          }
    certifyWinningSet(states)
  }
})

test('pruned and exhaustive joins preserve each objective and its minimum number of missing flags', () => {
  // Distinct branch histories reach a shared suffix. Compute the costs from
  // the two explicit sets of prerequisites, independently of either solver.
  for (const reverse of [false, true]) {
    const graph = fixture([
      { id: 'X', section: 0, menu: true, edges: (reverse ? ['B', 'A'] : ['A', 'B']).map((to) => ({ to })) },
      { id: 'A', section: 0, pick: ['X', 'A'], gates: [clear(1), clear(2)], edges: [{ to: 'join' }] },
      { id: 'B', section: 0, pick: ['X', 'B'], gates: [clear(3)], edges: [{ to: 'join' }] },
      {
        id: 'join',
        section: 0,
        edges: [
          { to: 'end', gates: [answer('X', 'A'), clear(4)] },
          { to: 'end', gates: [answer('X', 'B'), clear(2)] },
          { to: 'other', gates: [answer('X', 'A'), clear(3)] },
        ],
      },
      end,
      { ...end, id: 'other' },
    ])
    graph.clears = { 1: 'a', 2: 'b', 3: 'c', 4: 'd' }
    graph.targets.push({ id: 'other', kind: 'ending' })
    for (const hooks of [{}, { disablePruning: true, disableMemo: true, disableWitnessCache: true }]) {
      const planner = createPathPlanner(graph, 'normal', hooks)
      for (let mask = 0; mask < 16; mask++) {
        const owned = [1, 2, 3, 4].filter((i) => mask & (1 << (i - 1)))
        for (const target of ['end', 'other']) {
          const alternatives =
            target === 'end'
              ? [
                  [1, 2, 4],
                  [2, 3],
                ]
              : [[1, 2, 3]]
          const costs = alternatives.map((a) => a.filter((i) => !owned.includes(i)))
          const best = Math.min(...costs.map((a) => a.length))
          const plan = planner.plan(
            target,
            owned.map((i) => 'clear:' + i),
          )
          assert.equal(plan.status, best ? 'blocked' : 'reachable')
          assert.equal(plan.missing.length, best)
          assert.ok(
            costs.some(
              (a) =>
                a.length === best &&
                a.every((i) => plan.missing.some((g) => g.kind === 'clear' && g.flag === i && g.matches)),
            ),
          )
          if (!best) {
            const pick = plan.path[1]
            assert.ok(['A', 'B'].includes(pick) && costs[pick === 'A' ? 0 : 1]?.length === 0)
            assert.deepEqual(plan.path, ['X', pick, 'join', target])
          } else assert.deepEqual(plan.path, [])
        }
      }
    }
  }
})

test('rewind keeps the longest prefix extendible to a winning tape', () => {
  const questions = { X: ['A', 'B'], Y: ['C', 'D'], Z: ['E', 'F'] }
  const menus = Object.keys(questions)
  const nodes: PlannerNode[] = []
  for (const [i, [id, choices]] of Object.entries(questions).entries()) {
    nodes.push({ id, section: 0, menu: true, edges: choices.map((to) => ({ to })) })
    for (const choice of choices)
      nodes.push({ id: choice, section: 0, pick: [id, choice], edges: [{ to: menus[i + 1] ?? 'start' }] })
  }
  const winning = ['ACE', 'BDF', 'BCE']
  const gates = (tape: string) => menus.map((key, i) => answer(key, tape[i]))
  const graph = fixture([
    ...nodes,
    { id: 'start', section: 0, edges: winning.map((t) => ({ to: 'end', gates: gates(t) })) },
    end,
  ])
  graph.questions = questions
  for (const x of questions.X)
    for (const y of questions.Y)
      for (const z of questions.Z) {
        const tape = x + y + z
        if (winning.includes(tape)) continue
        let retained
        const planner = createPathPlanner(graph, 'normal', {
          onRewind: (info) => {
            retained = info.retained
          },
        })
        const conflict = planner.rewind('end', [], { start: 'start', current: { X: x, Y: y, Z: z } })
        assert.ok(conflict)
        const n = menus.indexOf(conflict.key)
        assert.ok(n >= 0)
        const compatible = winning.filter((t) => t.startsWith(tape.slice(0, n)))
        assert.ok(compatible.length)
        assert.deepEqual(retained, Object.fromEntries(menus.slice(0, n).map((k, i) => [k, tape[i]])))
        assert.deepEqual(new Set(conflict.accepts), new Set(compatible.map((t) => t[n])))
        for (let i = n + 1; i <= 3; i++) assert.ok(!winning.some((t) => t.startsWith(tape.slice(0, i))))
      }
})

test('resume evidence constrains the old answer, while outgoing gates read the new frame', () => {
  const card: PlannerNode = {
    ...end,
    pick: ['X', 'B'],
    seen: true,
    gates: [answer('X', null, 'A'), answer('X', 'A', 'B')],
  }
  const saved: Gate = { kind: 'history', school: true, key: 'X', accepts: [null] }
  for (const mode of ['strict', 'history', 'all'] as const) {
    for (const current of [{}, { X: null }, { X: 'A' }, { X: 'B' }] as History[]) {
      const before = initialState(4, 8n, current, { X: null })
      const missing: Gate[] = []
      const after = step.enter(card, before, missing, mode)
      const unknown = current.X === undefined
      assert.equal(!!after, unknown ? mode !== 'strict' : current.X === 'A')
      if (!after) continue
      assert.deepEqual(missing, unknown ? [answer('X', null, 'A'), answer('X', 'A')] : [])
      assert.deepEqual(after.current, { X: 'B', end: 'end' })
      assert.deepEqual(after.school, { X: null })
      const gates: Gate[] = [saved, answer('X', 'B'), answer('end', 'end')]
      assert.deepEqual(step.leave({ to: 'next', gates }, after, [], mode), after)
      assert.equal(step.leave({ to: 'next', gates: [answer('X', 'A')] }, after, [], mode), undefined)
    }
  }
})

test('wish eligibility precedes subtraction and a checked spend cannot be relaxed twice', () => {
  const wish = data.nodes.find((n) => n.id === 'nagisa_1330')!
  const spent = 1n << 32n
  for (const mode of ['strict', 'history', 'all'] as const) {
    const gain = { ...end, award: { flag: 2, orbs: 1 } }
    const once = step.enter(gain, initialState(0, 8n), [], mode)!
    assert.equal(once.orbs, 1)
    assert.equal(once.clears, 12n)
    assert.deepEqual(step.enter(gain, once, [], mode), once)
    for (const flags of [0n, 4n, spent, spent | 4n]) {
      for (const balance of [0, 1, 13]) {
        const missing: Gate[] = []
        const before = initialState(balance, flags | 8n)
        const after = step.enter(wish, before, missing, mode)
        // PlannerDispatch.light: G2 set, G32 unset, G0 positive.
        assert.equal(!!after, mode === 'all' || (flags === 4n && balance > 0))
        if (!after) continue
        assert.equal(after.clears, spent | 4n | 8n)
        assert.deepEqual(missing, [...(flags & 4n ? [] : [clear(2)]), ...(flags & spent ? [clear(32, false)] : [])])
        if (mode === 'all') {
          // Zero is excluded, even though a bare decrement clamps zero to zero.
          assert.deepEqual(after.orbOptions, [-1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])
        } else assert.equal(after.orbs, balance - 1)
        assert.equal(step.enter(wish, after, [], mode), undefined)
      }
    }
  }
})
