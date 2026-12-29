import assert from 'node:assert/strict'
import { test } from 'vitest'
import { createPathPlanner } from '@clannad/core/path-planner'
import { data } from './planner-snapshot.ts'

// Physical option order at 3428:269, 3501:193, 3503:438, 3504:64,
// 3505:265, 3505:349 and 3507:241. SaveFork checks the Cartesian
// product against VM execution, independently of graph reachability.
const id = (n: number) => 'fujibayashi_' + String(n).padStart(4, '0')
const menus = [200, 240, 280, 320, 360, 400, 510]
const cases = [
  { target: 490, options: [[1], [0, 1], [0, 1], [0], [0, 1, 2], [0]] },
  { target: 660, options: [[0], [0, 1], [0], [1], [0, 1, 2], [0], [0]] },
]
const progress = ['clear:13']
for (const { target, options } of cases) {
  test('VM suffix after every free prefix and rewind for ' + id(target), () => {
    let retained: Record<string, string | null> | undefined
    const player = createPathPlanner(data, 'normal', {
      onRewind: (info) => {
        retained = info.retained
      },
    })
    function visit(i: number, current: Record<string, string>) {
      const start = id(menus[i])
      const choice = (j: number) => id(menus[i] + 10 * (1 + j))
      const expected = options[i].map(choice)
      const plan = player.plan(id(target), progress, { start, current })
      assert.equal(plan.path.at(-1), id(target))
      assert.equal(plan.choices.length, options.length - i)
      for (const [offset, step] of plan.choices.entries()) {
        const menu = menus[i + offset]
        const wins = options[i + offset].map((j) => id(menu + 10 * (1 + j)))
        assert.equal(step.menu, id(menu))
        assert.equal(step.kind === 'free', wins.length > 1)
        assert.deepEqual([step.choice, ...step.free].sort(), wins)
      }
      if (i + 1 === options.length) return
      const next = id(menus[i + 1])
      if (expected.length === 1) {
        const wrong = choice(1 - options[i][0])
        const run = { start: next, current: { ...current, [start]: wrong } }
        assert.equal(player.plan(id(target), progress, run).path.length, 0)
        const edit = player.rewind(id(target), progress, run)
        assert.equal(edit?.key, start)
        assert.deepEqual(retained, current)
        assert.equal(edit.school, false)
        assert.deepEqual(edit.accepts, expected)
        if (target === 660) assert.equal(player.rewind(id(target), [...progress, 'clear:4'], run), undefined)
      }
      for (const answer of expected) visit(i + 1, { ...current, [start]: answer })
    }
    visit(0, {})
  })
}

test('a mastered April 23 panel still offers exactly the two VM exits after a retry', () => {
  // Stop at the real post-panel join, without imposing a later route.
  const target = 'apr23_1061'
  const panel = createPathPlanner({ ...data, targets: [{ id: target, kind: 'event' }] })
  const current = { apr21_0310: 'apr21_0320', apr22_0760: 'apr22_0770' }
  for (const start of ['apr23_1030', 'apr23_1040']) {
    const plan = panel.plan(target, [], { start, current })
    const [step] = plan.choices
    assert.equal(step.menu, 'apr23_1030')
    assert.deepEqual([step.choice, ...step.free].sort(), ['apr23_1050', 'apr23_1060'])
    assert.equal(plan.path.at(-1), target)
  }
})

test('corrupting a pick or its downstream gate exposes a losing VM answer', () => {
  const target = id(490)
  const current = { [id(200)]: id(220), [id(240)]: id(260), [id(280)]: id(300) }
  const badPick = createPathPlanner({
    ...data,
    nodes: data.nodes.map((n) => (n.id === id(340) ? { ...n, pick: [id(320), id(330)] } : n)),
  })
  const badGate = createPathPlanner({
    ...data,
    nodes: data.nodes.map((n) =>
      n.id === id(470) ? { ...n, gates: [{ kind: 'history', key: id(320), accepts: [id(340)] }] } : n,
    ),
  })
  const free = badPick.plan(target, progress, { start: id(320), current }).choices[0].free
  const edit = badGate.rewind(target, progress, { start: id(360), current: { ...current, [id(320)]: id(330) } })
  assert.deepEqual(free, [id(340)])
  assert.deepEqual(edit?.accepts, [id(340)])
})
