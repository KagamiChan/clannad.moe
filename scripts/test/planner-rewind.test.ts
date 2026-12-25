import type { History } from '@clannad/core/planner-transition'
import assert from 'node:assert/strict'
import { test } from 'vitest'
import { createPathPlanner } from '@clannad/core/path-planner'
import { plannerClearKey, setOrbCount } from '@clannad/core/save'
import { data } from './planner-snapshot.ts'
import { planner, unlocked } from './planner-fixture.ts'

test('rewind preserves strict causal predecessors across all sections', () => {
  const nodes = new Map(data.nodes.map((n) => [n.id, n]))
  let lastRetained: History | undefined
  const traced = createPathPlanner(data, 'normal', {
    onRewind({ retained }) {
      lastRetained = retained
    },
  })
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
  const publicSections = data.sections.filter((section) => section.startsWith('public/'))
  const allPublicCovered = () => publicSections.every((section) => covered.has(section))
  let trials = 0,
    substitutions = 0
  for (const { id } of data.targets) {
    const targetSection = planner.sectionOf(id)
    if (allPublicCovered() && covered.has(targetSection)) continue
    const progress = targetSection === 'after-story' ? setOrbCount(unlocked, 8) : [plannerClearKey(20)]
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
        lastRetained = undefined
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
        assert.ok(lastRetained !== undefined)
        for (const [key, value] of Object.entries(upstream)) assert.equal(lastRetained[key], value)
        if (current === single) assert.deepEqual(lastRetained, prefix)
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
