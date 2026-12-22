import type { Plan } from '@clannad/core/path-planner'
import assert from 'node:assert/strict'
import { onTestFinished, test } from 'vitest'
import { presentationServer } from '../../packages/web/presentation-test.ts'

test('resolvePlanStatusText covers all six status branches in exact precedence order', async () => {
  const server = await presentationServer()
  onTestFinished(() => server.close())

  const { loadUi, m } = await server.ssrLoadModule('/src/i18n.ts')
  const { resolvePlanStatusText } = await server.ssrLoadModule('/src/companion-panel.tsx')
  await loadUi('en')

  const locale = { locale: 'en' as const }
  const base = {
    status: 'reachable' as Plan['status'],
    effectiveAchieved: false,
    confirming: false,
    decisionCount: 0,
    schoolConflict: false,
    lang: 'en' as const,
  }

  // 1. effectiveAchieved takes precedence over all other states
  for (const status of ['collected', 'reachable', 'conditional', 'blocked', 'unavailable'] as const) {
    assert.equal(
      resolvePlanStatusText({ ...base, status, effectiveAchieved: true, confirming: true, decisionCount: 3 }),
      m.ui_plan_collected({}, locale),
      `effectiveAchieved overrides ${status}`,
    )
  }

  // 2. conditional (zero and non-zero decisions)
  assert.equal(
    resolvePlanStatusText({ ...base, status: 'conditional', decisionCount: 0 }),
    m.ui_plan_conditional_none({}, locale),
  )
  assert.equal(
    resolvePlanStatusText({ ...base, status: 'conditional', decisionCount: 4 }),
    m.ui_plan_conditional({ count: 4 }, locale),
  )

  // 3. unavailable (school conflict vs restart)
  assert.equal(
    resolvePlanStatusText({ ...base, status: 'unavailable', schoolConflict: true, confirming: true }),
    m.ui_plan_school_conflict({}, locale),
  )
  assert.equal(
    resolvePlanStatusText({ ...base, status: 'unavailable', schoolConflict: false, confirming: true }),
    m.ui_plan_restart({}, locale),
  )

  // 4. confirming (blocked with only non-school history gates missing)
  assert.equal(resolvePlanStatusText({ ...base, status: 'blocked', confirming: true }), m.ui_plan_confirm({}, locale))

  // 5. blocked (non-confirming blocked or collected when replay mode disables effectiveAchieved)
  assert.equal(resolvePlanStatusText({ ...base, status: 'blocked', confirming: false }), m.ui_plan_blocked({}, locale))
  assert.equal(
    resolvePlanStatusText({ ...base, status: 'collected', effectiveAchieved: false, confirming: false }),
    m.ui_plan_blocked({}, locale),
  )

  // 6. reachable (zero and non-zero decisions)
  assert.equal(resolvePlanStatusText({ ...base, status: 'reachable', decisionCount: 0 }), m.ui_plan_none({}, locale))
  assert.equal(
    resolvePlanStatusText({ ...base, status: 'reachable', decisionCount: 2 }),
    m.ui_plan_ready({ count: 2 }, locale),
  )
})
