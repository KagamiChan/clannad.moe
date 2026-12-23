# Offline agent baselines

Use these read-only audits to evaluate a checkout in context. CI still owns strict schemas, validator contracts and structural checks in `scripts/web/validate.ts`, Playwright E2E checks for browser interactions and layout, and Lean proofs of game semantics. An audit cannot waive a failed gate.

## Run a suite

1. From the repository root, record `git rev-parse HEAD`, `git status --short`, `node --version` and any comparison revision. Identify local changes included in the audit. Use existing dependencies and local artifacts. Keep probes in memory and reports outside the checkout.
2. Choose one or more specs. Run [editorial and glossary](editorial-and-glossary.md) for copy changes, [node schema and UI](node-schema-and-ui.md) for contract or presentation changes and [search IR](search-ir.md) for retrieval changes. Include related suites when a change crosses surfaces.
3. Execute each numbered check in the selected specs. Record commands, locales and coverage. Investigate count changes against the source data. A historical count alone cannot establish a failure. Never edit data, regenerate tracked files or update snapshots during an audit.
4. Return the report below and repeat `git status --short` to confirm the checkout is unchanged.

## Report

Include revisions, environment, selected specs, inputs and exclusions. Use one row per check and locale where applicable.

| Check | Status | Expected and observed | Evidence | Classification |
| --- | --- | --- | --- | --- |
| Spec and step | PASS / FAIL / BLOCKED | Rule, result and scope | File and line, key or node, command output, story capture or metric delta | Confirmed defect, editorial judgment or evidence gap |

Pass only verified checks. Fail reproducible violations and give the smallest reproduction. Mark missing inputs or unavailable surfaces blocked. List subjective suggestions separately from defects. Cite source coordinates instead of copying game dialogue. After the audit, open scoped follow-up PRs for confirmed issues when authorized. Keep prose regexes and snapshot counts out of CI. Use the [offline search evaluation](search-ir.md) for ranking changes. Do not add new per-query rank expectations to Vitest or CI.
