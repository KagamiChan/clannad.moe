# Offline search IR evaluation

Follow the [suite protocol](README.md). Use this offline baseline for new and ongoing search ranking evaluations. Do not add Vitest assertions that pin individual queries to specific ranks.

## 1. Freeze the comparison

Select local baseline A and candidate B. Record SHAs, corpus and alias revisions, runtime, hardware, filters, trial order and any agreed regression limits before measuring. Use the same corpus for matcher comparisons. If data also changes, identify added or removed targets separately. With only one checkout, report absolute measurements and mark the comparison blocked.

Prepare a versioned UTF-8 query set outside the repository. For each row record a stable query ID, locale (`zh`, `en`, `ja`), raw query, category, intended match mode, user intent and a map of destination IDs to grades. Cover each applicable category per locale and record exclusions.

- Exact titles and choices, editorial aliases from `data/search-aliases.json`, ambiguous names and deliberate misses.
- CJK word boundaries and internal substrings, one-edit typos, width, kana and straight versus curly apostrophe variants.
- Route or date plus topic across fields. Pair OR intent (either term suffices) with AND intent (both required). Include distractors matching only one term.
- Route aliases that should pin a route jump, and matches near the middle or end of a long note that need a useful snippet.

Judge against the guide independently of result order. Use 3 for a direct destination, 2 for a useful alternative, 1 for related context and 0 for irrelevant. Resolve unjudged hits before scoring either run. Freeze the same judgments for both revisions. Use route IDs for jumps, achievement IDs for achievements and section plus node IDs for cards, prefixed by destination type.

## 2. Replay the same queries

Run this read-only probe at each repository root with dependencies present. Export `QUERIES` as the absolute path of a JSON array with `id`, `locale`, `query` and optional `mode` (`"or"` or `"and"`) on each row. Include paired rows for both modes on multiword queries. The probe emits one measured pass. Keep output outside the checkout.

```sh
node --input-type=module <<'JS'
import { readFileSync } from 'node:fs'
import { generateSearchIndexes } from './scripts/web/generate-search.ts'
import { createSearcher, visibleResults } from './packages/web/src/search-match.ts'

const rows = JSON.parse(readFileSync(process.env.QUERIES, 'utf8'))
const destinationIds = hits => hits.map(h => h.kind === 'route' ? 'route:' + h.routeId
  : h.kind === 'achievement' ? 'achievement:' + h.achievementId
  : 'card:' + h.sectionId + '/' + h.nodeId)
const start = performance.now()
const indexes = generateSearchIndexes()
console.log(JSON.stringify({ buildMs: performance.now() - start }))
for (const locale of ['zh', 'en', 'ja']) {
  const inputs = rows.filter(row => row.locale === locale)
  const before = performance.now()
  const search = createSearcher(indexes[locale])
  const prepareMs = performance.now() - before
  const run = (query, mode) => visibleResults(search(query, mode), '', false, false)
  const sample = indexes[locale].docs.find(doc => doc.text.trim())?.text.trim()
  const sentinel = 'zzqxzzqxzz'
  const supportsModes = Boolean(sample)
    && destinationIds(run(sample + ' ' + sentinel, 'or').hits).length > 0
    && destinationIds(run(sample + ' ' + sentinel, 'and').hits).length === 0
  const modes = supportsModes ? 'or-and' : 'legacy-default'
  console.log(JSON.stringify({ locale, prepareMs, modes }))
  const rowMode = row => supportsModes ? (row.mode ?? 'or') : 'legacy-default'
  for (const row of inputs) run(row.query, rowMode(row))
  for (const row of inputs) {
    const mode = rowMode(row)
    const t = performance.now()
    const { total, hits } = run(row.query, mode)
    const ms = performance.now() - t
    console.log(JSON.stringify({ locale, id: row.id, mode, ms, total, ids: destinationIds(hits) }))
  }
}
JS
```

Alternate A and B over five paired trials with identical query order. Measure full index build time separately from per-locale searcher preparation. Pool warmed query times by locale and mode. Check that repeated runs return consistent IDs. Score each query and mode pair once per revision.

The current function returned by `createSearcher(indexes[locale])` accepts `(query, mode)`. MiniSearch uses `Intl.Segmenter` to split the query into words. The default `"or"` matches any word. Pass `"and"` to require every word across the card’s fields. Report the two modes separately. Older query-only searchers accept one argument and silently ignore the mode. The probe confirms mode support with a two-term capability query: a matching card text plus a term absent from the index must return hits in `"or"` and none in `"and"`. Otherwise it labels every row `"legacy-default"`. Report that legacy default as its own column and mark OR/AND comparisons blocked; do not score the same legacy results as both modes. Inspect `hits` in memory for pinned route jumps and snippets containing the matched passage with enough context. Cite destination and field without dumping note text.

## 3. Score and report

Use the visible list (up to 60 results), one-based ranks and positive grades for relevance. Count a destination once, giving duplicates no additional gain. Average query scores within each locale, reported mode and category. Keep a legacy-default revision in its own column, count each repeated query once and mark mode comparisons blocked. Keep known misses in zero-hit and timing statistics only. Report missing judgments separately.

| Metric | Calculation |
| --- | --- |
| MRR | Mean reciprocal rank of the first relevant result, zero if absent. |
| nDCG@5 and nDCG@10 | Sum `(2^grade - 1) / log2(rank + 1)` through each cutoff and divide by the score of the ideal sorted judgments at that cutoff. |
| Recall@1 / @3 / @5 / @10 / @60 | Distinct relevant destinations through the cutoff divided by all known relevant destinations for that query. |
| Zero-hit rate | Fraction of queries with no hits. Also break out intended misses. |
| Build and preparation | Median milliseconds across trials for each stage. |
| Query p50/p95 latency | Sort elapsed milliseconds and take one-based positions `ceil(0.50 × n)` and `ceil(0.95 × n)`. |

Report sample sizes, A, B and B minus A. Higher relevance and lower latency are preferable. Investigate zero-hit changes against intent. Cite the largest losses by query ID, destination, grade and rank change. Fail confirmed contract violations or breaches of agreed limits. Without agreed limits, report tradeoffs for review without inventing a threshold.
