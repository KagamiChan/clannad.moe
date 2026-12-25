#!/usr/bin/env node
// Canonical V2 data validator CLI wrapper.
//
//   node scripts/web/validate.ts [--data DIR]
//
// Exits non-zero with a complete list of failures. Does not touch data.
import path from 'node:path'
import { pathToFileURL } from 'node:url'
import { ZodError } from 'zod'
import { generateGraph } from '../planner/generate-planner.ts'
import { GuideValidationError, loadGuide } from '../planner/guide-loader.ts'
import { validateGuide } from './validate-guide.ts'

function parseDataUrl(argv: string[]): URL | undefined {
  let dataDir: string | undefined
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]
    if (arg === '--data') {
      const value = argv[++i]
      if (!value) throw new Error('Usage: node scripts/web/validate.ts [--data DIR]')
      dataDir = value
      continue
    }
    throw new Error(`Unknown argument: ${arg}`)
  }
  return dataDir ? pathToFileURL(path.resolve(dataDir) + path.sep) : undefined
}

const dataUrl = parseDataUrl(process.argv.slice(2))
let guide: ReturnType<typeof loadGuide>
try {
  guide = loadGuide(dataUrl)
} catch (error) {
  if (error instanceof GuideValidationError || error instanceof ZodError) {
    const detail = error.message.replace(/\s*\n\s*/g, ' ').trim()
    console.error('\n1 validation failure(s):')
    console.error('  - ' + detail)
    process.exit(1)
  }
  throw error
}
const { graph: planner } = generateGraph(guide)
const { errors, stats } = validateGuide(guide, { planner, rootDir: process.cwd() })

if (errors.length) {
  console.error(`\n${errors.length} validation failure(s):`)
  for (const error of errors) console.error('  - ' + error)
  process.exit(1)
}

console.log(
  `OK: ${stats.routes} routes, ${stats.sections} sections, ${stats.totalNodes} nodes, ${stats.totalEdges} edges, ` +
    `${stats.serialCount} Steam choices, ${stats.totalCommentRefs} comment refs ` +
    `(${stats.totalNodeRefs} node, ${stats.totalRouteRefs} route), ${planner.endingSummaries?.length ?? 0} projected ending summaries.`,
)
console.log(
  `Checked ${stats.coverage.conditions} deterministic conditions (${stats.coverage.formulas} formulas), ${stats.coverage.outcomes} outcomes, ` +
    `${stats.coverage.directMenus} historical menu checks, ${stats.coverage.reachableAnswers} reachable answers including skips, ${stats.branches} skip badges.`,
)
