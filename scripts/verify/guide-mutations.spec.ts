import fs from 'node:fs'
import path from 'node:path'
import { afterAll, beforeAll, describe, expect, it } from 'vitest'
import {
  DEFAULT_MUTATIONS_PATH,
  DEFAULT_VERIFY_BIN,
  loadMutationCorpus,
  runMutationSuite,
  summarizeResults,
  type MutationCaseResult,
} from './guide-mutations-engine.ts'

const mutationsPath = process.env.MUTATIONS_MUTATIONS_PATH?.trim() || DEFAULT_MUTATIONS_PATH
const corpus = loadMutationCorpus(mutationsPath)

const rawCaseFilter = process.env.MUTATIONS_CASE_FILTER?.trim() ?? ''
const caseFilter = new Set(
  rawCaseFilter
    .split(',')
    .map((id) => id.trim())
    .filter(Boolean),
)
const selectedCases =
  caseFilter.size > 0 ? corpus.mutations.filter((entry) => caseFilter.has(entry.id)) : corpus.mutations

if (caseFilter.size > 0 && selectedCases.length === 0) {
  throw new Error(`No mutation cases matched MUTATIONS_CASE_FILTER: ${[...caseFilter].join(', ')}`)
}

describe('guide mutations', () => {
  let results: MutationCaseResult[] = []
  let resultsById = new Map<string, MutationCaseResult>()

  beforeAll(async () => {
    const corpusPath = process.env.MUTATIONS_CORPUS_PATH?.trim()
    if (!corpusPath) {
      throw new Error('Missing required environment variable: MUTATIONS_CORPUS_PATH')
    }
    const verifyBin = process.env.MUTATIONS_VERIFY_BIN?.trim() || DEFAULT_VERIFY_BIN
    if (!fs.existsSync(corpusPath)) {
      throw new Error(`Missing corpus file: ${corpusPath}`)
    }
    if (!fs.existsSync(verifyBin)) {
      throw new Error(`Missing clannad-verify binary: ${verifyBin}`)
    }

    results = await runMutationSuite(selectedCases, { corpusPath, verifyBin })
    resultsById = new Map(results.map((result) => [result.id, result]))
  })

  afterAll(() => {
    const jsonOutput = process.env.MUTATIONS_JSON_OUTPUT?.trim()
    if (!jsonOutput || results.length === 0) return
    const summary = summarizeResults(results)
    fs.mkdirSync(path.dirname(path.resolve(jsonOutput)), { recursive: true })
    fs.writeFileSync(jsonOutput, JSON.stringify(summary, null, 2) + '\n')
  })

  for (const entry of selectedCases) {
    it(`${entry.id} (${entry.family})`, () => {
      const result = resultsById.get(entry.id)
      expect(result, `Missing mutation result for ${entry.id}`).toBeDefined()
      const actualResult = result!

      const expectedActual = entry.expected === 'rejected' ? 'rejected' : 'passed'
      const expectedStage = entry.expected === 'rejected' ? (entry.expectedStage ?? actualResult.stage) : null

      expect(
        {
          id: actualResult.id,
          actual: actualResult.actual,
          stage: actualResult.stage,
          matchedExpectation: actualResult.matchedExpectation,
        },
        actualResult.diagnostic ??
          `Expected ${entry.id} to be ${entry.expected} (${expectedStage ?? 'no failure stage'})`,
      ).toEqual({
        id: entry.id,
        actual: expectedActual,
        stage: expectedStage,
        matchedExpectation: true,
      })
    })
  }
})
