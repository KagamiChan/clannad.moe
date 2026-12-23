import fs from 'node:fs'
import { z } from 'zod'
import type { Check } from '../planner/validate-fields.ts'
import { languages as LANGS, type loadGuide } from '../planner/guide-loader.ts'

type Language = (typeof LANGS)[number]
type Guide = ReturnType<typeof loadGuide>
export type ProperTitleGuide = Pick<Guide, 'sections' | 'manual' | 'catalogs' | 'chunkValues'>

const nonEmpty = z.string().min(1)
const matchKind = z.enum(['exact', 'contains'])

const properTitleTargetSchema = z.discriminatedUnion('kind', [
  z
    .object({
      kind: z.literal('nodeText'),
      sectionId: nonEmpty,
      nodeId: nonEmpty,
      match: matchKind,
    })
    .strict(),
  z
    .object({
      kind: z.literal('subgraphLabel'),
      sectionId: nonEmpty,
      boardId: nonEmpty,
      match: matchKind,
    })
    .strict(),
  z
    .object({
      kind: z.literal('commentSelect'),
      sectionId: nonEmpty,
      nodeId: nonEmpty,
      match: matchKind,
    })
    .strict(),
  z
    .object({
      kind: z.literal('manualContent'),
      entryId: nonEmpty,
      match: matchKind,
    })
    .strict(),
])

const siglusSourceSchema = z
  .object({
    scene: z.string().regex(/^seen\d+\.ss$/),
    line: z.number().int().positive(),
    serial: z.string().regex(/^\d{8}$/),
  })
  .strict()

const properTitleEntrySchema = z
  .object({
    id: nonEmpty,
    titles: z
      .object({
        zh: nonEmpty,
        ja: nonEmpty,
        en: nonEmpty,
      })
      .strict(),
    sources: z
      .object({
        siglus: siglusSourceSchema.optional(),
        achievementId: nonEmpty.optional(),
      })
      .strict()
      .refine((source) => Boolean(source.siglus || source.achievementId), 'at least one source is required'),
    targets: z.array(properTitleTargetSchema).min(1),
  })
  .strict()

export const properTitlesSchema = z
  .object({
    schemaVersion: z.literal(1),
    entries: z.array(properTitleEntrySchema).min(1),
  })
  .strict()

export type ProperTitleEntry = z.infer<typeof properTitleEntrySchema>
export type ProperTitlesRegistry = z.infer<typeof properTitlesSchema>

const REGISTRY_URL = new URL('./steam-audit/proper-titles.json', import.meta.url)

export function loadProperTitles(file: string | URL = REGISTRY_URL): ProperTitlesRegistry {
  return properTitlesSchema.parse(JSON.parse(fs.readFileSync(file, 'utf8')))
}

function matchesTitle(actual: string | undefined, expected: string, match: 'exact' | 'contains'): boolean {
  if (typeof actual !== 'string') return false
  return match === 'exact' ? actual === expected : actual.includes(expected)
}

function achievementContainsTitle(achievement: { title: string; description: string }, expected: string): boolean {
  return achievement.title === expected || achievement.description.includes(expected)
}

export function checkProperTitleTargets(guide: ProperTitleGuide, entry: ProperTitleEntry, check: Check): void {
  for (const target of entry.targets) {
    switch (target.kind) {
      case 'nodeText': {
        const section = guide.sections.get(target.sectionId)
        const node = section?.nodes.find((item) => item.id === target.nodeId)
        check(!!node, `proper title ${entry.id}: missing node ${target.sectionId}/${target.nodeId}`)
        if (!node) continue
        for (const lang of LANGS) {
          const actual = guide.chunkValues(lang, 'sections/' + target.sectionId)[node.textId]
          check(
            matchesTitle(actual, entry.titles[lang], target.match),
            `proper title ${entry.id} (${lang}) mismatch at node ${target.sectionId}/${target.nodeId}: expected ${target.match} ${JSON.stringify(entry.titles[lang])}, got ${JSON.stringify(actual)}`,
          )
        }
        break
      }
      case 'subgraphLabel': {
        const section = guide.sections.get(target.sectionId)
        const board = section?.subgraphs.find((item) => item.boardId === target.boardId)
        check(!!board, `proper title ${entry.id}: missing subgraph ${target.sectionId}/${target.boardId}`)
        if (!board) continue
        for (const lang of LANGS) {
          const actual = guide.chunkValues(lang, 'sections/' + target.sectionId)[board.labelId]
          check(
            matchesTitle(actual, entry.titles[lang], target.match),
            `proper title ${entry.id} (${lang}) mismatch at subgraph ${target.sectionId}/${target.boardId}: expected ${target.match} ${JSON.stringify(entry.titles[lang])}, got ${JSON.stringify(actual)}`,
          )
        }
        break
      }
      case 'commentSelect': {
        const section = guide.sections.get(target.sectionId)
        const node = section?.nodes.find((item) => item.id === target.nodeId)
        const selectId = node?.comment?.selectId
        check(!!selectId, `proper title ${entry.id}: missing comment selectId on ${target.sectionId}/${target.nodeId}`)
        if (!selectId) continue
        for (const lang of LANGS) {
          const actual = guide.chunkValues(lang, 'sections/' + target.sectionId)[selectId]
          check(
            matchesTitle(actual, entry.titles[lang], target.match),
            `proper title ${entry.id} (${lang}) mismatch at comment ${target.sectionId}/${target.nodeId}: expected ${target.match} ${JSON.stringify(entry.titles[lang])}, got ${JSON.stringify(actual)}`,
          )
        }
        break
      }
      case 'manualContent': {
        const manualEntry = guide.manual.contents.find((item) => item.id === target.entryId)
        check(!!manualEntry, `proper title ${entry.id}: missing manual entry ${target.entryId}`)
        if (!manualEntry) continue
        for (const lang of LANGS) {
          const actual = guide.chunkValues(lang, 'manual')[manualEntry.labelId]
          check(
            matchesTitle(actual, entry.titles[lang], target.match),
            `proper title ${entry.id} (${lang}) mismatch at manual ${target.entryId}: expected ${target.match} ${JSON.stringify(entry.titles[lang])}, got ${JSON.stringify(actual)}`,
          )
        }
        if (manualEntry.labelE !== undefined) {
          check(
            matchesTitle(manualEntry.labelE, entry.titles.en, target.match),
            `proper title ${entry.id} (en) mismatch at manual ${target.entryId}.labelE: expected ${target.match} ${JSON.stringify(entry.titles.en)}, got ${JSON.stringify(manualEntry.labelE)}`,
          )
        }
        break
      }
    }
  }
}

export function checkProperTitles(
  guide: ProperTitleGuide,
  check: Check,
  registry: ProperTitlesRegistry = loadProperTitles(),
): void {
  const seenIds = new Set<string>()
  for (const entry of registry.entries) {
    check(!seenIds.has(entry.id), `duplicate proper title id ${entry.id}`)
    seenIds.add(entry.id)
    if (entry.sources.achievementId) {
      const { achievementId } = entry.sources
      for (const lang of LANGS) {
        const achievement = guide.catalogs[lang].achievements[achievementId]
        check(!!achievement, `proper title ${entry.id}: missing ${lang} achievement ${achievementId}`)
        if (achievement) {
          check(
            achievementContainsTitle(achievement, entry.titles[lang]),
            `proper title ${entry.id} (${lang}) does not match achievement ${achievementId}`,
          )
        }
      }
    }
    checkProperTitleTargets(guide, entry, check)
  }
}

export interface ProperTitleSourceAudit {
  checked: Record<Language, number>
  gaps: string[]
  differences: string[]
}

export function verifyProperTitleSources(
  guide: ProperTitleGuide,
  readSiglusScript: (scene: string) => string[] | undefined,
  messages: ReadonlyMap<string, { ja: string; zh: string }>,
  registry: ProperTitlesRegistry = loadProperTitles(),
): ProperTitleSourceAudit {
  const checked: Record<Language, number> = { zh: 0, en: 0, ja: 0 }
  const gaps: string[] = []
  const differences: string[] = []

  for (const entry of registry.entries) {
    if (entry.sources.siglus) {
      const { scene, line, serial } = entry.sources.siglus
      const script = readSiglusScript(scene)
      const instruction = script?.[line - 1]?.match(/@mes\((\d+),/)
      const message = instruction?.[1] === serial ? messages.get(serial) : undefined
      for (const lang of ['zh', 'ja'] as const) {
        const id = `${lang} properTitle ${entry.id} ${scene}:${line}/${serial}`
        if (!message?.[lang]) {
          gaps.push(id)
          continue
        }
        checked[lang]++
        if (!message[lang].includes(entry.titles[lang])) differences.push(id)
      }
    }
    if (entry.sources.achievementId) {
      const { achievementId } = entry.sources
      for (const lang of LANGS) {
        const id = `${lang} properTitle ${entry.id} achievement ${achievementId}`
        const achievement = guide.catalogs[lang].achievements[achievementId]
        if (!achievement) {
          gaps.push(id)
          continue
        }
        checked[lang]++
        if (!achievementContainsTitle(achievement, entry.titles[lang])) differences.push(id)
      }
    }
    checkProperTitleTargets(guide, entry, (ok, message) => {
      if (!ok) differences.push(message)
    })
  }

  return { checked, gaps, differences }
}
