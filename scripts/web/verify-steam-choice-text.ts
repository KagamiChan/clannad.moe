#!/usr/bin/env node
// Compare guidebook prompts, choice labels and quoted choices with the Steam build.
//
//   node scripts/web/verify-steam-choice-text.ts <local Steam audit directory>
//
// The directory must contain the extracted English scripts (`english/`),
// Siglus sources (`siglus/output_*/`) and message tables (`tables/`) for build 6751983.
// Extraction details are in
// docs/steam-script-audit.md. Exits non-zero when a label, chart card, node
// index entry, search entry or linked quotation differs from the game text,
// or when a source comparison is missing.
import { boundMenus } from '@clannad/core/menu-table'
import { loadGuide } from '../planner/guide-loader.ts'
import { generateSearchIndexes } from './generate-search.ts'
import { generateGraph } from '../planner/generate-planner.ts'
import { localizedNodeIndexes } from '../planner/guide-index.ts'
import fs from 'node:fs'
import path from 'node:path'

type Language = 'zh' | 'ja' | 'en'
type ChoiceSite = [scene: string, menuLine: number, index: number]
type DynamicChoice = [serial: string, definitionLine: number | null]
type DynamicSite = [menuLine: number, englishMenuLine: number, choices: DynamicChoice[]]

interface EnglishSites {
  promptLines: Record<string, [line: number, kidoku?: number]>
  literal: Record<string, ChoiceSite>
  dynamic: Record<string, DynamicSite>
}

interface MenuChoice {
  nodeId?: string | null
  serial: string
  index: number
  textId?: string
}

interface CommentSelectRef {
  kind: 'node' | 'route'
  sectionId?: string
  nodeId?: string
  routeId?: string
}

interface CommentChoice {
  style: string
  choiceRef?: { sectionId: string; nodeId: string }
}

interface SectionNode {
  id: string
  textId: string
  choiceRef?: { sectionId: string; nodeId: string }
  comment?: {
    selectRefs?: CommentSelectRef[]
    optionGroups?: { choices: CommentChoice[] }[]
  }
}

interface Section {
  sectionId: string
  nodes: SectionNode[]
}

const [depot] = process.argv.slice(2)
if (!depot) {
  console.error('Usage: node scripts/web/verify-steam-choice-text.ts <local Steam audit directory>')
  process.exit(2)
}

const readJson = <T>(file: string | URL): T => JSON.parse(fs.readFileSync(file, 'utf8')) as T
const readLines = (file: string): string[] =>
  fs
    .readFileSync(file, 'utf8')
    .replace(/^\uFEFF/, '')
    .split(/\r?\n/)

const {
  literal: englishSites,
  dynamic: dynamicSites,
  promptLines,
} = readJson<EnglishSites>(new URL('./steam-audit/english-choice-sites.json', import.meta.url))
const englishScripts = new Map<string, string[]>()

function englishScript(scene: string): string[] {
  if (!englishScripts.has(scene)) {
    englishScripts.set(scene, readLines(path.join(depot, 'english', `SEEN${scene}.org`)))
  }
  return englishScripts.get(scene)!
}

function englishLine(scene: string, number: number): string | undefined {
  return englishScript(scene)[number - 1]
}

const quoted = /'((?:\\.|[^'\\])*)'/g
const strings = (line: string | undefined): string[] =>
  [...(line ?? '').matchAll(quoted)].map((match) => match[1].replace(/\\(['\\])/g, '$1'))

function englishChoice(
  scene: string,
  menuLine: number,
  { serial, index }: Pick<MenuChoice, 'serial' | 'index'>,
): string | undefined {
  const dynamic = dynamicSites[scene]
  if (dynamic?.[0] === menuLine) {
    const [, englishMenuLine, choices] = dynamic
    const [choiceSerial, definitionLine] = choices[index] ?? []
    if (choiceSerial !== serial) return undefined
    const menu = englishLine(scene, englishMenuLine)
    if (!/^\s*select_s\(/.test(menu ?? '')) return undefined
    const label = strings(menu)[index]
    if (definitionLine == null) return label
    const variable = label?.match(/^\\s\{(strS\[\d+\])\}$/)?.[1]
    const definition = englishLine('9070', definitionLine)
    if (variable && definition?.trimStart().startsWith(`${variable} = `)) return strings(definition)[0]
    return undefined
  }
  const site = englishSites[serial]
  if (site?.[0] !== scene) return undefined
  const [, englishMenuLine, englishIndex] = site
  const menu = englishLine(scene, englishMenuLine)
  if (/^\s*select\(/.test(menu ?? '')) return strings(menu)[englishIndex]
  return undefined
}

const messages = new Map<string, { ja: string; zh: string }>()
const tables = path.join(depot, 'tables')
for (const file of fs.readdirSync(tables).filter((name) => /^text\d+\.dbs\.csv$/i.test(name))) {
  for (const line of readLines(path.join(tables, file))) {
    if (!/^\d+,/.test(line)) continue
    const cells = [...line.matchAll(/(?:^|,)(?:"((?:[^"]|"")*)"|([^,]*))/g)].map(
      (match) => match[1]?.replace(/""/g, '"') ?? match[2],
    )
    const serial = cells[4]?.trim()
    if (cells.length !== 5 || !serial || !/^\d{1,8}$/.test(serial) || !(cells[2] || cells[3])) continue
    messages.set(serial.padStart(8, '0'), { ja: cells[2] ?? '', zh: cells[3] ?? '' })
  }
}

// Guide cards discard padding and use ordinary spaces for game line breaks.
const normalize = (value: string | undefined): string | undefined => value?.replace(/\s+/g, ' ').trim()
const languages: Language[] = ['zh', 'ja', 'en']
const checked: Record<Language, number> = { zh: 0, ja: 0, en: 0 }
const gaps: string[] = []
const differences: string[] = []
const choicesByNode: Record<Language, Map<string, Set<string>>> = {
  zh: new Map(),
  ja: new Map(),
  en: new Map(),
}
const guide = loadGuide()
const nodeIndexes = localizedNodeIndexes(guide, generateGraph(guide).graph.endingSummaries)
const menus = boundMenus(guide.menuTable)
const catalog = Object.fromEntries(languages.map((lang) => [lang, guide.chunkValues(lang, 'menus')])) as Record<
  Language,
  Record<string, string>
>

// RealLive and Siglus usually share source line numbers. Resolve the English
// kidoku (read marker) independently of the localized wording and menu label.
function englishPrompt(scene: string, line: number): string | undefined {
  const [sourceLine, kidoku] = promptLines[scene + ':' + line] ?? [line]
  const script = englishScript(scene)
  const matches: string[] = []
  for (const [i, marker] of script.entries()) {
    const hit = marker.match(/^\s*\{- kidoku (\d+) line (\d+) -\}\s*$/)
    if (!hit || Number(hit[2]) !== sourceLine || (kidoku !== undefined && Number(hit[1]) !== kidoku)) continue
    const [text] = strings(script[i + 1])
    if (text)
      matches.push(
        text
          .replace(/^\\\{(?:\\m\{.\}|[^}])*\}/, '')
          .replaceAll('\\m{A}', 'Okazaki')
          .replaceAll('\\m{B}', 'Tomoya')
          .trim(),
      )
  }
  return matches.length === 1 ? matches[0] : undefined
}

const promptCounts = { zh: 0, ja: 0, en: 0 }
const siglus = path.join(depot, 'siglus')
const directories = fs.readdirSync(siglus).filter((name) => name.startsWith('output_'))
if (directories.length !== 1) throw new Error('Expected one Siglus output directory')
const [directory] = directories
const scripts = new Map<string, string[]>()
const { menus: physical, bindings } = guide.menuTable
for (const item of [
  ...Object.values(physical),
  ...bindings,
  ...Object.values(guide.menuTable.alternatePrompts)
    .flat()
    .filter((alt) => 'promptId' in alt),
  ...Object.values(physical).flatMap((menu) => menu.variants ?? []),
]) {
  const { promptId, promptSource } = item
  if (!promptId || !promptSource) continue
  const { scene, line, serial, trailingSilence } = promptSource
  if (trailingSilence) {
    const silence = messages.get(trailingSilence)
    if (!silence) gaps.push(promptId + ' silence ' + trailingSilence)
    else if (![silence.zh, silence.ja].every((text) => /^(?:「…+」|（…+）)$/.test(text))) {
      differences.push(promptId + ' unexpected dialogue at ' + trailingSilence)
    }
  }
  if (!scripts.has(scene)) scripts.set(scene, readLines(path.join(siglus, directory, scene)))
  const instruction = scripts.get(scene)?.[line - 1]?.match(/@mes\((\d+),/)
  const message = instruction?.[1] === serial ? messages.get(serial) : undefined
  const expected = { zh: message?.zh, ja: message?.ja, en: englishPrompt(scene.slice(4, -3), line) }
  for (const lang of languages) {
    const id = lang + ' ' + promptId + ' ' + scene + ':' + line + '/' + serial
    if (!expected[lang]) {
      gaps.push(id)
      continue
    }
    promptCounts[lang]++
    if (catalog[lang][promptId] !== expected[lang]) differences.push(id)
  }
}

function choiceLabels(scene: string, menuLine: number, choice: MenuChoice) {
  const message = messages.get(choice.serial)
  return { ja: message?.ja, zh: message?.zh, en: englishChoice(scene, menuLine, choice) }
}

for (const menu of menus) {
  const scene = menu.scene.match(/^seen(\d+)\.ss$/i)?.[1]
  if (!scene) continue
  // A second physical menu uses fresh message serials. Compare the actual
  // answers in both scripts without giving the hidden menu any guide cards.
  for (const picked of menu.choices) {
    if (!picked.nodeId || menu.role !== 'live-choice') continue
    const key = guide.nodeIndex.get(picked.nodeId)?.node.returnsToReducedMenu
    if (!key) continue
    const reduced = physical[key]
    const remaining = menu.choices.filter((c) => c.index !== picked.index)
    if (reduced.scene !== menu.scene || reduced.choices.length !== remaining.length) {
      differences.push(`reduced menu ${key} after ${picked.nodeId}`)
      continue
    }
    for (const choice of reduced.choices) {
      const original = choiceLabels(scene, menu.menuLine, remaining[choice.index])
      const actual = choiceLabels(scene, reduced.menuLine, choice)
      for (const lang of languages) {
        const id = `${lang} reduced menu ${key}/${choice.index} after ${picked.nodeId}`
        if (!normalize(actual[lang]) || !normalize(original[lang])) gaps.push(id)
        else if (normalize(actual[lang]) !== normalize(original[lang])) differences.push(id)
      }
    }
  }
  const choices: MenuChoice[] = [...menu.choices, ...(menu.variants ?? []).flatMap((variant) => variant.choices)]
  for (const choice of choices) {
    const expected = choiceLabels(scene, menu.menuLine, choice)
    for (const lang of languages) {
      const id = `${lang} ${choice.textId ?? choice.nodeId ?? choice.serial}`
      if (!normalize(expected[lang])) {
        gaps.push(id)
        continue
      }
      checked[lang]++
      // An occurrence-specific label wins only where its locale key exists;
      // otherwise the ordinary graph choice reads the canonical node index.
      const label =
        choice.textId && catalog[lang][choice.textId] !== undefined
          ? catalog[lang][choice.textId]
          : choice.nodeId
            ? nodeIndexes[lang][choice.nodeId]?.text
            : catalog[lang][choice.textId ?? '']
      if (normalize(label) !== normalize(expected[lang])) differences.push(id)
      if (choice.nodeId) {
        const labels = choicesByNode[lang].get(choice.nodeId) ?? new Set<string>()
        labels.add(normalize(expected[lang])!)
        choicesByNode[lang].set(choice.nodeId, labels)
      }
    }
  }
}

// P52 shows one practice prompt for two branch-specific script occurrences.
const sharedPracticeChecked: Record<Language, number> = { zh: 0, ja: 0, en: 0 }
for (const [index, [first, second]] of [
  ['18081970', '18082250'],
  ['18081980', '18082260'],
].entries()) {
  const firstMessage = messages.get(first)
  const secondMessage = messages.get(second)
  const firstLabel: Record<Language, string | undefined> = {
    ja: firstMessage?.ja,
    zh: firstMessage?.zh,
    en: englishChoice('6428', 4457, { serial: first, index }),
  }
  const secondLabel: Record<Language, string | undefined> = {
    ja: secondMessage?.ja,
    zh: secondMessage?.zh,
    en: englishChoice('6428', 4542, { serial: second, index }),
  }
  for (const lang of languages) {
    const id = `${lang} shared practice choice ${first}/${second}`
    const firstText = normalize(firstLabel[lang])
    const secondText = normalize(secondLabel[lang])
    if (!firstText || !secondText) {
      gaps.push(id)
      continue
    }
    sharedPracticeChecked[lang]++
    if (firstText !== secondText) differences.push(id)
  }
}

const chartChecked: Record<Language, number> = { zh: 0, ja: 0, en: 0 }
const choiceRefChecked: Record<Language, number> = { zh: 0, ja: 0, en: 0 }
const selectRefsChecked: Record<Language, number> = { zh: 0, ja: 0, en: 0 }
const optionChipsChecked: Record<Language, number> = { zh: 0, ja: 0, en: 0 }
const sections: Section[] = [...guide.sections.values()]
const sectionsById = new Map(sections.map((section) => [section.sectionId, section]))
const nodesById = new Map<string, { sectionId: string; node: SectionNode }>()
const choiceRefNodes: Array<{ sectionId: string; node: SectionNode }> = []
for (const section of sections) {
  for (const node of section.nodes) {
    nodesById.set(node.id, { sectionId: section.sectionId, node })
    if (node.choiceRef) choiceRefNodes.push({ sectionId: section.sectionId, node })
  }
}
const searchIndexes = generateSearchIndexes(guide, undefined, nodeIndexes)

for (const lang of languages) {
  const nodeIndex = nodeIndexes[lang]
  const searchLabels = new Map(searchIndexes[lang].docs.map((doc) => [doc.nodeId, doc.text]))
  const catalogs = new Map(
    sections.map(({ sectionId }) => [sectionId, guide.chunkValues(lang, 'sections/' + sectionId)]),
  )
  const chartNodeIds = new Set(choicesByNode[lang].keys())
  for (const { node } of choiceRefNodes) chartNodeIds.add(node.id)
  for (const nodeId of chartNodeIds) {
    const entry = nodeIndex[nodeId]
    if (!entry) {
      differences.push(`${lang} missing node index entry ${nodeId}`)
      continue
    }
    const own = nodesById.get(nodeId)
    if (!own) {
      differences.push(`${lang} chart missing node ${nodeId}`)
      continue
    }
    if (entry.sectionId !== own.sectionId) differences.push(`${lang} node index owner ${nodeId}`)
    chartChecked[lang]++
    // PR3a: a linked historical card and the node index/search all display the
    // canonical target's text. Resolve that target instead of the removed
    // section-local text key. Ordinary rows keep their own text key.
    const choiceRef = own.node.choiceRef
    let text: string | undefined
    if (choiceRef) {
      choiceRefChecked[lang]++
      const targetSection = sectionsById.get(choiceRef.sectionId)
      const target = targetSection?.nodes.find((item) => item.id === choiceRef.nodeId)
      if (!target) {
        differences.push(
          `${lang} chart ${own.sectionId}/${nodeId} choiceRef target missing ${choiceRef.sectionId}/${choiceRef.nodeId}`,
        )
      } else {
        text = catalogs.get(choiceRef.sectionId)?.[target.textId]
        if (!normalize(text)) {
          differences.push(
            `${lang} chart ${own.sectionId}/${nodeId} choiceRef target has no ${lang} text ${choiceRef.sectionId}/${choiceRef.nodeId}`,
          )
        }
      }
    } else {
      text = catalogs.get(own.sectionId)?.[own.node.textId]
      if (!normalize(text)) differences.push(`${lang} chart ${own.sectionId}/${nodeId} missing ${lang} text`)
    }
    if (normalize(text)) {
      // Menu rows are checked against their own script label; a linked card
      // that is not itself a menu row is checked against its canonical target.
      const expected =
        choicesByNode[lang].get(nodeId) ?? (choiceRef ? choicesByNode[lang].get(choiceRef.nodeId) : undefined)
      if (expected && !expected.has(normalize(text)!)) differences.push(`${lang} chart ${own.sectionId}/${nodeId}`)
      if (choiceRef) {
        // The renderer reads the canonical target's node-index entry directly.
        const targetEntry = nodeIndex[choiceRef.nodeId]
        if (!targetEntry || normalize(targetEntry.text) !== normalize(text)) {
          differences.push(`${lang} node index ${choiceRef.nodeId}`)
        }
      }
      if (!searchLabels.has(nodeId)) {
        differences.push(`${lang} search ${nodeId}`)
      } else {
        // #26 stores linked rows in the node index and search index with the
        // canonical label, and the loader resolves its display reference. The
        // renderer reads the target index entry, so both artifacts must match
        // the canonical locale text here as well.
        if (normalize(entry.text) !== normalize(text)) differences.push(`${lang} node index ${nodeId}`)
        if (normalize(searchLabels.get(nodeId)) !== normalize(text)) differences.push(`${lang} search ${nodeId}`)
      }
    }
  }
  for (const section of sections) {
    for (const node of section.nodes) {
      // A linkable comment reference resolves live from node-index, so the
      // target label itself must match the official Steam choice text.
      function checkRef(label: string, index: number, nodeId: string, text?: string) {
        const expected = choicesByNode[lang].get(nodeId)
        if (!expected) return
        const id = `${lang} ${label} ${section.sectionId}/${node.id}[${index}] -> ${nodeId}`
        selectRefsChecked[lang]++
        const actual = normalize(text)
        if (!actual) gaps.push(id)
        else if (!expected.has(actual)) differences.push(id)
      }
      for (const [index, ref] of (node.comment?.selectRefs ?? []).entries()) {
        if (ref.kind === 'node' && ref.nodeId)
          checkRef('comment selectRef', index, ref.nodeId, nodeIndex[ref.nodeId]?.text)
      }
      for (const [index, segment] of (nodeIndex[node.id]?.endingMeta?.guideNoteSegments ?? []).entries()) {
        if (segment.kind === 'ref' && segment.ref.kind === 'node')
          checkRef('ending summary link', index, segment.ref.nodeId, segment.text)
      }
      // Choice-path chips read the target option's canonical label too.
      for (const group of node.comment?.optionGroups ?? []) {
        for (const [index, choice] of group.choices.entries()) {
          if (!choice.choiceRef) continue
          const id = `${lang} choice path chip ${section.sectionId}/${node.id}[${index}] -> ${choice.choiceRef.nodeId}`
          const expected = choicesByNode[lang].get(choice.choiceRef.nodeId)
          if (!expected) {
            gaps.push(id)
            continue
          }
          optionChipsChecked[lang]++
          const canonical = normalize(nodeIndex[choice.choiceRef.nodeId]?.text)
          if (!canonical) gaps.push(id)
          else if (!expected.has(canonical)) differences.push(id)
        }
      }
    }
  }
}

console.log(`Prompt anchors compared: ${JSON.stringify(promptCounts)}`)
console.log(`Menu labels compared: ${JSON.stringify(checked)}`)
console.log(`Shared P52 practice labels compared: ${JSON.stringify(sharedPracticeChecked)}`)
console.log(`Choice cards compared across the chart, node index and search: ${JSON.stringify(chartChecked)}`)
console.log(`ChoiceRef cards resolved via canonical target: ${JSON.stringify(choiceRefChecked)}`)
console.log(`Comment and ending summary choice references: ${JSON.stringify(selectRefsChecked)}`)
console.log(`Choice path chips resolved from their node: ${JSON.stringify(optionChipsChecked)}`)
for (const id of gaps) console.log(`EVIDENCE_GAP ${id}`)
for (const id of differences) console.log(`ERROR ${id}`)
console.log(`${differences.length} differences, ${gaps.length} missing source comparisons`)
process.exitCode = differences.length || gaps.length ? 1 : 0
