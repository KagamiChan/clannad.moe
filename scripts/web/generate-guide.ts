import type { NodeIndexEntry } from '@clannad/core/types'
import { mkdirSync, readFileSync, readdirSync, realpathSync, unlinkSync, watch, writeFileSync } from 'node:fs'
import { once } from 'node:events'
import { Worker, parentPort } from 'node:worker_threads'
import { dirname, join } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { languages, loadGuide } from '../planner/guide-loader.ts'
import { generatePlanner } from '../planner/generate-planner.ts'
import { generateSearchIndexes } from './generate-search.ts'
import { checkSkipCauses } from './validate-skip-causes.ts'
import { classifyDetailNode } from '@clannad/core/node-schema'
import { isReplay, visualKind, type ReferenceCard } from '../../packages/web/src/node-schema.ts'
import { liveChoiceNodes, optionStyle } from '../../packages/web/src/localize-guide.ts'
import { sourceKind } from '../../packages/web/src/presentation.ts'
import { endingSummaryNodeRefs, formatEndingSummary } from '@clannad/core/ending-projection'
import type { EndingSummaryNote } from '@clannad/core/node-labels'
import { buildScopeFormulaIndex, deriveSkillAsideKeys, formulaRefs } from '@clannad/core/condition-formula'
import { boundMenus, choiceParents } from '@clannad/core/menu-table'
import { buildResumeIndex, compactNodeIndex } from '../../packages/web/src/data-codec.ts'
import { compactSearchIndex } from '../../packages/web/src/search-types.ts'

const output = join(import.meta.dirname, '../../packages/web/src/generated')

type Guide = ReturnType<typeof loadGuide>

function compilePlanner(guide: Guide) {
  const planner = generatePlanner(guide)
  const { paths } = checkSkipCauses(guide.skipCauses, guide.sections.values(), planner, (ok, message) => {
    if (!ok) throw Error(message)
  })
  return { planner, paths }
}

export function createPlannerCache(compile = compilePlanner) {
  let cached: ({ key: string } & ReturnType<typeof compilePlanner>) | undefined
  return (guide: Guide) => {
    const { manifest, sections, menuTable, saves, achievements, preferences, skipCauses } = guide
    const key = JSON.stringify([manifest, [...sections], menuTable, saves, achievements, preferences, skipCauses])
    if (cached?.key === key) return cached
    return (cached = { key, ...compile(guide) })
  }
}

export function generateGuide(guide = loadGuide(), directory = output, compile = createPlannerCache(), messages?: URL) {
  const files = new Map<string, string>()
  function emit(name: string, data: unknown) {
    files.set(name + '.json', JSON.stringify(data))
  }

  const { menuTable, sections } = guide
  const { planner, paths } = compile(guide)
  emit('planner-data', planner)
  emit('skip-paths', paths)
  const scopeFormulas = Object.fromEntries(buildScopeFormulaIndex(sections.values()))
  emit('menus', { ...menuTable, exits: guide.exits, scopeFormulas })

  const search = generateSearchIndexes(guide, messages, planner.endingSummaries)
  const live = new Set(
    boundMenus(menuTable)
      .filter((menu) => menu.role === 'live-choice')
      .map((menu) => menu.parentId),
  )
  const choices = liveChoiceNodes(menuTable)
  const eventMarks = new Map(guide.targets.map((target) => [target.id, target.eventMark]))
  const cards: Record<string, ReferenceCard> = {}
  for (const section of sections.values()) {
    for (const node of section.nodes) {
      const model = classifyDetailNode(node, section, live)
      const style = node.kind === 'option' ? optionStyle(section, node.id, choices) : undefined
      const kind = visualKind(model, { kind: node.kind, optionStyle: style })
      cards[node.id] = {
        kind,
        eventMark: kind === 'event' ? eventMarks.get(node.id) : undefined,
        positiveEnding: (kind === 'quit' && node.endingKind !== 'bad') || undefined,
        replay: isReplay(node) || undefined,
      }
    }
  }
  emit('reference-cards', cards)
  const sources = new Set([...live, ...choices])
  const parents = choiceParents(menuTable)
  const summaryById = new Map((planner.endingSummaries ?? []).map((summary) => [summary.id, summary]))
  const allDerivedAsides = deriveSkillAsideKeys(sections.values(), menuTable)
  for (const lang of languages) {
    const baseIndex = guide.buildNodeIndex(lang)
    const indexMap = new Map(Object.entries(baseIndex))
    const core = guide.chunkValues(lang, 'core')
    const formattedSummaries = new Map<string, EndingSummaryNote>()
    const index: Record<string, NodeIndexEntry> = {}
    for (const [id, entry] of Object.entries(baseIndex)) {
      const summary = summaryById.get(id)
      if (summary && entry.endingMeta) {
        const formatted = formatEndingSummary(summary, lang, indexMap, core)
        const note: EndingSummaryNote = { guideNote: formatted.text, guideNoteSegments: formatted.segments }
        formattedSummaries.set(id, note)
        index[id] = { ...entry, endingMeta: { safeTag: entry.endingMeta.safeTag, ...note } }
      } else {
        index[id] = entry
      }
    }
    emit('node-index-' + lang, compactNodeIndex(index))
    emit('guide-search-' + lang, compactSearchIndex(search[lang]))
    emit('resume-index-' + lang, buildResumeIndex(index, planner.targets, core))
    for (const [sectionId, section] of sections) {
      const externalLabels: Record<string, NodeIndexEntry> = {}
      const refs = new Set<string>()
      const choiceIds: string[] = []
      const sectionEndingSummaries: Record<string, EndingSummaryNote> = {}
      for (const {
        id,
        choiceRef,
        conditionRef,
        conditionFormula,
        formulaRef,
        jumps,
        asideRefs,
        comment,
        shrinkingQuiz,
      } of section.nodes) {
        for (const ref of [conditionRef, choiceRef, ...jumps.map((jump) => jump.target)]) {
          if (ref && ref.sectionId !== section.sectionId && index[ref.nodeId]) {
            externalLabels[ref.nodeId] = index[ref.nodeId]
          }
        }
        if (choices.has(id)) choiceIds.push(id)
        if (conditionRef) refs.add(conditionRef.nodeId)
        if (choiceRef) refs.add(choiceRef.nodeId)
        const effectiveFormula =
          conditionFormula ?? (formulaRef ? guide.nodeIndex.get(formulaRef.nodeId)?.node.conditionFormula : undefined)
        if (effectiveFormula) {
          for (const { nodeId } of formulaRefs(effectiveFormula)) {
            refs.add(nodeId)
            const parent = parents.get(nodeId)
            if (parent) refs.add(parent)
          }
        }
        if (shrinkingQuiz) {
          for (const refId of [
            ...shrinkingQuiz.menus,
            ...shrinkingQuiz.winningChoices,
            ...shrinkingQuiz.wrongChoices,
            shrinkingQuiz.goodEnding,
            shrinkingQuiz.badEnding,
          ])
            refs.add(refId)
        }
        for (const ref of [...(comment?.selectRefs ?? []), ...(asideRefs ?? [])])
          if (ref.kind === 'node') refs.add(ref.nodeId)
        const summary = summaryById.get(id)
        if (summary) {
          for (const refId of endingSummaryNodeRefs(summary)) refs.add(refId)
          const formatted = formattedSummaries.get(id)
          if (formatted) sectionEndingSummaries[id] = formatted
        }
        for (const group of comment?.optionGroups ?? []) {
          for (const choice of group.choices) if (choice.choiceRef) refs.add(choice.choiceRef.nodeId)
        }
      }
      const references = Object.fromEntries(
        [...refs].map((key) => [
          key,
          {
            ...index[key],
            parentId: parents.get(key),
            sourceKind: sourceKind(guide.nodeIndex.get(key)!.node, sources.has(key)),
          },
        ]),
      )
      const liveMenuIds = section.nodes.filter((node) => live.has(node.id)).map((node) => node.id)
      const derivedAsides = Object.fromEntries(
        section.nodes.flatMap((node) => (allDerivedAsides[node.id] ? [[node.id, allDerivedAsides[node.id]]] : [])),
      )
      const values = guide.chunkValues(lang, 'sections/' + sectionId)
      const endingSummaries = Object.keys(sectionEndingSummaries).length ? sectionEndingSummaries : undefined
      emit('locales/' + lang + '/sections/' + sectionId, {
        values,
        liveMenuIds,
        references,
        externalLabels,
        choiceIds,
        ...(endingSummaries ? { endingSummaries } : {}),
        ...(Object.keys(derivedAsides).length ? { derivedAsides } : {}),
      })
    }
  }

  // Finish validation and serialization before touching the last good snapshot.
  mkdirSync(directory, { recursive: true })
  const stale = new Set(
    readdirSync(directory, { recursive: true, withFileTypes: true })
      .filter((entry) => entry.isFile())
      .map((entry) => join(entry.parentPath, entry.name)),
  )
  for (const [name, content] of files) {
    const file = join(directory, name)
    if (stale.delete(file) && readFileSync(file).equals(Buffer.from(content))) continue
    mkdirSync(dirname(file), { recursive: true })
    writeFileSync(file, content)
  }
  for (const file of stale) unlinkSync(file)
}

export function watchGuide(root = new URL('../../', import.meta.url), generate = generateGuide) {
  const compile = createPlannerCache()
  const messages = new URL('packages/web/messages/', root)
  const data = new URL('data/', root)
  const directory = fileURLToPath(new URL('packages/web/src/generated', root))
  const run = () => generate(loadGuide(data), directory, compile, messages)
  let timer: NodeJS.Timeout | undefined
  // Generation is synchronous. Events queued during any pass are delivered
  // after it returns, so only debounce pending callbacks, never discard them.
  const watchers = [data, messages].map((dir) =>
    watch(dir, { recursive: true }, () => {
      clearTimeout(timer)
      timer = setTimeout(() => {
        try {
          run()
        } catch (error) {
          console.error('Guide generation failed', error)
        }
      }, 100)
    }),
  )
  function close() {
    clearTimeout(timer)
    for (const watcher of watchers) watcher.close()
  }
  try {
    run()
  } catch (error) {
    close()
    throw error
  }
  return close
}

function exitWithParent() {
  const parent = process.ppid
  setInterval(() => {
    try {
      process.kill(parent, 0)
    } catch (error) {
      if ((error as NodeJS.ErrnoException).code === 'ESRCH') process.exit()
    }
  }, 1000).unref()
}

// Keep expensive recomputation off the dev server's event loop. An unreferenced
// worker exits with the host process, including on Windows.
async function serve(command: string) {
  const worker = new Worker(import.meta.filename, { argv: ['--watch'] })
  await once(worker, 'message')
  worker.unref()
  const root = join(import.meta.dirname, '../../packages/web/node_modules', command)
  const { bin } = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8'))
  const entry = join(root, typeof bin === 'string' ? bin : bin[command])
  process.argv.splice(1, 3, entry)
  await import(pathToFileURL(entry).href)
}

// File-based workers also receive their entry script in argv[1].
function isEntry() {
  const arg = process.argv[1]
  if (!arg) return false
  try {
    return realpathSync(arg) === realpathSync(import.meta.filename)
  } catch {
    return false
  }
}

if (isEntry()) {
  const watching = process.argv[2] === '--watch'
  if (watching && !parentPort) exitWithParent()
  if (watching && process.argv[3]) {
    await serve(process.argv[3])
  } else if (watching) {
    watchGuide()
    parentPort?.postMessage('ready')
  } else generateGuide()
}
