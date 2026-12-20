import { fileURLToPath } from 'node:url'
import { languages, loadGuide } from '../scripts/guide-loader.ts'
import type { Plugin } from 'vite'
import { liveChoiceNodes } from './src/localize-guide.ts'
import { sourceKind } from './src/presentation.ts'
import { formulaRefs } from './src/condition-formula.ts'
import { boundMenus, choiceParents } from './src/menu-table.ts'

const dataRoot = fileURLToPath(new URL('../data/', import.meta.url))
const moduleId = (lang: string) => 'virtual:node-index-' + lang + '.js'

// Ship only the canonical references needed to render this chapter's chart.
export function guideSections(): Plugin {
  let guide: ReturnType<typeof loadGuide> | undefined
  const checked = () => guide ??= loadGuide()
  return {
    name: 'guide-sections',
    enforce: 'pre',
    resolveId(id) {
      if (languages.some(lang => moduleId(lang) === id)) return '\0' + id
    },
    load(id) {
      const lang = languages.find(key => id === '\0' + moduleId(key))
      if (lang) return 'export default ' + JSON.stringify(checked().buildNodeIndex(lang))
    },
    outputOptions(options) {
      const original = options.chunkFileNames
      if (!original) return
      options.chunkFileNames = chunk => {
        const lang = languages.find(key => chunk.facadeModuleId === '\0' + moduleId(key))
        if (lang) return 'assets/node-index-' + lang + '-[hash].js'
        return typeof original === 'function' ? original(chunk) : original
      }
    },
    configureServer(server) {
      server.watcher.add(dataRoot)
      server.watcher.on('all', (event, file) => {
        if (!['add', 'change', 'unlink'].includes(event) || !file.startsWith(dataRoot)) return
        const relative = file.slice(dataRoot.length).replaceAll('\\', '/')
        if (!/^(?:manifest|save-bindings|menus|sections\/.+|locales\/[^/]+\/(?:sections\/.+|core|menus|manual))\.json$/.test(relative)) return
        guide = undefined
        // Chapter payloads can embed labels from any other section.
        for (const { moduleGraph } of Object.values(server.environments)) {
          for (const lang of languages) {
            const mod = moduleGraph.getModuleById('\0' + moduleId(lang))
            if (mod) moduleGraph.invalidateModule(mod)
          }
          for (const [path, modules] of moduleGraph.fileToModulesMap) {
            if (path.startsWith(dataRoot + 'locales/') && path.includes('/sections/'))
              for (const mod of modules) moduleGraph.invalidateModule(mod)
          }
        }
        server.ws.send({ type: 'full-reload', path: '*' })
      })
    },
    transform(code, id) {
      if (id === dataRoot + 'menus.json') {
        return { code: JSON.stringify({ ...JSON.parse(code), exits: checked().exits }), map: null }
      }
      const match = id.match(/\/data\/locales\/([^/]+)\/sections\/(.+)\.json$/)
      if (!match) return
      const [, lang, sectionId] = match
      const { sections, buildNodeIndex, menuTable: table } = checked()
      const section = sections.get(sectionId)!
      const index = buildNodeIndex(lang)
      const live = boundMenus(table).filter(menu => menu.role === 'live-choice')
      const choices = liveChoiceNodes(table)
      const sources = new Set(live.flatMap(menu => [menu.parentId, ...menu.choiceNodes]))
      const externalLabels: Record<string, { sectionId: string; text: string }> = {}
      const parents = choiceParents(table)
      const refs = new Set<string>()
      const choiceIds: string[] = []
      for (const { id, choiceRef, conditionRef, conditionFormula, jumps, comment } of section.nodes) {
        for (const ref of [conditionRef, choiceRef, ...jumps.map(jump => jump.target)]) {
          if (ref && ref.sectionId !== section.sectionId && index[ref.nodeId]) {
            externalLabels[ref.nodeId] = index[ref.nodeId]
          }
        }
        if (choices.has(id)) choiceIds.push(id)
        if (conditionRef) refs.add(conditionRef.nodeId)
        if (choiceRef) refs.add(choiceRef.nodeId)
        if (conditionFormula) {
          for (const { nodeId } of formulaRefs(conditionFormula)) {
            refs.add(nodeId)
            const parent = parents.get(nodeId)
            if (parent) refs.add(parent)
          }
        }
        for (const ref of comment?.selectRefs ?? []) if (ref.kind === 'node') refs.add(ref.nodeId)
        for (const group of comment?.optionGroups ?? []) {
          for (const choice of group.choices) if (choice.choiceRef) refs.add(choice.choiceRef.nodeId)
        }
      }
      const references = Object.fromEntries([...refs].map(key => [key, {
        ...index[key], parentId: parents.get(key), sourceKind: sourceKind(checked().nodeIndex.get(key)!.node, sources.has(key)),
      }]))
      const liveMenuIds = section.nodes.filter(node => live.some(menu => menu.parentId === node.id)).map(node => node.id)
      const data = { ...JSON.parse(code), liveMenuIds, references, externalLabels, choiceIds }
      return { code: JSON.stringify(data), map: null }
    },
  }
}
